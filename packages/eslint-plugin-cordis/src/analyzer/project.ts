import { realpathSync } from 'node:fs'
import { dirname, resolve } from 'node:path'
import ts from 'typescript'
import {
  nativeCancellationObligation,
  nativeIssue,
  nativeRecoveryObligation,
  nativeRollbackObligation,
  nativeScope,
  planObligation,
  report,
  sourceIssue,
  type AnalysisDiagnostic,
  type AnalysisLocation,
  type AnalysisObligation,
  type AnalysisReport,
  type StructuralWordReceipt,
} from './report.ts'
import { analyzeSource } from './source.ts'
import { analyzeNativeSource } from './native.ts'
import { analyzeEffectsSource } from './effects-source.js'

export function parseProject(config: string, readFile = ts.sys.readFile): ts.ParsedCommandLine {
  const input = ts.readConfigFile(config, readFile)
  if (input.error) throw new Error(ts.flattenDiagnosticMessageText(input.error.messageText, '\n'))
  const parsed = ts.parseJsonConfigFileContent(
    input.config,
    { ...ts.sys, readFile },
    dirname(config),
    { noEmit: true },
    config,
  )
  if (parsed.errors.length) {
    throw new Error(
      parsed.errors.map((issue) => ts.flattenDiagnosticMessageText(issue.messageText, '\n')).join('\n'),
    )
  }
  return parsed
}

export function position(source: ts.SourceFile, offset: number): AnalysisLocation {
  const point = source.getLineAndCharacterOfPosition(offset)
  return { file: source.fileName, line: point.line + 1, column: point.character + 1 }
}

function unique<T>(items: readonly T[]): T[] {
  return [...new Map(items.map((item) => [JSON.stringify(item), item])).values()]
}

export interface ProjectAnalysisOptions {
  readonly mode?: 'plan' | 'native' | 'effects'
}

interface PreparedEffectsProject {
  readonly parsed: ts.ParsedCommandLine
  readonly program: ts.Program
  readonly analyzeSource: (program: ts.Program, source: ts.SourceFile) => AnalysisReport
}

export function analyzeProject(
  tsconfigPath: string,
  { mode = 'plan' }: ProjectAnalysisOptions = {},
): AnalysisReport {
  return analyzeConfiguredProject(tsconfigPath, mode)
}

/** Use one compiler snapshot for candidate discovery and the root source obligations. */
export function analyzePreparedEffectsProject(
  tsconfigPath: string,
  prepared: PreparedEffectsProject,
): AnalysisReport {
  return analyzeConfiguredProject(tsconfigPath, 'effects', prepared)
}

function analyzeConfiguredProject(
  tsconfigPath: string,
  mode: NonNullable<ProjectAnalysisOptions['mode']>,
  prepared?: PreparedEffectsProject,
): AnalysisReport {
  const config = resolve(tsconfigPath)
  const root = realpathSync(config)
  const visited = new Set<string>()
  const reports = new Map<string, AnalysisReport[]>()
  const diagnostics: AnalysisDiagnostic[] = []
  const obligations: AnalysisObligation[] = []
  const structuralWords: StructuralWordReceipt[] = []

  function analyzeConfig(path: string): void {
    const canonical = realpathSync(path)
    if (visited.has(canonical)) return
    visited.add(canonical)
    const snapshot = canonical === root ? prepared : undefined
    const parsed = snapshot?.parsed ?? parseProject(path)
    for (const reference of parsed.projectReferences ?? []) {
      analyzeConfig(ts.resolveProjectReferencePath(reference))
    }
    const program =
      snapshot?.program ??
      ts.createProgram({
        rootNames: parsed.fileNames,
        options: parsed.options,
        projectReferences: parsed.projectReferences,
      })
    for (const issue of ts.getPreEmitDiagnostics(program)) {
      if (issue.category !== ts.DiagnosticCategory.Error) continue
      const location =
        issue.file && issue.start !== undefined ? position(issue.file, issue.start) : { file: path }
      diagnostics.push(
        sourceIssue(
          {
            code: 'TS' + issue.code,
            message: ts.flattenDiagnosticMessageText(issue.messageText, '\n'),
            path: [],
          },
          'refusal',
          location,
        ),
      )
    }
    for (const source of program.getSourceFiles()) {
      if (source.isDeclarationFile || program.isSourceFileFromExternalLibrary(source)) continue
      const identity = realpathSync(source.fileName)
      let observations = reports.get(identity)
      if (!observations) reports.set(identity, (observations = []))
      if (mode === 'native') {
        for (const finding of analyzeNativeSource(program, source)) {
          diagnostics.push(nativeIssue(finding))
          const obligation =
            nativeRecoveryObligation(finding) ??
            nativeRollbackObligation(finding) ??
            nativeCancellationObligation(finding)
          if (obligation) obligations.push(obligation)
        }
      } else {
        observations.push(
          mode === 'effects'
            ? (prepared?.analyzeSource ?? analyzeEffectsSource)(program, source)
            : analyzeSource(program, source),
        )
      }
    }
  }

  analyzeConfig(config)
  if (mode === 'native') {
    const { diagnostic, obligation } = nativeScope(config)
    return report(
      0,
      [...unique(diagnostics), diagnostic],
      [...unique(obligations), obligation],
      reports.size,
      mode,
    )
  }
  let declarations = 0
  for (const observations of reports.values()) {
    declarations += Math.max(...observations.map((item) => item.components ?? item.plans))
    for (const observation of observations) {
      diagnostics.push(...observation.diagnostics)
      obligations.push(...observation.obligations)
      structuralWords.push(...(observation.structuralWords ?? []))
    }
  }
  if (mode === 'effects') {
    if (!declarations && !diagnostics.length) {
      diagnostics.push(
        sourceIssue(
          {
            code: 'EFFECTS_INCOMPLETE',
            path: [],
            message: 'The project contains no direct Cordis component definition to audit.',
          },
          'unknown',
          { file: config },
        ),
      )
    }
    return report(
      declarations,
      unique(diagnostics),
      unique(obligations),
      reports.size,
      'effects',
      unique(structuralWords),
    )
  }
  if (!declarations && !diagnostics.length) {
    diagnostics.push(
      sourceIssue(
        {
          code: 'ROCQ_NO_PLAN',
          message: 'The project contains no closed Cordis plan declaration.',
          path: [],
        },
        'unknown',
        { file: config },
      ),
    )
    obligations.push(planObligation('unknown', { kind: 'unsupported-source' }, { file: config }))
  }
  return report(declarations, unique(diagnostics), unique(obligations), reports.size)
}
