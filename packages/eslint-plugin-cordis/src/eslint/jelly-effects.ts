import { realpathSync } from 'node:fs'
import { dirname, resolve } from 'node:path'
import type { AST, Linter, Rule } from 'eslint'
import ts from 'typescript'
import { analyzeEffectsSource } from '../analyzer/effects-source.js'
import {
  prepareJellyEffectsProject,
  type JellyProjectOptions,
  type PreparedJellyEffectsProject,
} from '../analyzer/jelly-project.js'
import { renderDiagnostic, type AnalysisLocation, type AnalysisReport } from '../analyzer/report.js'

export interface JellyEffectsConfigOptions extends JellyProjectOptions {
  readonly project: string
  readonly parser: Linter.Parser
  readonly strict?: boolean
  readonly files?: readonly string[]
}

interface ParserServices {
  readonly program?: ts.Program
  readonly esTreeNodeToTSNodeMap?: { get(node: object): ts.Node | undefined }
}

interface SourceDiagnostic extends AnalysisLocation {
  readonly detail: string
}

function sourceFrom(services: ParserServices | undefined, node: object): ts.SourceFile | undefined {
  const source = services?.esTreeNodeToTSNodeMap?.get(node)
  return source && ts.isSourceFile(source) ? source : undefined
}

function physicalFile(file: string): string {
  try {
    return realpathSync(file)
  } catch {
    return resolve(file)
  }
}

function currentText(text: string, source: ts.SourceFile): boolean {
  return text === source.text || (source.text.startsWith('\ufeff') && text === source.text.slice(1))
}

function sourceOverlay(
  project: PreparedJellyEffectsProject,
  source: ts.SourceFile,
  text: string,
): ts.Program | undefined {
  const { parsed } = project
  const selected = physicalFile(source.fileName)
  const host = ts.createCompilerHost(parsed.options)
  const getSourceFile = host.getSourceFile.bind(host)
  host.getSourceFile = (file, languageVersion, onError, createNew) =>
    physicalFile(file) === selected
      ? ts.createSourceFile(file, text, languageVersion, true)
      : getSourceFile(file, languageVersion, onError, createNew)
  const program = ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
    host,
  })
  const replacement = program.getSourceFile(source.fileName)
  if (!replacement || !currentText(text, replacement) || !project.current()) return
  return program
}

function putDiagnostic(
  context: Rule.RuleContext,
  node: AST.Program,
  issue: SourceDiagnostic,
  source: string,
): void {
  const { file, line, column, endLine, endColumn } = issue
  const messageId = 'diagnostic'
  if (
    file === undefined ||
    physicalFile(file) !== source ||
    line === undefined ||
    column === undefined
  ) {
    const detail =
      file !== undefined && physicalFile(file) !== source ? `${file} ${issue.detail}` : issue.detail
    context.report({ node, messageId, data: { detail } })
    return
  }
  const start = { line, column: column - 1 }
  const loc =
    endLine === undefined || endColumn === undefined
      ? start
      : { start, end: { line: endLine, column: endColumn - 1 } }
  context.report({ loc, messageId, data: { detail: issue.detail } })
}

/** Prepare one project proof and attach only to parser input from that compiler snapshot. */
export async function createJellyEffectsConfig({
  project,
  parser,
  strict = true,
  files = ['**/*.{ts,tsx,mts,cts}'],
  ...options
}: JellyEffectsConfigOptions): Promise<Linter.Config> {
  if (!('parseForESLint' in parser)) {
    throw new TypeError('Jelly effects requires a TypeScript ESLint parser with parseForESLint.')
  }
  const parseForESLint = parser.parseForESLint.bind(parser)
  const config = resolve(project)
  const entry = physicalFile(resolve(options.baseDir ?? dirname(config), options.entry))
  let prepared: Awaited<ReturnType<typeof prepareJellyEffectsProject>> | undefined
  let unavailable: string | undefined
  let lintReport: AnalysisReport | undefined
  try {
    const candidate = await prepareJellyEffectsProject(config, options)
    lintReport = candidate.projectReport()
    prepared = candidate
  } catch (error) {
    unavailable = error instanceof Error ? error.message : 'Project preparation did not finish.'
  }

  const sources = new Map(
    prepared?.program.getSourceFiles().map((source) => [physicalFile(source.fileName), source]),
  )
  const diagnostics = new Map<string, SourceDiagnostic[]>()
  const sourcePath = (file?: string) => {
    if (file === undefined) return entry
    const path = physicalFile(file)
    const source = sources.get(path)
    return source &&
      !source.isDeclarationFile &&
      !prepared?.program.isSourceFileFromExternalLibrary(source)
      ? path
      : entry
  }
  function add(issue: SourceDiagnostic): void {
    const path = sourcePath(issue.file)
    const previous = diagnostics.get(path)
    if (previous) previous.push(issue)
    else diagnostics.set(path, [issue])
  }
  const engineIncomplete = lintReport?.diagnostics.find(({ stableCode }) => stableCode === 'CL6023')
  for (const issue of lintReport?.diagnostics ?? []) {
    if (issue === engineIncomplete) continue
    if (issue.category === 'refusal' || strict) add({ ...issue, detail: renderDiagnostic(issue) })
  }
  if (strict && lintReport) {
    const identified = new Set(
      lintReport.diagnostics
        .filter(({ category }) => category === 'unknown')
        .map(({ file, line, column }) => JSON.stringify([sourcePath(file), line, column])),
    )
    for (const obligation of lintReport.obligations) {
      if (obligation.verdict !== 'unknown') continue
      const location =
        obligation.kind === 'direct-effects' &&
        obligation.jellyCoverage?.verdict === 'unknown' &&
        (obligation.evidence.kind === 'native-resource-handoff' ||
          obligation.evidence.kind === 'native-file-handoff')
          ? obligation.evidence.scopeCall
          : obligation
      const { file, line, column, endLine, endColumn } = location
      if (identified.has(JSON.stringify([sourcePath(file), line, column]))) continue
      const claim = obligation.kind === 'direct-effects' ? obligation.check : obligation.kind
      add({
        file,
        line,
        column,
        endLine,
        endColumn,
        detail: `CL6020 Evidence remains incomplete for ${claim}.`,
      })
    }
  }

  const guardedParser: Linter.Parser = {
    meta: { name: 'cordis-jelly/typescript-parser', version: parser.meta?.version ?? '0.1.0' },
    parseForESLint(text: string, parserOptions?: { readonly filePath?: string }) {
      const source = parserOptions?.filePath && sources.get(physicalFile(parserOptions.filePath))
      if (prepared && source && prepared.current()) {
        // Editable buffers need their own typed Program. They cannot reuse the saved proof.
        const program = currentText(text, source)
          ? prepared.program
          : sourceOverlay(prepared, source, text)
        if (program) {
          return parseForESLint(text, {
            ...parserOptions,
            project: false,
            projectService: false,
            programs: [program],
          })
        }
      }
      const parsed = parseForESLint(text, parserOptions)
      const parsedSource =
        typeof parsed.ast === 'object' && parsed.ast && sourceFrom(parsed.services, parsed.ast)
      if (parsedSource && !currentText(text, parsedSource)) {
        // The parser's own project cache can retain an old AST on a lintText call.
        return parseForESLint(text, {
          ...parserOptions,
          project: false,
          projectService: false,
          programs: undefined,
        })
      }
      return parsed
    },
  }
  const rule: Rule.RuleModule = {
    meta: {
      type: 'problem',
      docs: { description: 'Audit Cordis lifecycle effects using one prepared Jelly project.' },
      messages: { diagnostic: '{{detail}}' },
      schema: [],
    },
    create(context) {
      return {
        Program(node) {
          const services: ParserServices | undefined = context.sourceCode.parserServices
          const source = sourceFrom(services, node)
          const file = physicalFile(context.physicalFilename)
          const sameBuffer =
            source &&
            physicalFile(source.fileName) === file &&
            currentText(context.sourceCode.text, source)
          if (prepared && services?.program === prepared.program && sameBuffer && prepared.current()) {
            for (const issue of diagnostics.get(file) ?? []) putDiagnostic(context, node, issue, file)
            if (strict && engineIncomplete) {
              putDiagnostic(
                context,
                node,
                { file, line: 1, column: 1, detail: renderDiagnostic(engineIncomplete) },
                file,
              )
            }
            return
          }
          if (strict) {
            putDiagnostic(
              context,
              node,
              {
                detail: unavailable
                  ? `CL6019 Jelly project evidence is unavailable. ${unavailable}`
                  : 'CL6019 The prepared Jelly project no longer matches this source or its compiler inputs. Prepare it again to check candidate coverage.',
              },
              file,
            )
          }
          const program = services?.program
          if (
            program &&
            program !== prepared?.program &&
            sameBuffer &&
            prepared?.current() &&
            program
              .getSourceFiles()
              .every((input) => input === source || ts.sys.readFile(input.fileName) === input.text)
          ) {
            for (const issue of analyzeEffectsSource(program, source).diagnostics) {
              if (issue.category === 'refusal')
                putDiagnostic(context, node, { ...issue, detail: renderDiagnostic(issue) }, file)
            }
          }
        },
      }
    },
  }
  return {
    name: 'cordis-jelly/effects',
    files: [...files],
    languageOptions: {
      parser: guardedParser,
      parserOptions: {
        tsconfigRootDir: dirname(config),
        ...(prepared && { project: [prepared.config] }),
      },
    },
    plugins: {
      'cordis-jelly': {
        meta: { name: 'eslint-plugin-cordis-jelly', version: '0.1.0' },
        rules: { effects: rule },
      },
    },
    linterOptions: { noInlineConfig: strict },
    rules: { 'cordis-jelly/effects': 'error' },
    settings: { cordisJellySnapshot: prepared?.digest ?? 'unavailable' },
  }
}
