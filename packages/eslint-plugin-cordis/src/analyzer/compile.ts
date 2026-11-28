import { createHash } from 'node:crypto'
import { existsSync, realpathSync, statSync } from 'node:fs'
import { dirname, relative, resolve, sep } from 'node:path'
import { PlanRejected } from 'cordis-safe'
import ts from 'typescript'
import { ConfigurationUnknown, readConfiguration } from './configuration.js'
import { Evaluator, EvaluationUnknown, type EvaluationLimits } from './evaluation.js'
import { parseProject, position } from './project.js'
import { modelIssue, sourceIssue, type AnalysisDiagnostic } from './report.js'
import { BuiltinFailure, ConstructionBuiltins, type PlanArtifact } from './render-builtins.js'

export interface SourceCompileOptions {
  readonly exportName?: string
  /** External JSON file, resolved from the current directory. */
  readonly config?: string
  readonly limits?: EvaluationLimits
}

export interface CompileOptions extends SourceCompileOptions {
  /** Entry path relative to the current process directory, or absolute. */
  readonly entry: string
  /** If supplied, reject a destination that overlaps a compilation input. */
  readonly output?: string
}

export interface ElaborationEvidence {
  readonly kind: 'interpreted-elaboration'
  readonly semantics: 'cordis-render-v1'
  readonly compiler: string
  readonly entry: string
  readonly exportName: string
  readonly sourcesSha256: string
  readonly planSha256: string
  readonly configSha256?: string
  readonly configFile?: string
}

export type CompilationResult =
  | (PlanArtifact & {
      readonly formatVersion: 1
      readonly verdict: 'admitted'
      readonly diagnostics: readonly []
      readonly evidence: ElaborationEvidence
    })
  | {
      readonly formatVersion: 1
      readonly verdict: 'refused' | 'unknown'
      readonly diagnostics: readonly AnalysisDiagnostic[]
    }

function digest(text: string): string {
  return createHash('sha256').update(text, 'utf8').digest('hex')
}

function relativePath(root: string, file: string): string {
  return relative(root, file).split(sep).join('/')
}

function at(node: ts.Node) {
  const source = node.getSourceFile()
  return position(source, node.getStart(source))
}

function unsupported(message: string, file: string): CompilationResult {
  return {
    formatVersion: 1,
    verdict: 'unknown',
    diagnostics: [
      sourceIssue({ code: 'ELABORATION_UNSUPPORTED', message, path: [] }, 'unknown', { file }),
    ],
  }
}

function projectSources(program: ts.Program): readonly ts.SourceFile[] {
  return program
    .getSourceFiles()
    .filter((source) => !source.isDeclarationFile && !program.isSourceFileFromExternalLibrary(source))
}

const diagnosticCache = new WeakMap<ts.Program, readonly AnalysisDiagnostic[]>()

function projectDiagnostics(program: ts.Program): readonly AnalysisDiagnostic[] {
  const prior = diagnosticCache.get(program)
  if (prior) return prior
  const diagnostics = ts
    .getPreEmitDiagnostics(program)
    .filter(({ category }) => category === ts.DiagnosticCategory.Error)
    .map(({ file, start, code, messageText }) =>
      sourceIssue(
        { code: 'TS' + code, message: ts.flattenDiagnosticMessageText(messageText, '\n'), path: [] },
        'refusal',
        file && start !== undefined ? position(file, start) : {},
      ),
    )
  diagnosticCache.set(program, diagnostics)
  return diagnostics
}

/** Read the named TypeScript project and interpret a selected plan declaration. */
export function compileProject(
  tsconfigPath: string,
  { entry, output, ...options }: CompileOptions,
): CompilationResult {
  const config = resolve(tsconfigPath)
  const filename = realpathSync(resolve(entry))
  const destination = output === undefined ? undefined : resolve(output)
  const existingDestination =
    destination && existsSync(destination) ? realpathSync(destination) : undefined
  const readFiles = new Set<string>()
  if (options.config !== undefined) readFiles.add(resolve(options.config))
  const track = (readFile: typeof ts.sys.readFile): typeof ts.sys.readFile =>
    existingDestination === undefined
      ? readFile
      : (file, encoding) => {
          readFiles.add(file)
          return readFile(file, encoding)
        }
  const parsed = parseProject(config, track(ts.sys.readFile))
  const host = ts.createCompilerHost(parsed.options)
  host.readFile = track(host.readFile.bind(host))
  const program = ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
    host,
  })
  if (existingDestination !== undefined) {
    for (const source of program.getSourceFiles()) readFiles.add(source.fileName)
    const destinationIdentity = statSync(existingDestination, { bigint: true })
    const replacesInput = [...readFiles].some((file) => {
      if (!existsSync(file)) return false
      if (realpathSync(file) === existingDestination) return true
      const identity = statSync(file, { bigint: true })
      return (
        identity.ino !== 0n &&
        identity.dev === destinationIdentity.dev &&
        identity.ino === destinationIdentity.ino
      )
    })
    if (replacesInput)
      throw new Error('The output cannot replace an input of the TypeScript compilation.')
  }
  const sources = projectSources(program)
  const defined = sources.find((source) => realpathSync(source.fileName) === filename)
  if (!defined) {
    return unsupported('The entry must be a source file in the selected TypeScript project.', filename)
  }
  return interpret(program, defined, options, dirname(config), sources)
}

/** Interpret a supported source graph from an existing compiler Program. */
export function compileSource(
  program: ts.Program,
  source: ts.SourceFile,
  options: SourceCompileOptions = {},
): CompilationResult {
  const sources = projectSources(program)
  if (!sources.includes(source)) {
    return unsupported(
      'The entry must be a source file in the same TypeScript program.',
      source.fileName,
    )
  }
  return interpret(program, source, options, dirname(source.fileName), sources)
}

function interpret(
  program: ts.Program,
  defined: ts.SourceFile,
  { exportName = 'plan', limits, config }: SourceCompileOptions,
  directory: string,
  sources: readonly ts.SourceFile[],
): CompilationResult {
  const filename = defined.fileName
  const diagnostics = projectDiagnostics(program)
  if (diagnostics.length)
    return {
      formatVersion: 1,
      verdict: 'refused',
      diagnostics: diagnostics.map((issue) => ({ ...issue, file: issue.file ?? filename })),
    }
  const configuration = config === undefined ? undefined : readConfiguration(config)
  if (configuration?.kind === 'unknown') return unsupported(configuration.message, configuration.file)
  const snapshot = configuration?.input
  const builtins: ConstructionBuiltins = new ConstructionBuiltins(program, () => evaluator, snapshot)
  const evaluator: Evaluator = new Evaluator(program, builtins.resolve.bind(builtins), limits)
  try {
    const value = evaluator.evaluateExport(defined, exportName)
    const compiled = builtins.plan(value)
    if (!compiled) {
      return unsupported(
        'The selected export must be a plan from an interpreted elaboratePlan call.',
        filename,
      )
    }
    if (snapshot && !builtins.usedConfiguration) {
      return unsupported(
        'The selected export does not read the supplied JSON configuration.',
        snapshot.file,
      )
    }
    // Include all project implementations, not just the entry. Output paths are relative.
    const inputs = sources
      .map((source) => [relativePath(directory, source.fileName), digest(source.text)] as const)
      .sort(([left], [right]) => (left < right ? -1 : left > right ? 1 : 0))
    return {
      formatVersion: 1,
      verdict: 'admitted',
      diagnostics: [],
      ...compiled,
      evidence: {
        kind: 'interpreted-elaboration',
        semantics: 'cordis-render-v1',
        compiler: ts.version,
        entry: relativePath(directory, defined.fileName),
        exportName,
        sourcesSha256: digest(JSON.stringify(inputs)),
        planSha256: digest(JSON.stringify(compiled.plan)),
        ...(snapshot === undefined
          ? {}
          : {
              configSha256: snapshot.sha256,
              configFile: relativePath(directory, snapshot.file),
            }),
      },
    }
  } catch (error) {
    if (error instanceof EvaluationUnknown) {
      return {
        formatVersion: 1,
        verdict: 'unknown',
        diagnostics: [
          sourceIssue(
            {
              code: 'ELABORATION_UNSUPPORTED',
              message: error.message,
              path: error instanceof ConfigurationUnknown ? error.path : [],
            },
            'unknown',
            at(error.node),
          ),
        ],
      }
    }
    if (error instanceof BuiltinFailure) {
      const location = at(error.node)
      const diagnostics =
        error.failure instanceof PlanRejected
          ? error.failure.diagnostics.map((issue) => modelIssue(issue, location))
          : [
              sourceIssue(
                { code: 'ELABORATION_CONSTRUCTION', message: error.message, path: [] },
                'refusal',
                location,
              ),
            ]
      return { formatVersion: 1, verdict: 'refused', diagnostics }
    }
    throw error
  }
}
