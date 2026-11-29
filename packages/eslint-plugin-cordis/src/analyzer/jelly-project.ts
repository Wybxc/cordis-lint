import { realpathSync } from 'node:fs'
import { dirname, resolve } from 'node:path'
import ts from 'typescript'
import { analyzeEffectsSource } from './effects-source.js'
import { inspectFrameworkModel, type FrameworkSourceSpan } from './framework-model.js'
import { analyzeJelly, type JellySourceSpan } from './jelly-engine.js'
import { parseProject } from './project.js'
import type { AnalysisLocation, DirectEffectObligation } from './report.js'

export interface JellyProjectOptions {
  readonly engineDir: string
  readonly entry: string
  readonly baseDir?: string
  readonly timeoutSeconds?: number
}

export interface JellyRefinement {
  readonly target: FrameworkSourceSpan
  /** Related source sites retain their own phases, conditions, and evidence. */
  readonly relatedSourceObligations: readonly DirectEffectObligation[]
}

const lifecycleChecks = new Set<DirectEffectObligation['check']>([
  'async-work-ownership',
  'ordered-continuation',
  'native-file-release',
  'native-file-handoff',
  'scope-lifetime',
])

function spanKey(span: FrameworkSourceSpan): string {
  return JSON.stringify([span.file, span.start, span.end])
}

function reportForEntry(
  program: ts.Program,
  source: ts.SourceFile,
  target: FrameworkSourceSpan,
): JellyRefinement {
  const includes = (location: AnalysisLocation) => {
    if (
      location.file !== source.fileName ||
      location.line === undefined ||
      location.column === undefined
    )
      return false
    const offset = source.getPositionOfLineAndCharacter(location.line - 1, location.column - 1)
    return target.start <= offset && offset < target.end
  }
  const obligations = analyzeEffectsSource(program, source).obligations.filter(
    (obligation): obligation is DirectEffectObligation => {
      if (obligation.kind !== 'direct-effects' || !lifecycleChecks.has(obligation.check)) return false
      return (
        includes(obligation) ||
        (obligation.evidence?.kind === 'native-file-handoff' &&
          includes(obligation.evidence.acquireCall))
      )
    },
  )
  return { target, relatedSourceObligations: obligations }
}

/** Run Jelly and keep framework candidates separate from source property evidence. */
export async function inspectJellyProject(config: string, options: JellyProjectOptions) {
  const file = resolve(config)
  const baseDir = options.baseDir ?? dirname(file)
  const entry = realpathSync(resolve(baseDir, options.entry))
  const parsed = parseProject(file)
  const program = ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
  })
  const model = inspectFrameworkModel(program)
  const authenticate = (span: FrameworkSourceSpan): JellySourceSpan => {
    const sha256 = model.sources[span.file]
    if (!sha256) throw new Error('Framework source span has no source identity.')
    return { ...span, sha256 }
  }
  const targets = new Map<string, FrameworkSourceSpan>()
  const candidates = model.calls.map((call) => {
    targets.set(spanKey(call.entry), call.entry)
    return { ...call, site: authenticate(call.site), entry: authenticate(call.entry) }
  })
  const queries = [...new Map(candidates.map(({ site }) => [spanKey(site), site])).values()]
  const engine = await analyzeJelly({
    engineDir: options.engineDir,
    baseDir,
    projectConfig: file,
    entries: [entry],
    queries,
    frameworkCalls: candidates,
    ...(options.timeoutSeconds !== undefined && { timeoutSeconds: options.timeoutSeconds }),
  })
  const sources = new Map(
    program
      .getSourceFiles()
      .filter((source) => !source.isDeclarationFile && !program.isSourceFileFromExternalLibrary(source))
      .map((source) => [realpathSync(source.fileName), source]),
  )
  const refined = new Set<string>()
  const refinements: JellyRefinement[] = []
  for (const { entry: endpoint } of engine.modeledCalls) {
    const key = spanKey(endpoint)
    const target = targets.get(key)
    const source = target && sources.get(target.file)
    if (!target || !source || refined.has(key)) continue
    refined.add(key)
    refinements.push(reportForEntry(program, source, target))
  }
  return { kind: 'jelly-candidates' as const, model, engine, refinements }
}
