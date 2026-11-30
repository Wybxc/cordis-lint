import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { dirname, isAbsolute, relative, resolve, sep } from 'node:path'
import ts from 'typescript'
import { analyzeEffectsSource } from './effects-source.js'
import { inspectFrameworkModel, type FrameworkSourceSpan } from './framework-model.js'
import { auditJellyCoverage } from './jelly-coverage.js'
import { analyzeJelly, type JellySourceSpan } from './jelly-engine.js'
import { inspectNativeHandoffCoverage } from './jelly-native-coverage.js'
import { providerCoverageEnvelope } from './jelly-provider-coverage.js'
import { parseProject } from './project.js'
import type { AnalysisLocation, DirectEffectObligation } from './report.js'

export interface JellyProjectOptions {
  readonly engineDir: string
  readonly entry: string
  readonly baseDir?: string
  readonly timeoutSeconds?: number
  readonly providers?: readonly {
    readonly source: string
    readonly component: string
    readonly provision: number
    readonly member: string
  }[]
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
  const baseDir = realpathSync(options.baseDir ?? dirname(file))
  const entry = realpathSync(resolve(baseDir, options.entry))
  const parsed = parseProject(file)
  const program = ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
  })
  const model = inspectFrameworkModel(program)
  const sources = new Map(
    program
      .getSourceFiles()
      .filter((source) => !source.isDeclarationFile && !program.isSourceFileFromExternalLibrary(source))
      .map((source) => [realpathSync(source.fileName), source]),
  )
  const authenticate = (span: FrameworkSourceSpan): JellySourceSpan => {
    const sha256 = model.sources[span.file]
    if (!sha256) throw new Error('Framework source span has no source identity.')
    return { ...span, sha256 }
  }
  const diskHashes = new Map<string, string | undefined>()
  const queryable = (span: JellySourceSpan): boolean => {
    const path = relative(baseDir, span.file)
    if (path === '..' || path.startsWith('..' + sep) || isAbsolute(path) || !span.sha256) return false
    if (!diskHashes.has(span.file)) {
      let hash: string | undefined
      try {
        hash = createHash('sha256').update(readFileSync(span.file)).digest('hex')
      } catch {
        // The source must still match the bytes used for its compiler coordinates.
      }
      diskHashes.set(span.file, hash)
    }
    return diskHashes.get(span.file) === span.sha256
  }
  const targets = new Map<string, FrameworkSourceSpan>()
  const candidates = model.calls.flatMap((call) => {
    const site = authenticate(call.site)
    const entry = authenticate(call.entry)
    if (!queryable(site) || !queryable(entry)) return []
    targets.set(spanKey(entry), call.entry)
    return [{ ...call, site, entry }]
  })
  const { demands, resourcePairs } = inspectNativeHandoffCoverage(program, model)
  const providers =
    options.providers?.flatMap(({ source, ...selector }) => {
      const path = realpathSync(resolve(baseDir, source))
      const authored = sources.get(path)
      if (!authored) throw new Error('Provider source is outside the TypeScript program: ' + source)
      return providerCoverageEnvelope(program, authored, selector)
    }) ?? []
  const selected = [...demands, ...providers]
  const sites = [...candidates.map(({ site }) => site), ...selected.map(({ site }) => site)]
  const queries = [...new Map(sites.filter(queryable).map((site) => [spanKey(site), site])).values()]
  const engine = await analyzeJelly({
    engineDir: options.engineDir,
    baseDir,
    projectConfig: file,
    entries: [entry],
    queries,
    frameworkCalls: candidates,
    resourcePairs: resourcePairs.filter(({ site, acquire, release, lease }) =>
      [site, acquire, release, ...(lease ? [lease] : [])].every(queryable),
    ),
    ...(options.timeoutSeconds !== undefined && { timeoutSeconds: options.timeoutSeconds }),
  })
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
  return {
    kind: 'jelly-candidates' as const,
    model,
    engine,
    refinements,
    coverage: auditJellyCoverage(selected, engine),
  }
}
