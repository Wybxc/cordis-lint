import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { dirname, isAbsolute, relative, resolve, sep } from 'node:path'
import ts from 'typescript'
import { analyzeEffectsSource } from './effects-source.js'
import { inspectFrameworkModel, type FrameworkSourceSpan } from './framework-model.js'
import { auditJellyCoverage } from './jelly-coverage.js'
import { analyzeJelly, type JellySourceSpan } from './jelly-engine.js'
import {
  inspectNativeHandoffCoverage,
  isNativeHandoff,
  refineNativeHandoffs,
} from './jelly-native-coverage.js'
import { providerCoverageEnvelope } from './jelly-provider-coverage.js'
import { inspectPublicationCoverage, refinePublications } from './jelly-publication-coverage.js'
import {
  inspectReactionCoverage,
  refineReactions,
  type ReactionRefinement,
} from './jelly-reaction-coverage.js'
import { reactionCallerPath } from './jelly-reaction-engine.js'
import {
  inspectResourceHandoffCoverage,
  isNativeResourceHandoff,
  refineResourceHandoffs,
} from './jelly-resource-handoff.js'
import {
  inspectStartupCoverage,
  refineStartups,
  type StartupRefinement,
} from './jelly-startup-coverage.js'
import { inspectTimerCoverage, refineTimers, type TimerRefinement } from './jelly-timer-coverage.js'
import { analyzePreparedEffectsProject, parseProject, position } from './project.js'
import {
  report,
  sourceIssue,
  type AnalysisLocation,
  type AnalysisObligation,
  type DirectEffectObligation,
} from './report.js'

export interface JellyProjectOptions {
  readonly engineDir: string
  readonly entry: string
  readonly baseDir?: string
  readonly timeoutSeconds?: number
  readonly publications?: boolean
  readonly reactions?: boolean
  readonly startups?: boolean
  readonly timers?: boolean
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
  'native-resource-handoff',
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
  return (await inspectProject(config, options)).inspection
}

/** Check direct effects and require independent candidate coverage for protected file handoffs. */
export async function analyzeJellyEffectsProject(config: string, options: JellyProjectOptions) {
  const { parsed, program, inspection } = await inspectProject(config, options)
  const handoffs = new Map(inspection.handoffs.map((decision) => [decision.source, decision]))
  const resourceHandoffs = new Map(
    inspection.resourceHandoffs.map((decision) => [decision.source, decision]),
  )
  const publications = new Map(
    inspection.publications.map((decision) => [decision.source.ownership, decision]),
  )
  type Route =
    | { readonly kind: 'reaction'; readonly decision: ReactionRefinement }
    | { readonly kind: 'startup'; readonly decision: StartupRefinement }
    | { readonly kind: 'timer'; readonly decision: TimerRefinement }
  const sourceRoutes = new Map<string, Route[]>()
  const routes: readonly Route[] = [
    ...inspection.reactions.map((decision) => ({ kind: 'reaction', decision }) as const),
    ...inspection.startups.map((decision) => ({ kind: 'startup', decision }) as const),
    ...inspection.timers.map((decision) => ({ kind: 'timer', decision }) as const),
  ]
  for (const route of routes) {
    const path = route.decision.source.site.file
    const list = sourceRoutes.get(path)
    if (list) list.push(route)
    else sourceRoutes.set(path, [route])
  }
  return analyzePreparedEffectsProject(config, {
    parsed,
    program,
    analyzeSource(current, source) {
      const local = analyzeEffectsSource(current, source)
      const diagnostics = [...local.diagnostics]
      let changed = false
      const obligations: AnalysisObligation[] = local.obligations.map((obligation) => {
        if (obligation.kind !== 'direct-effects' || obligation.verdict !== 'verified') {
          return obligation
        }
        const handoff = isNativeHandoff(obligation)
        const resource = isNativeResourceHandoff(obligation)
        const publication =
          options.publications &&
          obligation.evidence.kind === 'async-work-ownership' &&
          obligation.evidence.ownership === 'framework-publication'
        if (!handoff && !publication && !resource) return obligation
        changed = true
        const decision = resource
          ? resourceHandoffs.get(obligation)
          : handoff
            ? handoffs.get(obligation)
            : publications.get(obligation)
        if (decision?.verdict === 'verified') {
          const jellyCoverage = {
            verdict: 'covered',
            ...('assumptions' in decision && {
              conditionalOn: decision.conditionalOn,
              assumptions: decision.assumptions,
            }),
          } as const
          return { ...obligation, jellyCoverage }
        }
        const missing = decision?.verdict === 'unknown' ? decision.missing : 'source'
        const { conditionalOn: _condition, ...unverified } = obligation
        const location =
          obligation.evidence.kind === 'native-file-handoff' ||
          obligation.evidence.kind === 'native-resource-handoff'
            ? obligation.evidence.scopeCall
            : obligation
        const subject = handoff || resource ? 'resource handoff' : 'publication lease'
        diagnostics.push(
          sourceIssue(
            {
              code: resource
                ? 'EFFECTS_JELLY_RESOURCE_HANDOFF'
                : handoff
                  ? 'EFFECTS_JELLY_HANDOFF_COVERAGE'
                  : 'EFFECTS_JELLY_PUBLICATION_COVERAGE',
              path: [],
              message:
                missing === 'source'
                  ? 'The ' + subject + ' has no bound candidate coverage in this compiler program.'
                  : 'Candidate coverage of this ' + subject + ' is incomplete at ' + missing + '.',
            },
            'unknown',
            location,
          ),
        )
        return {
          ...unverified,
          verdict: 'unknown',
          jellyCoverage: { verdict: 'unknown', missing },
        } as const
      })
      if (routes.length && current === program) {
        for (const { kind, decision } of sourceRoutes.get(realpathSync(source.fileName)) ?? []) {
          changed = true
          const { site } = decision.source
          const start = position(source, site.start)
          const end = position(source, site.end)
          const location = { ...start, endLine: end.line, endColumn: end.column }
          const summary = {
            coveredSlots: decision.slots.filter(({ status }) => status === 'covered').length,
            requiredSlots: decision.slots.length,
          }
          if (kind === 'reaction') {
            obligations.push({
              ...location,
              kind: 'reaction-attachment',
              verdict: decision.verdict,
              evidence: {
                ...summary,
                kind: 'reaction-source-route',
                ...(decision.verdict === 'verified'
                  ? { conditionalOn: decision.conditionalOn, premises: decision.premises }
                  : { missing: decision.missing }),
              },
            })
          } else if (kind === 'startup') {
            obligations.push({
              ...location,
              kind: 'startup-ownership',
              verdict: decision.verdict,
              evidence: {
                ...summary,
                kind: 'startup-source-route',
                ...(decision.verdict === 'verified'
                  ? { conditionalOn: decision.conditionalOn, assumptions: decision.assumptions }
                  : { missing: decision.missing }),
              },
            })
          } else {
            obligations.push({
              ...location,
              kind: 'timer-ownership',
              verdict: decision.verdict,
              evidence: {
                ...summary,
                kind: 'timer-source-route',
                ...(decision.verdict === 'verified'
                  ? { conditionalOn: decision.conditionalOn, assumptions: decision.assumptions }
                  : { missing: decision.missing }),
              },
            })
          }
          if (decision.verdict === 'unknown') {
            diagnostics.push(
              sourceIssue(
                {
                  code:
                    kind === 'reaction'
                      ? 'EFFECTS_JELLY_REACTION_COVERAGE'
                      : kind === 'startup'
                        ? 'EFFECTS_JELLY_STARTUP_COVERAGE'
                        : 'EFFECTS_JELLY_TIMER_COVERAGE',
                  path: [],
                  message:
                    'reason' in decision.source
                      ? decision.source.reason
                      : 'Candidate coverage of this ' +
                        kind +
                        ' is incomplete at ' +
                        decision.missing +
                        '.',
                },
                'unknown',
                location,
              ),
            )
          }
        }
      }
      return changed
        ? report(
            local.components ?? 0,
            diagnostics,
            obligations,
            local.coverage.sources,
            'effects',
            local.structuralWords,
          )
        : local
    },
  })
}

async function inspectProject(config: string, options: JellyProjectOptions) {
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
  const timers = options.timers ? inspectTimerCoverage(program) : undefined
  const timerOperations = new Set(
    timers?.flows.flatMap(({ operations }) => operations.map(({ site }) => spanKey(site))),
  )
  const targets = new Map<string, FrameworkSourceSpan>()
  const candidates = model.calls.flatMap((call) => {
    if (call.kind === 'provider-operation' && timerOperations.has(spanKey(call.site))) return []

    const site = authenticate(call.site)
    const entry = authenticate(call.entry)
    const publication =
      call.kind === 'publication-scope' ||
      call.kind === 'publication-operation' ||
      call.kind === 'derivation-build'
    const service = publication ? authenticate(call.service) : undefined
    const publicationSite = call.publicationSite && authenticate(call.publicationSite)
    const producerSite = call.producerSite && authenticate(call.producerSite)
    const operationRecord = call.operationRecord && authenticate(call.operationRecord)
    if (
      [site, entry, service, publicationSite, producerSite, operationRecord].some(
        (span) => span && !queryable(span),
      )
    )
      return []
    targets.set(spanKey(entry), call.entry)
    return [
      {
        ...call,
        site,
        entry,
        ...(service && { service }),
        ...(publicationSite && { publicationSite }),
        ...(producerSite && { producerSite }),
        ...(operationRecord && { operationRecord }),
      },
    ]
  })
  const { demands, resourcePairs, handoffs } = inspectNativeHandoffCoverage(program, model)
  const providers =
    options.providers?.flatMap(({ source, ...selector }) => {
      const path = realpathSync(resolve(baseDir, source))
      const authored = sources.get(path)
      if (!authored) throw new Error('Provider source is outside the TypeScript program: ' + source)
      return providerCoverageEnvelope(program, authored, selector)
    }) ?? []
  const publications = options.publications ? inspectPublicationCoverage(program) : undefined
  const reactions = options.reactions ? inspectReactionCoverage(program) : undefined
  const resourceObligations = [...sources.values()].flatMap((source) =>
    analyzeEffectsSource(program, source).obligations.filter(isNativeResourceHandoff),
  )
  const startups =
    options.startups || resourceObligations.some(({ verdict }) => verdict === 'verified')
      ? inspectStartupCoverage(program)
      : undefined
  const resourceHandoffs = inspectResourceHandoffCoverage(
    program,
    startups?.demands ?? [],
    resourceObligations,
  )
  const resourceSites = new Set(
    resourceHandoffs.demands
      .filter(({ relation }) => relation === 'startup-acquire')
      .map(({ site }) => spanKey(site)),
  )
  const selected = [
    ...demands,
    ...providers,
    ...(publications?.demands ?? []),
    ...(reactions?.demands ?? []),
    ...(options.startups ? (startups?.demands ?? []) : []),
    ...resourceHandoffs.demands,
    ...(timers?.demands ?? []),
  ]
  const sites = [
    ...candidates.map(({ site }) => site),
    ...selected.map(({ site }) => site),
    ...(reactions?.flows.flatMap(({ caller, owner, subject }) => [
      caller,
      owner.install,
      subject.install,
      ...owner.frames.map(({ site }) => site),
      ...subject.frames.map(({ site }) => site),
    ]) ?? []),
  ]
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
    ...(reactions && {
      spread: true,
      reactionFlows: reactions.flows.filter((flow) =>
        [
          flow.site,
          flow.entry,
          flow.owner.component,
          flow.subject.component,
          ...reactionCallerPath(flow, 'owner'),
          ...reactionCallerPath(flow, 'subject'),
          ...reactionCallerPath(flow, 'activation'),
        ].every(queryable),
      ),
    }),
    ...(startups && {
      startupFlows: startups.flows.filter(
        ({ site, entry, component, activation, drivers, provisions }) =>
          (options.startups || drivers.some((driver) => resourceSites.has(spanKey(driver.site)))) &&
          [
            site,
            entry,
            component,
            activation,
            ...drivers.flatMap(({ site, acquire, release, lease }) => [site, acquire, release, lease]),
            ...(provisions?.flatMap(({ site, service }) => [site, service]) ?? []),
          ].every(queryable),
      ),
    }),
    ...(timers && {
      timerFlows: timers.flows.filter(
        ({ site, entry, component, activation, delay, options, operations, signals }) =>
          [
            site,
            entry,
            component,
            activation,
            delay,
            ...(options ? [options] : []),
            ...signals,
            ...operations.flatMap(({ site, use, service, provision, entry }) => [
              site,
              use,
              service,
              provision,
              entry,
            ]),
          ].every(queryable),
      ),
    }),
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
  const coverage = auditJellyCoverage(selected, engine)
  return {
    parsed,
    program,
    inspection: {
      kind: 'jelly-candidates' as const,
      model,
      engine,
      refinements,
      coverage,
      handoffs: refineNativeHandoffs(handoffs, coverage),
      publications: refinePublications(publications?.publications ?? [], coverage),
      reactions: refineReactions(reactions?.reactions ?? [], coverage),
      startups: refineStartups(options.startups ? (startups?.startups ?? []) : [], coverage),
      resourceHandoffs: refineResourceHandoffs(resourceHandoffs.handoffs, coverage),
      timers: refineTimers(timers?.timers ?? [], coverage),
    },
  }
}
