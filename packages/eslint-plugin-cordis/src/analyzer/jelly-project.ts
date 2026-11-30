import { createHash } from 'node:crypto'
import { readFileSync, realpathSync, statSync } from 'node:fs'
import { dirname, isAbsolute, relative, resolve, sep } from 'node:path'
import ts from 'typescript'
import { builtInNodeResource } from './built-in-node-resource.js'
import { analyzeEffectsSource, effectDeclarations } from './effects-source.js'
import {
  capturedCallbackRegistrations,
  inspectFrameworkModel,
  type FrameworkSourceSpan,
} from './framework-model.js'
import { inspectBuiltInResources, refineBuiltInResources } from './jelly-built-in-resource.js'
import {
  auditJellyCoverage,
  jellySourceSpan,
  jellySpanKey,
  multicastCallerPath,
  multicastPublisherPath,
} from './jelly-coverage.js'
import {
  analyzeJelly,
  type JellyHostIngressFlow,
  type JellyParsedInput,
  type JellySourceSpan,
} from './jelly-engine.js'
import {
  inspectMiddlewareCoverage,
  refineMiddleware,
  type MiddlewareRefinement,
} from './jelly-middleware-coverage.js'
import {
  inspectMulticastCoverage,
  refineMulticasts,
  type MulticastRefinement,
} from './jelly-multicast-coverage.js'
import {
  inspectNativeHandoffCoverage,
  isNativeHandoff,
  refineNativeHandoffs,
} from './jelly-native-coverage.js'
import { createJellyProjectSnapshot, type JellyProjectSnapshot } from './jelly-project-snapshot.js'
import { providerCoverageEnvelope } from './jelly-provider-coverage.js'
import { inspectPublicationCoverage, refinePublications } from './jelly-publication-coverage.js'
import {
  inspectReactionCoverage,
  refineReactions,
  type ReactionRefinement,
} from './jelly-reaction-coverage.js'
import { reactionCallerPath } from './jelly-reaction-engine.js'
import { callable, locate } from './jelly-source-location.js'
import { jellyResolverCurrent } from './jelly-resolver-inputs.js'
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
import {
  inspectWorkerModuleGraphs,
  refineWorkerPayloads,
  type JellyWorkerPayload,
} from './jelly-worker-payload.js'
import { nativeCancellationSlices, type NativeCancellationSlice } from './native-cancellation.js'
import { inspectCapturedHostForwardings } from './native-host-capture.js'
import { analyzePreparedEffectsProject, position } from './project.js'
import {
  report,
  sourceIssue,
  type AnalysisLocation,
  type AnalysisObligation,
  type AnalysisReport,
  type DirectEffectObligation,
} from './report.js'
import { inspectWorkerSource } from './worker-source.js'

export interface JellyProjectOptions {
  readonly engineDir: string
  readonly entry: string
  readonly baseDir?: string
  readonly timeoutSeconds?: number
  readonly memoryLimitMiB?: number
  readonly opaquePackages?: readonly string[]
  readonly publications?: boolean
  readonly reactions?: boolean
  readonly startups?: boolean
  readonly timers?: boolean
  readonly middleware?: boolean
  readonly multicast?: boolean
  readonly workers?: boolean
  readonly providers?: readonly {
    readonly source: string
    readonly component: string
    readonly provision: number
    readonly member: string
  }[]
}

export interface PreparedJellyEffectsProject extends JellyProjectSnapshot {
  readonly config: string
  analyzeSource(program: ts.Program, source: ts.SourceFile): AnalysisReport
  projectReport(): AnalysisReport
}

export interface JellyRefinement {
  readonly target: FrameworkSourceSpan
  /** Related source sites retain their own phases, conditions, and evidence. */
  readonly relatedSourceObligations: readonly DirectEffectObligation[]
}

function fileStamp(path: string): string {
  const stat = statSync(path, { bigint: true })
  return [stat.dev, stat.ino, stat.mode, stat.size, stat.mtimeNs, stat.ctimeNs].join(':')
}

function observeParsedInputs(inputs: readonly JellyParsedInput[]) {
  const checked: { readonly file: string; readonly canonical: string; readonly stamp: string }[] = []
  let unchanged = true
  try {
    for (const input of inputs) {
      const { file, canonical, sha256 } = input
      const stamp = fileStamp(file)
      const fingerprint = createHash('sha256').update(readFileSync(file, 'utf8')).digest('hex')
      if (realpathSync(file) !== canonical || fingerprint !== sha256 || fileStamp(file) !== stamp) {
        unchanged = false
        break
      }
      checked.push({ file, canonical, stamp })
    }
  } catch {
    unchanged = false
  }
  return () => {
    if (!unchanged) return false
    try {
      unchanged = checked.every(
        ({ file, canonical, stamp }) => realpathSync(file) === canonical && fileStamp(file) === stamp,
      )
    } catch {
      unchanged = false
    }
    return unchanged
  }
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

/** Check direct effects using the same bound project analysis exposed to ESLint. */
export async function analyzeJellyEffectsProject(config: string, options: JellyProjectOptions) {
  return (await prepareJellyEffectsProject(config, options)).projectReport()
}

/** Prepare one in-process compiler snapshot, one candidate run, and their shared reports. */
export async function prepareJellyEffectsProject(
  config: string,
  requested: JellyProjectOptions,
): Promise<PreparedJellyEffectsProject> {
  const options = structuredClone(requested)
  const {
    snapshot,
    config: path,
    entry,
    digest,
    current,
    inspection,
  } = await inspectProject(config, options)
  const { program } = snapshot
  const published = new WeakMap<ts.SourceFile, AnalysisReport>()
  let projectReport: AnalysisReport | undefined
  const handoffs = new Map(inspection.handoffs.map((decision) => [decision.source, decision]))
  const resourceHandoffs = new Map(
    inspection.resourceHandoffs.map((decision) => [decision.source, decision]),
  )
  const builtInResources = new Map(
    inspection.builtInResources.map(({ source, jellyCoverage }) => [source, jellyCoverage]),
  )
  const publications = new Map(
    inspection.publications.map((decision) => [decision.source.ownership, decision]),
  )
  type Route =
    | { readonly kind: 'reaction'; readonly decision: ReactionRefinement }
    | { readonly kind: 'startup'; readonly decision: StartupRefinement }
    | { readonly kind: 'timer'; readonly decision: TimerRefinement }
    | { readonly kind: 'middleware'; readonly decision: MiddlewareRefinement }
    | { readonly kind: 'multicast'; readonly decision: MulticastRefinement }
  const sourceRoutes = new Map<string, Route[]>()
  const routes: readonly Route[] = [
    ...inspection.reactions.map((decision) => ({ kind: 'reaction', decision }) as const),
    ...inspection.startups.map((decision) => ({ kind: 'startup', decision }) as const),
    ...inspection.timers.map((decision) => ({ kind: 'timer', decision }) as const),
    ...inspection.middleware.map((decision) => ({ kind: 'middleware', decision }) as const),
    ...inspection.multicast.map((decision) => ({ kind: 'multicast', decision }) as const),
  ]
  for (const route of routes) {
    const path = route.decision.source.site.file
    const list = sourceRoutes.get(path)
    if (list) list.push(route)
    else sourceRoutes.set(path, [route])
  }
  const workersByFile = new Map<string, JellyWorkerPayload[]>()
  for (const payload of inspection.workerPayloads ?? []) {
    const file = payload.source.file
    if (!file) continue
    const path = realpathSync(file)
    const group = workersByFile.get(path)
    if (group) group.push(payload)
    else workersByFile.set(path, [payload])
  }
  function analyzeSource(compiler: ts.Program, source: ts.SourceFile): AnalysisReport {
    if (compiler === program) {
      const existing = published.get(source)
      if (existing) return existing
    }
    const local = analyzeEffectsSource(compiler, source)
    const diagnostics = [...local.diagnostics]
    let changed = false
    const obligations: AnalysisObligation[] = local.obligations.map((obligation) => {
      if (obligation.kind !== 'direct-effects' || obligation.verdict !== 'verified') {
        return obligation
      }
      const builtInResource = builtInResources.get(obligation)
      if (builtInResource) {
        changed = true
        if (builtInResource.verdict === 'unknown') {
          const driver =
            obligation.evidence.kind === 'async-work-ownership' && obligation.evidence.builtInDriver
          const subject =
            'the installed ' + (driver ? builtInNodeResource(driver.kind).label : 'resource driver')
          diagnostics.push(
            sourceIssue(
              {
                code: 'EFFECTS_JELLY_RESOURCE_DRIVER_COVERAGE',
                path: [],
                message:
                  builtInResource.missing === 'source'
                    ? 'No candidate coverage is bound to ' + subject + ' in this compiler program.'
                    : 'Candidate coverage of ' +
                      subject +
                      ' is incomplete at ' +
                      builtInResource.missing +
                      '.',
              },
              'unknown',
              obligation,
            ),
          )
        }
        return { ...obligation, jellyCoverage: builtInResource }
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
    if (routes.length && compiler === program) {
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
        } else if (kind === 'timer') {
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
        } else if (kind === 'multicast') {
          obligations.push({
            ...location,
            kind: 'multicast-routing',
            verdict: decision.verdict,
            evidence: {
              ...summary,
              kind: 'multicast-source-route',
              ...(decision.verdict === 'verified'
                ? { conditionalOn: decision.conditionalOn, assumptions: decision.assumptions }
                : { missing: decision.missing }),
            },
          })
        } else {
          obligations.push({
            ...location,
            kind: 'middleware-routing',
            verdict: decision.verdict,
            evidence: {
              ...summary,
              kind: 'middleware-source-route',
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
                      : kind === 'timer'
                        ? 'EFFECTS_JELLY_TIMER_COVERAGE'
                        : kind === 'multicast'
                          ? 'EFFECTS_JELLY_MULTICAST_COVERAGE'
                          : 'EFFECTS_JELLY_MIDDLEWARE_COVERAGE',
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
    if (compiler === program && workersByFile.size) {
      for (const worker of workersByFile.get(realpathSync(source.fileName)) ?? []) {
        changed = true
        const location = worker.factory
        obligations.push({
          ...location,
          kind: 'worker-read-only',
          verdict: worker.verdict,
          evidence: {
            kind: 'worker-payload-source',
            ...(worker.entry.status === 'bound' && {
              entry: worker.entry.file,
              sha256: worker.entry.sha256,
            }),
            launch: worker.launch,
            sourceVerdict: worker.readOnly.verdict,
          },
        })
        if (worker.verdict === 'unknown') {
          diagnostics.push(
            sourceIssue(
              {
                code: 'EFFECTS_JELLY_WORKER_PAYLOAD',
                path: [],
                message: worker.reason ?? 'The Worker payload needs independent effect evidence.',
              },
              'unknown',
              location,
            ),
          )
        }
      }
    }
    const result = changed
      ? report(
          local.components ?? 0,
          diagnostics,
          obligations,
          local.coverage.sources,
          'effects',
          local.structuralWords,
        )
      : local
    if (compiler === program) published.set(source, result)
    return result
  }

  function stale(file: string) {
    return report(
      0,
      [
        sourceIssue(
          {
            code: 'EFFECTS_JELLY_SNAPSHOT',
            path: [],
            message: 'The saved compiler inputs changed before Jelly evidence could be applied.',
          },
          'unknown',
          { file },
        ),
      ],
      [],
      0,
      'effects',
    )
  }
  const prepared: PreparedJellyEffectsProject = {
    ...snapshot,
    config: path,
    digest,
    current,
    analyzeSource(compiler, source) {
      if (compiler !== program || program.getSourceFile(source.fileName) !== source || !current())
        return stale(source.fileName)
      return analyzeSource(compiler, source)
    },
    projectReport() {
      if (!current()) return stale(path)
      if (projectReport) return projectReport
      const analyzed = analyzePreparedEffectsProject(path, { ...snapshot, analyzeSource })
      const { diagnostics } = inspection.engine
      const result = diagnostics.incomplete
        ? report(
            analyzed.components ?? 0,
            [
              ...analyzed.diagnostics,
              sourceIssue(
                {
                  code: 'EFFECTS_JELLY_ENGINE_INCOMPLETE',
                  path: [],
                  message: diagnostics.issues[0]?.message ?? 'Jelly analysis did not complete.',
                },
                'unknown',
                { file: entry, line: 1, column: 1 },
              ),
            ],
            analyzed.obligations,
            analyzed.coverage.sources,
            'effects',
            analyzed.structuralWords,
          )
        : analyzed
      return current() ? (projectReport = result) : stale(path)
    },
  }
  return Object.freeze(prepared)
}

async function inspectProject(config: string, options: JellyProjectOptions) {
  const file = resolve(config)
  const baseDir = realpathSync(options.baseDir ?? dirname(file))
  const entry = realpathSync(resolve(baseDir, options.entry))
  const snapshot = createJellyProjectSnapshot(file)
  const { program } = snapshot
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
  const middleware = options.middleware ? inspectMiddlewareCoverage(program, entry) : undefined
  const multicast = options.multicast ? inspectMulticastCoverage(program, entry) : undefined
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
  const sourceObligations = [...sources.values()].flatMap(
    (source) => analyzeEffectsSource(program, source).obligations,
  )
  const resourceObligations = sourceObligations.filter(isNativeResourceHandoff)
  const builtInResources = inspectBuiltInResources(program, sources, sourceObligations)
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
    ...builtInResources.demands,
    ...providers,
    ...(publications?.demands ?? []),
    ...(reactions?.demands ?? []),
    ...(options.startups ? (startups?.demands ?? []) : []),
    ...resourceHandoffs.demands,
    ...(timers?.demands ?? []),
    ...(middleware?.demands ?? []),
    ...(multicast?.demands ?? []),
  ]
  const cancellationCuts = [...sources.values()].flatMap((source) =>
    nativeCancellationSlices(program, source).map((cut) => {
      if (cut.status === 'unresolved') return { cut }
      const attempt = locate(sources, cut.operation, ts.isCallExpression)
      const helper = locate(sources, cut.helper, callable)
      if (!attempt || !helper) return { cut }
      const site = jellySourceSpan(attempt)
      const target = jellySourceSpan(helper)
      if (!queryable(site) || !queryable(target)) return { cut }
      return { cut, site, target }
    }),
  )
  const syntax = effectDeclarations(program)
  const hostPaths = [...sources.values()].flatMap((source) =>
    inspectCapturedHostForwardings(program, source).map((path) => {
      const capture = {
        site: jellySourceSpan(path.captureCall),
        entry: jellySourceSpan(path.captureFactory),
      }
      const adapter = {
        site: jellySourceSpan(path.adapterCall),
        entry: jellySourceSpan(path.adapter),
      }
      const invocation =
        path.forwarding.status === 'forwarded' &&
        locate(sources, path.forwarding.invocation, ts.isCallExpression)
      const site = invocation ? jellySourceSpan(invocation) : undefined
      const registrations = site
        ? capturedCallbackRegistrations(syntax, path.captureOperation, model.callbackRegistrations)
        : []
      const flows: JellyHostIngressFlow[] = site
        ? registrations.map((registration) => ({
            site,
            capture,
            adapter,
            registration: {
              site: authenticate(registration.site),
              component: authenticate(registration.component),
              activation: authenticate(registration.activation),
              entry: authenticate(registration.entry),
              handlerIndex: registration.handlerIndex,
              ...(registration.scopeIndex !== undefined && { scopeIndex: registration.scopeIndex }),
            },
          }))
        : []
      return { source: path.source, forwarding: path.forwarding, capture, adapter, flows }
    }),
  )
  const hostIngressFlows = hostPaths.flatMap(({ flows }) =>
    flows.filter(({ site, capture, adapter, registration }) =>
      [
        site,
        capture.site,
        capture.entry,
        adapter.site,
        adapter.entry,
        registration.site,
        registration.component,
        registration.activation,
        registration.entry,
      ].every(queryable),
    ),
  )
  const sites = [
    ...candidates.map(({ site }) => site),
    ...cancellationCuts.flatMap(({ site }) => (site ? [site] : [])),
    ...hostPaths.flatMap(({ capture, adapter }) =>
      [capture, adapter].flatMap(({ site, entry }) => (queryable(entry) ? [site] : [])),
    ),
    ...hostIngressFlows.map(({ site }) => site),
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
  const { inputs, resolverInputs, ...observed } = await analyzeJelly({
    observeInputs: true,
    engineDir: options.engineDir,
    baseDir,
    projectConfig: file,
    entries: [entry],
    queries,
    frameworkCalls: candidates,
    hostIngressFlows,
    resourcePairs: [...resourcePairs, ...builtInResources.pairs].filter(
      ({ site, acquire, release, lease, factory }) =>
        [
          site,
          acquire,
          release,
          lease,
          factory?.site,
          factory?.entry,
          factory?.record,
          factory?.freeze,
          factory?.leaseFreeze,
        ].every((span) => !span || queryable(span)),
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
    ...(middleware && {
      middlewareFlows: middleware.flows.filter(
        ({ site, use, scopeSite, scopeEntry, service, projection, selector, registrations }) =>
          [
            site,
            use,
            scopeSite,
            scopeEntry,
            service,
            projection,
            selector,
            ...registrations.flatMap(
              ({ site, use, component, activation, entry, projection, selector, order, next }) => [
                site,
                use,
                component,
                activation,
                entry,
                projection,
                selector,
                order,
                ...(next ? [next.site] : []),
              ],
            ),
          ].every(queryable),
      ),
    }),
    ...(multicast && {
      multicastFlows: multicast.flows.filter(
        (flow) =>
          multicastPublisherPath(flow).every(queryable) &&
          flow.registrations.every((registration) =>
            multicastCallerPath(flow, registration).every(queryable),
          ),
      ),
    }),
    timeoutSeconds: options.timeoutSeconds,
    memoryLimitMiB: options.memoryLimitMiB,
    opaquePackages: options.opaquePackages,
  })
  const workerGraphs = options.workers
    ? await inspectWorkerModuleGraphs(
        builtInResources.resources.flatMap(({ source }) => {
          const file = source.file && sources.get(realpathSync(source.file))
          const inspected = file && inspectWorkerSource(program, file, source, baseDir)
          return inspected ? [inspected] : []
        }),
        {
          engineDir: options.engineDir,
          baseDir,
          timeoutSeconds: options.timeoutSeconds,
          memoryLimitMiB: options.memoryLimitMiB,
          opaquePackages: options.opaquePackages,
        },
      )
    : undefined
  const currentInputs = observeParsedInputs([...(inputs ?? []), ...(workerGraphs?.inputs ?? [])])
  const currentResolution = jellyResolverCurrent([
    ...(resolverInputs ?? []),
    ...(workerGraphs?.resolverInputs ?? []),
  ])
  const current = () => snapshot.current() && currentInputs() && currentResolution()
  const engine = current()
    ? observed
    : {
        ...observed,
        diagnostics: {
          ...observed.diagnostics,
          incomplete: true,
          issues: [
            ...observed.diagnostics.issues,
            { message: 'The saved compiler inputs changed during Jelly analysis.' },
          ],
        },
      }
  const refined = new Set<string>()
  const refinements: JellyRefinement[] = []
  for (const { kind, entry: endpoint } of engine.modeledCalls) {
    if (kind === 'host-ingress-callback') continue
    const key = spanKey(endpoint)
    const target = targets.get(key)
    const source = target && sources.get(target.file)
    if (!target || !source || refined.has(key)) continue
    refined.add(key)
    refinements.push(reportForEntry(program, source, target))
  }
  const coverage = auditJellyCoverage(selected, engine)
  const builtInCoverage = refineBuiltInResources(builtInResources.resources, coverage)
  const workerPayloads =
    workerGraphs &&
    refineWorkerPayloads(
      workerGraphs.pending,
      new Set(
        builtInCoverage.flatMap(({ source, jellyCoverage }) =>
          jellyCoverage.verdict === 'covered' ? [source] : [],
        ),
      ),
      current(),
    )

  const ordinaryCalls = new Map(engine.raw.map((row) => [jellySpanKey(row.site), row]))
  const exactOrdinaryCall = (
    site: JellySourceSpan | undefined,
    target: JellySourceSpan | undefined,
  ) => {
    const observed = site && ordinaryCalls.get(jellySpanKey(site))
    return !engine.diagnostics.incomplete &&
      target &&
      observed?.status === 'mapped' &&
      !observed.native &&
      !observed.external &&
      observed.targets.length === 1 &&
      jellySpanKey(observed.targets[0]) === jellySpanKey(target)
      ? 'exact'
      : 'unknown'
  }
  const nativeCancellation = cancellationCuts.map(
    ({
      cut,
      site,
      target,
    }): {
      readonly source: NativeCancellationSlice
      readonly helperCandidate: 'exact' | 'unknown'
      readonly verdict: 'unknown'
    } => ({
      source: cut,
      helperCandidate: exactOrdinaryCall(site, target),
      verdict: 'unknown',
    }),
  )
  const compilerCurrent = snapshot.current()
  const deliveryKey = (site: JellySourceSpan, entry: JellySourceSpan, registration: JellySourceSpan) =>
    JSON.stringify([jellySpanKey(site), jellySpanKey(entry), jellySpanKey(registration)])
  const delivered = new Set(
    engine.modeledCalls.flatMap(({ kind, site, entry, registration }) =>
      kind === 'host-ingress-callback' && registration ? [deliveryKey(site, entry, registration)] : [],
    ),
  )
  const hostForwardings = hostPaths.map(({ source, forwarding, capture, adapter, flows }) => {
    const candidates = {
      capture: exactOrdinaryCall(capture.site, capture.entry),
      adapter: exactOrdinaryCall(adapter.site, adapter.entry),
    }
    return {
      source,
      forwarding: compilerCurrent
        ? forwarding
        : {
            status: 'unknown' as const,
            reason: 'The saved compiler inputs changed during Jelly analysis.',
          },
      candidates,
      deliveries: flows.map(
        ({ site, registration }) =>
          ({
            registration: registration.site,
            handler: registration.entry,
            candidate:
              candidates.capture === 'exact' &&
              candidates.adapter === 'exact' &&
              delivered.has(deliveryKey(site, registration.entry, registration.site))
                ? 'modeled'
                : 'unknown',
            verdict: 'unknown',
          }) as const,
      ),
      boundary: {
        nativeAdmission: 'unknown',
        physicalSelection: 'unknown',
        callerSignalLineage: 'unknown',
        nativeSettlement: 'unknown',
        teardown: 'unknown',
      } as const,
      verdict: 'unknown' as const,
    }
  })
  const digest = createHash('sha256')
    .update(
      JSON.stringify([
        snapshot.digest,
        entry,
        baseDir,
        process.versions.node,
        engine.engine,
        engine.diagnostics,
        options.timeoutSeconds,
        options.memoryLimitMiB,
        options.opaquePackages,
        inputs,
        resolverInputs,
        coverage,
        workerPayloads,
        workerGraphs?.resolverInputs,
      ]),
    )
    .digest('hex')
  return {
    snapshot,
    config: realpathSync(file),
    entry,
    digest,
    current,
    inspection: {
      kind: 'jelly-candidates' as const,
      model,
      engine,
      refinements,
      coverage,
      ...(nativeCancellation.length && { nativeCancellation }),
      ...(hostForwardings.length && { hostForwardings }),
      handoffs: refineNativeHandoffs(handoffs, coverage),
      builtInResources: builtInCoverage,
      ...(workerPayloads && { workerPayloads }),
      publications: refinePublications(publications?.publications ?? [], coverage),
      reactions: refineReactions(reactions?.reactions ?? [], coverage),
      startups: refineStartups(options.startups ? (startups?.startups ?? []) : [], coverage),
      resourceHandoffs: refineResourceHandoffs(resourceHandoffs.handoffs, coverage),
      timers: refineTimers(timers?.timers ?? [], coverage),
      middleware: refineMiddleware(middleware?.middleware ?? [], coverage),
      multicast: refineMulticasts(multicast?.multicasts ?? [], coverage),
    },
  }
}
