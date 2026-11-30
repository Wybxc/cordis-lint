import { realpathSync } from 'node:fs'
import ts from 'typescript'
import { unwrap } from './effects-reachability.js'
import { analyzeEffectsSource } from './effects-source.js'
import type { FrameworkModel } from './framework-model.js'
import {
  jellySlotKey,
  jellySourceSpan,
  jellySpanKey,
  type JellyCoverageAudit,
  type JellyCoverageDemand,
} from './jelly-coverage.js'
import type { JellyResourcePair, JellySourceSpan } from './jelly-engine.js'
import { inlineResourceDriver } from './native-file-release.js'
import type { AnalysisLocation, AnalysisReport, DirectEffectObligation } from './report.js'

type NativeHandoffObligation = DirectEffectObligation & {
  readonly evidence: Extract<DirectEffectObligation['evidence'], { kind: 'native-file-handoff' }>
}

export function isNativeHandoff(
  obligation: AnalysisReport['obligations'][number],
): obligation is NativeHandoffObligation {
  return obligation.kind === 'direct-effects' && obligation.evidence.kind === 'native-file-handoff'
}

export interface NativeHandoffSource {
  readonly source: NativeHandoffObligation
  readonly demands: readonly JellyCoverageDemand[]
}

const handoffSlots = [
  ['acquire', 'resource-acquire'],
  ['factory', 'javascript'],
  ['private-release', 'private-release'],
  ['close', 'javascript'],
] as const
type HandoffSlot = (typeof handoffSlots)[number][0]

export type JellyHandoffDecision = {
  readonly source: NativeHandoffObligation
  readonly slots: readonly {
    readonly kind: HandoffSlot
    readonly status: 'covered' | 'unknown'
    readonly demand?: JellyCoverageDemand
  }[]
} & (
  | { readonly verdict: 'verified' | 'refuted' }
  | { readonly verdict: 'unknown'; readonly missing: 'source' | HandoffSlot }
)

/** Join positive source evidence with exact candidate coverage at each authored site. */
export function refineNativeHandoffs(
  handoffs: readonly NativeHandoffSource[],
  coverage: JellyCoverageAudit,
): readonly JellyHandoffDecision[] {
  const audited = new Map(coverage.slots.map((slot) => [jellySlotKey(slot), slot]))
  return handoffs.map(({ source, demands }) => {
    const seen = new Set<string>()
    const slots = handoffSlots.map(([kind, relation], index) => {
      const demand = demands[index]
      const key = demand && jellySlotKey(demand)
      const row = key && !seen.has(key) ? audited.get(key) : undefined
      if (key) seen.add(key)
      const [expected] = row?.required ?? []
      const covered =
        !coverage.engineIncomplete &&
        row?.status === 'covered' &&
        row.required.length === 1 &&
        expected?.kind === 'known' &&
        demand?.relation === relation &&
        demand.evidence.kind === 'known' &&
        (kind !== 'private-release' || demand.evidence.lease !== undefined) &&
        jellySpanKey(expected.target) === jellySpanKey(demand.evidence.target) &&
        (expected.lease && jellySpanKey(expected.lease)) ===
          (demand.evidence.lease && jellySpanKey(demand.evidence.lease))
      const status = covered ? 'covered' : 'unknown'
      return { kind, status, ...(demand && { demand }) } as const
    })
    if (source.verdict === 'refuted' && source.evidence.disposition === 'abandoned-before-transfer') {
      return { source, slots, verdict: 'refuted' }
    }
    if (source.verdict !== 'verified' || source.evidence.disposition !== 'protected-transfer') {
      return { source, slots, verdict: 'unknown', missing: 'source' }
    }
    const first = slots.find(({ status }) => status === 'unknown')
    return first
      ? { source, slots, verdict: 'unknown', missing: first.kind }
      : { source, slots, verdict: 'verified' }
  })
}

/** Match the source analyzer's exact occurrence to the authored syntax node. */
function locate<T extends ts.Node>(
  sources: ReadonlyMap<string, ts.SourceFile>,
  location: AnalysisLocation,
  match: (node: ts.Node) => node is T,
): T | undefined {
  const { file, line, column, endLine, endColumn } = location
  if (!file || !line || !column || !endLine || !endColumn) return
  const source = sources.get(realpathSync(file))
  if (!source) return
  const start = source.getPositionOfLineAndCharacter(line - 1, column - 1)
  const end = source.getPositionOfLineAndCharacter(endLine - 1, endColumn - 1)
  function visit(node: ts.Node): T | undefined {
    const at = node.getStart(source)
    if (at > start || node.end < end) return
    if (at === start && node.end === end && match(node)) return node
    return ts.forEachChild(node, visit)
  }
  return visit(source)
}

const callable = (node: ts.Node): node is ts.FunctionLikeDeclaration =>
  ts.isFunctionDeclaration(node) ||
  ts.isFunctionExpression(node) ||
  ts.isArrowFunction(node) ||
  ts.isMethodDeclaration(node)

/** Collect independent source demands and exact private lease allocation anchors. */
export function inspectNativeHandoffCoverage(
  program: ts.Program,
  model: FrameworkModel,
): {
  demands: readonly JellyCoverageDemand[]
  resourcePairs: readonly JellyResourcePair[]
  handoffs: readonly NativeHandoffSource[]
} {
  const sources = new Map(
    program
      .getSourceFiles()
      .filter((source) => !source.isDeclarationFile && !program.isSourceFileFromExternalLibrary(source))
      .map((source) => [realpathSync(source.fileName), source]),
  )
  const acquireSites = new Map<string, JellySourceSpan[]>()
  const key = ({ file, start, end }: JellySourceSpan) => JSON.stringify([file, start, end])
  for (const { kind, site, entry } of model.calls) {
    if (kind !== 'resource-acquire') continue
    const previous = acquireSites.get(key(site))
    if (previous) previous.push(entry)
    else acquireSites.set(key(site), [entry])
  }
  const locateSpan = <T extends ts.Node>(
    location: AnalysisLocation,
    match: (node: ts.Node) => node is T,
  ) => {
    const node = locate(sources, location, match)
    return node && jellySourceSpan(node)
  }
  const pairKey = ({ site, acquire, release }: JellyResourcePair) =>
    JSON.stringify([key(site), key(acquire), key(release)])
  const leaseSites = new Map<string, JellySourceSpan | null>()
  const handoffs: NativeHandoffSource[] = []
  // Discover demands from authored reports even when the framework graph omitted a site.
  for (const source of sources.values()) {
    for (const obligation of analyzeEffectsSource(program, source).obligations) {
      if (!isNativeHandoff(obligation)) continue
      const evidence = obligation.evidence
      const demands: JellyCoverageDemand[] = []
      handoffs.push({ source: obligation, demands })
      const scopeCall = locate(sources, evidence.scopeCall, ts.isCallExpression)
      if (!scopeCall) {
        demands.push({
          site: jellySourceSpan(source),
          callers: [],
          relation: 'resource-acquire',
          evidence: {
            kind: 'open',
            reason: 'The reported acquired-resource site could not be authenticated.',
          },
        })
        continue
      }
      const scope = jellySourceSpan(scopeCall)
      const syntax = scopeCall.arguments.length === 2 && inlineResourceDriver(scopeCall.arguments[1])
      const pair = syntax && {
        site: scope,
        acquire: jellySourceSpan(syntax.acquireEntry),
        release: jellySourceSpan(syntax.releaseEntry),
      }
      const routes = acquireSites.get(key(scope))
      const exactDriver =
        pair && routes?.length && routes.every((route) => key(route) === key(pair.acquire))
      demands.push({
        site: scope,
        callers: [],
        relation: 'resource-acquire',
        evidence:
          pair && exactDriver
            ? { kind: 'known', target: pair.acquire }
            : {
                kind: 'open',
                reason: 'The managed driver entry did not have an exact framework identity.',
              },
      })

      const factory = locateSpan(evidence.factory, callable)
      const acquire = locateSpan(evidence.acquireCall, ts.isCallExpression)
      demands.push({
        site: acquire ?? scope,
        callers: [scope],
        relation: 'javascript',
        evidence:
          factory && acquire
            ? { kind: 'known', target: factory }
            : { kind: 'open', reason: 'The authored factory call or callable could not be located.' },
      })

      const transfer =
        obligation.verdict === 'verified' && evidence.disposition === 'protected-transfer'
          ? locate(sources, evidence.transfer, ts.isReturnStatement)?.expression
          : undefined
      const literal = transfer && unwrap(transfer)
      const lease =
        literal && ts.isObjectLiteralExpression(literal) ? jellySourceSpan(literal) : undefined
      demands.push({
        site: scope,
        callers: pair ? [pair.acquire] : [],
        relation: 'private-release',
        evidence: pair
          ? { kind: 'known', target: pair.release, ...(lease && { lease }) }
          : {
              kind: 'open',
              reason: 'The release could not be paired with the exact own acquisition method.',
            },
      })
      if (pair && lease) {
        const identity = pairKey(pair)
        const previous = leaseSites.get(identity)
        leaseSites.set(
          identity,
          previous === undefined || (previous && key(previous) === key(lease)) ? lease : null,
        )
      }

      const release = locateSpan(evidence.releaseCall, ts.isCallExpression)
      const releaseEntry =
        evidence.disposition === 'protected-transfer'
          ? locateSpan(evidence.releaseEntry, callable)
          : undefined
      demands.push({
        site: release ?? scope,
        callers: [scope],
        relation: 'javascript',
        evidence:
          release && releaseEntry && obligation.verdict === 'verified'
            ? { kind: 'known', target: releaseEntry }
            : {
                kind: 'open',
                reason: 'This release receiver lacks an authored private lease identity.',
              },
      })
    }
  }
  const resourcePairs = new Map<string, JellyResourcePair>()
  const authenticate = (span: JellySourceSpan): JellySourceSpan => ({
    ...span,
    sha256: model.sources[span.file],
  })
  for (const { site, acquire, release } of model.resourcePairs) {
    const pair = {
      site: authenticate(site),
      acquire: authenticate(acquire),
      release: authenticate(release),
    }
    const identity = pairKey(pair)
    const lease = leaseSites.get(identity)
    resourcePairs.set(identity, { ...pair, ...(lease && { lease }) })
  }
  return {
    demands: handoffs.flatMap(({ demands }) => demands),
    resourcePairs: [...resourcePairs.values()],
    handoffs,
  }
}

/** Build the source demands of the supported FileHandle handoff. */
export function nativeHandoffCoverageEnvelope(
  program: ts.Program,
  model: FrameworkModel,
): readonly JellyCoverageDemand[] {
  return inspectNativeHandoffCoverage(program, model).demands
}
