import { realpathSync } from 'node:fs'
import ts from 'typescript'
import {
  jellySlotKey,
  jellySourceSpan,
  jellySpanKey,
  type JellyCoverageAudit,
  type JellyCoverageDemand,
  type JellyCoverageEvidence,
} from './jelly-coverage.js'
import type { JellySourceSpan } from './jelly-engine.js'
import { callable, locate } from './jelly-source-location.js'
import type { AnalysisLocation, AnalysisObligation, DirectEffectObligation } from './report.js'

type NativeResourceHandoffObligation = DirectEffectObligation & {
  readonly evidence: Extract<DirectEffectObligation['evidence'], { kind: 'native-resource-handoff' }>
}

export function isNativeResourceHandoff(
  obligation: AnalysisObligation,
): obligation is NativeResourceHandoffObligation {
  return obligation.kind === 'direct-effects' && obligation.evidence.kind === 'native-resource-handoff'
}

const roles = [
  ['startup-task', 'startup-task'],
  ['startup-acquire', 'startup-acquire'],
  ['startup-release', 'startup-release'],
  ['compensation', 'javascript'],
] as const
type HandoffRole = (typeof roles)[number][0]

interface ResourceHandoffSource {
  readonly source: NativeResourceHandoffObligation
  readonly demands: readonly JellyCoverageDemand[]
}

export type ResourceHandoffRefinement = {
  readonly source: NativeResourceHandoffObligation
  readonly slots: readonly {
    readonly kind: HandoffRole
    readonly status: 'covered' | 'unknown'
    readonly demand?: JellyCoverageDemand
  }[]
} & (
  | { readonly verdict: 'verified' | 'refuted' }
  | { readonly verdict: 'unknown'; readonly missing: 'source' | HandoffRole }
)

function exact(
  evidence: JellyCoverageEvidence | undefined,
  target: JellySourceSpan,
  lease?: JellySourceSpan,
): boolean {
  return (
    evidence?.kind === 'known' &&
    jellySpanKey(evidence.target) === jellySpanKey(target) &&
    (evidence.lease && jellySpanKey(evidence.lease)) === (lease && jellySpanKey(lease)) &&
    evidence.member === undefined &&
    evidence.timer === undefined
  )
}

function open(
  relation: JellyCoverageDemand['relation'],
  site: JellySourceSpan,
  callers: readonly JellySourceSpan[],
  reason: string,
): JellyCoverageDemand {
  return { relation, site, callers, evidence: { kind: 'open', reason } }
}

function encloses(outer: JellySourceSpan, inner: JellySourceSpan): boolean {
  return (
    outer.file === inner.file &&
    outer.sha256 === inner.sha256 &&
    outer.start <= inner.start &&
    inner.end <= outer.end
  )
}

/** Join independently authenticated resource facts to the exact startup driver's candidate slots. */
export function inspectResourceHandoffCoverage(
  program: ts.Program,
  startupDemands: readonly JellyCoverageDemand[],
  obligations: readonly AnalysisObligation[],
): {
  readonly demands: readonly JellyCoverageDemand[]
  readonly handoffs: readonly ResourceHandoffSource[]
} {
  const sources = new Map(
    program
      .getSourceFiles()
      .filter((source) => !source.isDeclarationFile && !program.isSourceFileFromExternalLibrary(source))
      .map((source) => [realpathSync(source.fileName), source]),
  )
  const authored = <T extends ts.Node>(
    location: AnalysisLocation,
    match: (node: ts.Node) => node is T,
  ) => {
    const node = locate(sources, location, match)
    return node && jellySourceSpan(node)
  }
  const handoffs = obligations.filter(isNativeResourceHandoff).map((source): ResourceHandoffSource => {
    const { evidence } = source
    if (source.verdict === 'refuted' && evidence.disposition === 'abandoned-before-transfer')
      return { source, demands: [] }
    const scope = authored(evidence.scopeCall, ts.isCallExpression)
    const unavailable = {
      source,
      demands: scope
        ? [open('startup-acquire', scope, [], 'The source handoff path was not established.')]
        : [],
    }
    if (source.verdict !== 'verified' || evidence.disposition !== 'protected-transfer')
      return unavailable
    const acquire = authored(evidence.acquireEntry, callable)
    const release = authored(evidence.releaseEntry, callable)
    const allocation = authored(evidence.acquisition, ts.isNewExpression)
    const lease = authored(evidence.lease, ts.isObjectLiteralExpression)
    const compensation = authored(evidence.compensation, ts.isCallExpression)
    const transfer = authored(evidence.transfer, ts.isReturnStatement)
    const close = authored(evidence.release, ts.isCallExpression)
    if (
      !scope ||
      !acquire ||
      !release ||
      !allocation ||
      !lease ||
      !compensation ||
      !transfer ||
      !close ||
      !encloses(scope, acquire) ||
      ![allocation, lease, compensation, transfer].every((anchor) => encloses(acquire, anchor)) ||
      !encloses(release, close)
    )
      return unavailable

    const same = (left: JellySourceSpan, right: JellySourceSpan) =>
      jellySpanKey(left) === jellySpanKey(right)
    const acquisitionRows = startupDemands.filter(
      (row) => row.relation === 'startup-acquire' && same(row.site, scope),
    )
    const [acquisition] = acquisitionRows
    const acquisitionRoute =
      acquisitionRows.length === 1 &&
      acquisition.callers.length === 2 &&
      encloses(acquisition.callers[0], acquisition.callers[1]) &&
      encloses(acquisition.callers[1], scope) &&
      exact(acquisition.evidence, acquire)
        ? acquisition
        : undefined
    const route = acquisitionRoute?.callers ?? []
    const [start, task] = route

    const taskRows = start
      ? startupDemands.filter((row) => row.relation === 'startup-task' && same(row.site, start))
      : []
    const [taskRow] = taskRows
    const taskRoute =
      taskRows.length === 1 &&
      taskRow.callers.length === 2 &&
      encloses(taskRow.callers[0], taskRow.callers[1]) &&
      encloses(taskRow.callers[1], start) &&
      exact(taskRow.evidence, task)
        ? taskRow
        : open('startup-task', start ?? scope, [], 'The exact owning startup task was unavailable.')

    const privateContext = [...route, acquire]
    const privateSlot = { site: scope, callers: privateContext, relation: 'startup-release' } as const
    const releaseRows = startupDemands.filter((row) => jellySlotKey(row) === jellySlotKey(privateSlot))
    const [releaseRow] = releaseRows
    const releaseRoute =
      acquisitionRoute && releaseRows.length === 1 && exact(releaseRow.evidence, release, lease)
        ? releaseRow
        : open(
            'startup-release',
            scope,
            privateContext,
            'No paired startup release for this exact source lease was found.',
          )
    return {
      source,
      demands: [
        taskRoute,
        acquisitionRoute ??
          open(
            'startup-acquire',
            scope,
            route,
            'The exact startup driver acquisition was unavailable.',
          ),
        releaseRoute,
        {
          site: compensation,
          callers: [scope, acquire],
          relation: 'javascript',
          evidence: { kind: 'known', target: release },
        },
      ],
    }
  })
  return { handoffs, demands: handoffs.flatMap(({ demands }) => demands) }
}

function exactDemand(
  evidence: JellyCoverageEvidence | undefined,
  demand: JellyCoverageEvidence,
): boolean {
  return demand.kind === 'known' && exact(evidence, demand.target, demand.lease)
}

/** Source failure witnesses remain valid when the candidate graph is absent or incomplete. */
export function refineResourceHandoffs(
  handoffs: readonly ResourceHandoffSource[],
  coverage: JellyCoverageAudit,
): readonly ResourceHandoffRefinement[] {
  const rows = new Map(coverage.slots.map((row) => [jellySlotKey(row), row]))
  return handoffs.map(({ source, demands }) => {
    const slots = roles.map(([kind, relation], index) => {
      const demand = demands[index]
      const row = demand && rows.get(jellySlotKey(demand))
      const covered =
        !coverage.engineIncomplete &&
        demand?.relation === relation &&
        row?.status === 'covered' &&
        row.required.length === 1 &&
        row.retained.length === 1 &&
        exactDemand(row.required[0], demand.evidence) &&
        exactDemand(row.retained[0], demand.evidence)
      return { kind, status: covered ? 'covered' : 'unknown', ...(demand && { demand }) } as const
    })
    if (source.verdict === 'refuted' && source.evidence.disposition === 'abandoned-before-transfer')
      return { source, slots, verdict: 'refuted' }
    if (
      source.verdict !== 'verified' ||
      source.evidence.disposition !== 'protected-transfer' ||
      demands.length !== roles.length ||
      new Set(demands.map(jellySlotKey)).size !== roles.length
    )
      return { source, slots, verdict: 'unknown', missing: 'source' }
    const first = slots.find(({ status }) => status === 'unknown')
    return first
      ? { source, slots, verdict: 'unknown', missing: first.kind }
      : { source, slots, verdict: 'verified' }
  })
}
