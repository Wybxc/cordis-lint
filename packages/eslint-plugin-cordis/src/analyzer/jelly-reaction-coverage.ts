import ts from 'typescript'
import {
  jellySlotKey,
  jellySourceSpan,
  jellySpanKey,
  type JellyCoverageAudit,
  type JellyCoverageDemand,
} from './jelly-coverage.js'
import type { JellyReactionEndpoint, JellyReactionFlow, JellySourceSpan } from './jelly-engine.js'
import { reactionCallerPath, type JellyReactionRole } from './jelly-reaction-engine.js'
import {
  hasReactionSignature,
  inspectReactionSourceAuthority,
  type ReactionSourceAuthorityEvidence,
} from './reaction-source.js'

type ReactionRelation = `reaction-${JellyReactionRole}`

type ReactionDemand = JellyCoverageDemand & { readonly relation: ReactionRelation }

type ReactionSource = {
  readonly site: JellySourceSpan
  readonly demands: readonly ReactionDemand[]
} & (
  | {
      readonly authority: ReactionSourceAuthorityEvidence
      readonly flows: readonly JellyReactionFlow[]
    }
  | { readonly reason: string }
)

export type ReactionRefinement = {
  readonly source: ReactionSource
  readonly slots: readonly {
    readonly kind: ReactionRelation
    readonly status: 'covered' | 'unknown'
    readonly demand: ReactionDemand
  }[]
} & (
  | {
      readonly verdict: 'verified'
      readonly conditionalOn: 'runtime-admits-exact-endpoints'
      readonly premises: ReactionSourceAuthorityEvidence['premises']
    }
  | { readonly verdict: 'unknown'; readonly missing: 'source' | ReactionRelation }
)

type Occurrence = ReactionSourceAuthorityEvidence['site']
type Lookup = (occurrence: Occurrence) => JellySourceSpan | undefined

/** Each role has a separate proof context even when both handles come from one install site. */
function demandsFor(flow: JellyReactionFlow): readonly ReactionDemand[] {
  const targets = [
    ['owner', flow.owner.component],
    ['subject', flow.subject.component],
    ['activation', flow.entry],
  ] as const
  return targets.map(([role, target]) => ({
    site: flow.site,
    callers: reactionCallerPath(flow, role),
    relation: `reaction-${role}`,
    evidence: { kind: 'known', target },
  }))
}

function openReaction(site: JellySourceSpan, reason: string): ReactionSource {
  return {
    site,
    reason,
    demands: [
      { site, callers: [], relation: 'reaction-activation', evidence: { kind: 'open', reason } },
    ],
  }
}

function reactionFlows(
  authority: ReactionSourceAuthorityEvidence,
  lookup: Lookup,
): readonly JellyReactionFlow[] | undefined {
  const span = (occurrence: Occurrence) => {
    const value = lookup(occurrence)
    if (value?.sha256 === authority.sourceSha256) return value
  }
  const { paths } = authority
  const entry = authority.activation && span(authority.activation)
  const site = span(authority.site)
  const runtime = span(authority.runtime)
  const declaration = span(authority.declaration)
  const component = span(authority.component)
  const service = span(authority.service)
  const projection = authority.projection && span(authority.projection)
  const owner = span(authority.owner)
  const subject = span(authority.subject)
  if (
    !entry ||
    !site ||
    !runtime ||
    !declaration ||
    !component ||
    !service ||
    (authority.projection && !projection) ||
    !owner ||
    !subject ||
    paths.length === 0
  )
    return
  function endpoint(
    component: JellySourceSpan,
    occurrence: Occurrence,
    route: (typeof paths)[number]['ownerFrames'],
  ): JellyReactionEndpoint | undefined {
    const install = span(occurrence)
    if (!install) return
    const frames: JellyReactionEndpoint['frames'][number][] = []
    for (const frame of route) {
      const site = span(frame.site)
      const entry = span(frame.entry)
      if (!site || !entry) return
      frames.push({ site, entry })
    }
    return { component, install, frames }
  }
  const flows: JellyReactionFlow[] = []
  for (const path of paths) {
    const caller = span(path.call)
    const left = endpoint(owner, path.ownerInstall, path.ownerFrames)
    const right = endpoint(subject, path.subjectInstall, path.subjectFrames)
    if (!caller || !left || !right) return
    flows.push({
      site,
      caller,
      runtime,
      declaration,
      component,
      entry,
      service,
      ...(projection && { projection }),
      owner: left,
      subject: right,
    })
  }
  return flows
}

const rangeKey = (start: number, end: number) => JSON.stringify([start, end])

/** Build finite role-specific demands from authored host code before querying Jelly. */
export function inspectReactionCoverage(program: ts.Program): {
  readonly demands: readonly ReactionDemand[]
  readonly reactions: readonly ReactionSource[]
  readonly flows: readonly JellyReactionFlow[]
} {
  const checker = program.getTypeChecker()
  const reactions: ReactionSource[] = []
  const flows: JellyReactionFlow[] = []
  for (const source of program.getSourceFiles()) {
    if (source.isDeclarationFile || program.isSourceFileFromExternalLibrary(source)) continue
    const module = checker.getSymbolAtLocation(source)
    const entries = new Map<ts.Node, string>()
    if (module) {
      for (const exported of checker.getExportsOfModule(module)) {
        const node = exported.valueDeclaration
        if (node && ts.isFunctionDeclaration(node) && node.getSourceFile() === source && node.body)
          entries.set(node, exported.name)
      }
    }
    const spans = new Map<string, ts.Node>()
    const calls: { node: ts.CallExpression; entry?: string }[] = []
    function visit(node: ts.Node, entry?: string): void {
      const parentEntry = entries.get(node) ?? entry
      if (
        ts.isCallExpression(node) ||
        ts.isObjectLiteralExpression(node) ||
        ts.isFunctionDeclaration(node) ||
        ts.isArrowFunction(node) ||
        ts.isFunctionExpression(node)
      ) {
        spans.set(rangeKey(node.getStart(source), node.getEnd()), node)
      }
      if (ts.isCallExpression(node) && hasReactionSignature(node, checker)) {
        calls.push({ node, entry: parentEntry })
      }
      ts.forEachChild(node, (child) => visit(child, parentEntry))
    }
    visit(source)
    const lookup: Lookup = ({ file, offset, end }) => {
      const node = file === source.fileName && spans.get(rangeKey(offset, end))
      if (node) return jellySourceSpan(node)
    }
    for (const { node, entry } of calls) {
      const site = jellySourceSpan(node)
      if (!entry) {
        reactions.push(
          openReaction(site, 'Expected an exact exported host function for this reaction.'),
        )
        continue
      }
      const result = inspectReactionSourceAuthority(program, source, {
        entry,
        offset: site.start,
        end: site.end,
      })
      if (result.status === 'unknown') {
        reactions.push(openReaction(site, result.reason))
        continue
      }
      const bound = reactionFlows(result.evidence, lookup)
      if (!bound) {
        reactions.push(
          openReaction(
            site,
            'Could not bind all authored endpoint routes and the reaction activation.',
          ),
        )
        continue
      }
      reactions.push({
        site,
        authority: result.evidence,
        flows: bound,
        demands: bound.flatMap(demandsFor),
      })
      flows.push(...bound)
    }
  }
  return { demands: reactions.flatMap(({ demands }) => demands), reactions, flows }
}

function exactTarget(
  left: JellyCoverageDemand['evidence'] | undefined,
  right: JellyCoverageDemand['evidence'],
): boolean {
  return (
    left?.kind === 'known' &&
    right.kind === 'known' &&
    jellySpanKey(left.target) === jellySpanKey(right.target) &&
    left.lease === undefined &&
    left.member === undefined &&
    right.lease === undefined &&
    right.member === undefined
  )
}

function completeSource(
  source: ReactionSource,
): source is Extract<ReactionSource, { authority: object }> {
  if ('reason' in source) return false
  const { authority, flows, site } = source
  const { activation } = authority
  if (!activation || flows.length !== authority.paths.length || flows.length === 0) return false
  const matches = (span: JellySourceSpan, occurrence: Occurrence) =>
    span.file === site.file &&
    span.sha256 === authority.sourceSha256 &&
    span.start === occurrence.offset &&
    span.end === occurrence.end
  const endpoint = (
    { component, install, frames }: JellyReactionEndpoint,
    definition: Occurrence,
    installation: Occurrence,
    route: (typeof authority.paths)[number]['ownerFrames'],
  ) =>
    matches(component, definition) &&
    matches(install, installation) &&
    frames.length === route.length &&
    frames.every(
      ({ site, entry }, index) =>
        matches(site, route[index].site) && matches(entry, route[index].entry),
    )
  if (
    !flows.every((flow, index) => {
      const path = authority.paths[index]
      return (
        matches(flow.site, authority.site) &&
        matches(flow.caller, path.call) &&
        matches(flow.runtime, authority.runtime) &&
        matches(flow.declaration, authority.declaration) &&
        matches(flow.component, authority.component) &&
        matches(flow.entry, activation) &&
        matches(flow.service, authority.service) &&
        (authority.projection
          ? !!flow.projection && matches(flow.projection, authority.projection)
          : flow.projection === undefined) &&
        endpoint(flow.owner, authority.owner, path.ownerInstall, path.ownerFrames) &&
        endpoint(flow.subject, authority.subject, path.subjectInstall, path.subjectFrames)
      )
    })
  )
    return false
  const expected = flows.flatMap(demandsFor)
  return (
    expected.length === source.demands.length &&
    new Set(expected.map(jellySlotKey)).size === expected.length &&
    expected.every((demand, index) => {
      const actual = source.demands[index]
      return (
        jellySpanKey(demand.site) === jellySpanKey(source.site) &&
        jellySlotKey(demand) === jellySlotKey(actual) &&
        exactTarget(demand.evidence, actual.evidence)
      )
    })
  )
}

/** Corroborate exact authored delivery paths under successful host admission. */
export function refineReactions(
  reactions: readonly ReactionSource[],
  coverage: JellyCoverageAudit,
): readonly ReactionRefinement[] {
  const audit = new Map(coverage.slots.map((slot) => [jellySlotKey(slot), slot]))
  return reactions.map((source) => {
    const slots = source.demands.map((demand) => {
      const row = audit.get(jellySlotKey(demand))
      const covered =
        !coverage.engineIncomplete &&
        row?.status === 'covered' &&
        row.required.length === 1 &&
        exactTarget(row.required[0], demand.evidence) &&
        row.retained.length === 1 &&
        exactTarget(row.retained[0], demand.evidence)
      return { kind: demand.relation, status: covered ? 'covered' : 'unknown', demand } as const
    })
    if (!completeSource(source)) return { source, slots, verdict: 'unknown', missing: 'source' }
    const gap = slots.find(({ status }) => status === 'unknown')
    return gap
      ? { source, slots, verdict: 'unknown', missing: gap.kind }
      : {
          source,
          slots,
          verdict: 'verified',
          conditionalOn: 'runtime-admits-exact-endpoints',
          premises: source.authority.premises,
        }
  })
}
