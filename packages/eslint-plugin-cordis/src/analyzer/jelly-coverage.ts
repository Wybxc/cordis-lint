import { createHash } from 'node:crypto'
import { realpathSync } from 'node:fs'
import ts from 'typescript'
import type { JellyEngineResult, JellySourceSpan } from './jelly-engine.js'
import type { JellyMulticastFlow, JellyMulticastRegistration } from './jelly-multicast-engine.js'
import { reactionCallerPath } from './jelly-reaction-engine.js'

export type JellyCoverageRelation =
  | 'javascript'
  | 'callback-dispatch'
  | 'provider-operation'
  | 'resource-acquire'
  | 'private-release'
  | 'with-scope'
  | 'publication-scope'
  | 'publication-operation'
  | 'derivation-build'
  | 'reaction-owner'
  | 'reaction-subject'
  | 'reaction-activation'
  | 'startup-task'
  | 'startup-acquire'
  | 'startup-release'
  | 'startup-provision'
  | 'timer-task'
  | 'timer-operation'
  | 'middleware-registration'
  | 'middleware-dispatch'
  | 'middleware-next'
  | 'multicast-registration'
  | 'multicast-dispatch'

export interface JellyCoverageSlot {
  readonly site: JellySourceSpan
  readonly callers: readonly JellySourceSpan[]
  readonly relation: JellyCoverageRelation
}

export type JellyCoverageEvidence =
  | {
      readonly kind: 'known'
      readonly target: JellySourceSpan
      readonly lease?: JellySourceSpan
      readonly member?: string
      readonly timer?: { readonly kind: 'interval' | 'timeout'; readonly ref: boolean }
      readonly middleware?: {
        readonly orderKey: string
        readonly priority: number
        readonly explicitInput?: boolean
      }
    }
  | { readonly kind: 'open'; readonly reason: string }

export interface JellyCoverageDemand extends JellyCoverageSlot {
  readonly evidence: JellyCoverageEvidence
}

interface CoverageIssue {
  readonly kind:
    | 'missing-target'
    | 'missing-open'
    | 'open-source'
    | 'unexpected-target'
    | 'no-target'
    | 'unbound-source'
  readonly evidence?: JellyCoverageEvidence
}

export interface JellyCoverageAudit {
  readonly status: 'covered' | 'unknown'
  readonly engineIncomplete: boolean
  readonly slots: readonly (JellyCoverageSlot & {
    readonly status: 'covered' | 'unknown'
    readonly required: readonly JellyCoverageEvidence[]
    readonly retained: readonly JellyCoverageEvidence[]
    readonly issues: readonly CoverageIssue[]
  })[]
}

const sourceIdentities = new WeakMap<ts.SourceFile, { file: string; sha256: string }>()

/** Babel places export wrappers outside the function node. Match the callable itself. */
export function jellySourceSpan(node: ts.Node): JellySourceSpan {
  const source = node.getSourceFile()
  let identity = sourceIdentities.get(source)
  if (!identity) {
    identity = {
      file: realpathSync(source.fileName),
      sha256: createHash('sha256').update(source.text).digest('hex'),
    }
    sourceIdentities.set(source, identity)
  }
  const first =
    ts.isFunctionDeclaration(node) &&
    (ts.getModifiers(node)?.find(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword) ||
      node.getChildren(source).find(({ kind }) => kind === ts.SyntaxKind.FunctionKeyword))
  return {
    ...identity,
    start: first ? first.getStart(source) : node.getStart(source),
    end: node.end,
  }
}

function hasSourceIdentity({ start, end, sha256 }: JellySourceSpan): boolean {
  return (
    Number.isSafeInteger(start) &&
    Number.isSafeInteger(end) &&
    start >= 0 &&
    end > start &&
    /^[0-9a-f]{64}$/.test(sha256 ?? '')
  )
}

export function jellySpanKey(span: JellySourceSpan): string {
  return JSON.stringify([span.file, span.start, span.end, span.sha256])
}

export function jellySlotKey({ site, callers, relation }: JellyCoverageSlot): string {
  return JSON.stringify([jellySpanKey(site), callers.map(jellySpanKey), relation])
}

function group(facts: readonly JellyCoverageDemand[]) {
  const slots = new Map<
    string,
    { slot: JellyCoverageSlot; facts: Map<string, JellyCoverageEvidence> }
  >()
  for (const { site, callers, relation, evidence } of facts) {
    const key = jellySlotKey({ site, callers, relation })
    let row = slots.get(key)
    if (!row) {
      row = { slot: { site, callers, relation }, facts: new Map() }
      slots.set(key, row)
    }
    const identity =
      evidence.kind === 'known'
        ? JSON.stringify([
            jellySpanKey(evidence.target),
            evidence.lease && jellySpanKey(evidence.lease),
            evidence.member,
            evidence.timer && [evidence.timer.kind, evidence.timer.ref],
            evidence.middleware && [
              evidence.middleware.orderKey,
              evidence.middleware.priority,
              evidence.middleware.explicitInput,
            ],
          ])
        : 'open'
    row.facts.set(identity, evidence)
  }
  return slots
}

export function multicastPublisherPath(flow: JellyMulticastFlow): readonly JellySourceSpan[] {
  if ('publisher' in flow) {
    const { root, scopes, context, use, projection, port } = flow.publisher
    return [
      flow.site,
      flow.service,
      flow.definition ?? flow.service,
      root.component,
      root.activation,
      root.site,
      root.entry,
      root.use,
      root.service,
      root.definition ?? root.service,
      ...scopes.flatMap(({ site, entry }) => [site, entry]),
      context,
      use,
      projection,
      ...(port ? [port.call, port.helper, port.methodCall] : []),
    ]
  }
  const { component, activation, startup, startupEntry, provision, implementation, entry } =
    flow.provider
  return [
    flow.site,
    flow.self,
    flow.service,
    flow.definition ?? flow.service,
    component,
    activation,
    startup,
    startupEntry,
    provision,
    implementation,
    entry,
  ]
}

export function multicastCallerPath(
  flow: JellyMulticastFlow,
  registration: JellyMulticastRegistration,
): readonly JellySourceSpan[] {
  const { component, activation, site, entry, use, projection } = registration
  return [
    ...multicastPublisherPath(flow),
    site,
    component,
    activation,
    use,
    entry,
    ...(projection ? [projection] : []),
  ]
}

/** Lift context-insensitive evidence into each independently demanded source context. */
export function projectJellyCoverage(
  demands: readonly JellyCoverageDemand[],
  engine: JellyEngineResult,
): readonly JellyCoverageDemand[] {
  const locations = new Map(engine.augmented.map((entry) => [jellySpanKey(entry.site), entry]))
  const unresolvedSites = new Map(
    engine.unresolved?.map(({ site, reason }) => [jellySpanKey(site), reason]),
  )
  const result: JellyCoverageDemand[] = []
  for (const { slot, facts } of group(demands).values()) {
    const open = facts.get('open')
    if (open) result.push({ ...slot, evidence: open })
    if (slot.relation === 'private-release') {
      const [acquire] = slot.callers
      if (slot.callers.length !== 1 || !acquire) continue
      for (const transfer of engine.resourceTransfers ?? []) {
        if (
          jellySpanKey(transfer.site) !== jellySpanKey(slot.site) ||
          jellySpanKey(transfer.acquire) !== jellySpanKey(acquire)
        )
          continue
        const lease = transfer.lease
        const boundValues =
          transfer.values.length > 0 &&
          transfer.values.every(
            (value) =>
              hasSourceIdentity(value) && (!lease || jellySpanKey(value) === jellySpanKey(lease)),
          )
        if (transfer.status === 'fulfilled-candidate' && boundValues) {
          result.push({
            ...slot,
            evidence: { kind: 'known', target: transfer.release, ...(lease && { lease }) },
          })
        } else if (transfer.status !== 'no-fulfillment') {
          result.push({
            ...slot,
            evidence: {
              kind: 'open',
              reason: transfer.reason ?? 'Private fulfillment for this driver remains unresolved.',
            },
          })
        }
      }
      continue
    }
    const site = jellySpanKey(slot.site)
    const context = jellySlotKey(slot)
    const same = (candidate: JellySourceSpan, callers: readonly JellySourceSpan[]) =>
      jellySpanKey(candidate) === site && jellySlotKey({ ...slot, callers }) === context
    const typedCall = (
      kind: JellyEngineResult['modeledCalls'][number]['kind'],
      target: JellySourceSpan,
    ) => {
      const location = locations.get(site)
      const targetKey = jellySpanKey(target)
      return (
        location?.status === 'mapped' &&
        location.targets.some((span) => jellySpanKey(span) === targetKey) &&
        engine.modeledCalls.some(
          ({ kind: relation, site: source, entry }) =>
            relation === kind && jellySpanKey(source) === site && jellySpanKey(entry) === targetKey,
        )
      )
    }
    if (slot.relation === 'multicast-registration' || slot.relation === 'multicast-dispatch') {
      const dispatch = slot.relation === 'multicast-dispatch'
      for (const delivery of engine.multicastDeliveries ?? []) {
        for (const registration of delivery.registrations) {
          if (
            !same(
              dispatch ? delivery.site : registration.site,
              multicastCallerPath(delivery, registration),
            )
          )
            continue
          const covered =
            registration.status === 'flowed' &&
            (!dispatch ||
              (delivery.status === 'flowed' &&
                registration.deliveryStatus === 'flowed' &&
                typedCall('multicast-dispatch', registration.entry)))
          result.push({
            ...slot,
            evidence: covered
              ? { kind: 'known', target: registration.entry, member: delivery.member }
              : {
                  kind: 'open',
                  reason: delivery.reason ?? 'The exact multicast operand or delivery is open.',
                },
          })
        }
      }
      continue
    }
    if (
      slot.relation === 'middleware-registration' ||
      slot.relation === 'middleware-dispatch' ||
      slot.relation === 'middleware-next'
    ) {
      for (const delivery of engine.middlewareDeliveries ?? []) {
        const { registrations, member } = delivery
        const retain = (
          { entry, orderKey, priority }: (typeof registrations)[number],
          covered: boolean,
          reason: string,
          explicitInput?: boolean,
        ) => {
          result.push({
            ...slot,
            evidence: covered
              ? {
                  kind: 'known',
                  target: entry,
                  member,
                  middleware: {
                    orderKey,
                    priority,
                    ...(explicitInput !== undefined && { explicitInput }),
                  },
                }
              : { kind: 'open', reason },
          })
        }
        if (slot.relation === 'middleware-dispatch') {
          const { scopeSite, scopeEntry, use, service, projection, selector } = delivery
          if (!same(delivery.site, [scopeSite, scopeEntry, use, service, projection, selector]))
            continue
          const first = registrations[0]
          if (first)
            retain(
              first,
              delivery.status === 'flowed' && typedCall('middleware-dispatch', first.entry),
              delivery.reason ?? 'The exact first middleware delivery is open.',
            )
          continue
        }
        for (const [index, registration] of registrations.entries()) {
          if (slot.relation === 'middleware-registration') {
            const { site, component, activation, use, projection, selector, order } = registration
            if (same(site, [component, activation, use, projection, selector, order])) {
              retain(
                registration,
                registration.status === 'flowed',
                registration.reason ?? 'The ordered callback operand is open.',
              )
            }
          } else {
            const successor = registrations[index + 1]
            const from = registration.next
            if (
              !from ||
              !successor ||
              !same(from.site, [delivery.site, registration.site, registration.entry, successor.site])
            )
              continue
            retain(
              successor,
              delivery.status === 'flowed' &&
                registration.nextStatus === 'flowed' &&
                typedCall('middleware-next', successor.entry),
              delivery.reason ?? 'The exact middleware continuation is open.',
              from.explicitInput,
            )
          }
        }
      }
      continue
    }
    if (slot.relation === 'timer-task' || slot.relation === 'timer-operation') {
      for (const delivery of engine.timerDeliveries ?? []) {
        const { component, activation, delay, options, kind, ref, entry } = delivery
        if (slot.relation === 'timer-task') {
          if (!same(delivery.site, [component, activation, delay, ...(options ? [options] : [])]))
            continue
          if (delivery.status === 'flowed' && typedCall('timer-task', entry))
            result.push({ ...slot, evidence: { kind: 'known', target: entry, timer: { kind, ref } } })
          else if (delivery.reason)
            result.push({ ...slot, evidence: { kind: 'open', reason: delivery.reason } })
        } else {
          for (const operation of delivery.operations) {
            if (
              !same(operation.site, [
                delivery.site,
                entry,
                operation.use,
                operation.service,
                operation.provision,
              ])
            )
              continue
            if (
              delivery.status === 'flowed' &&
              operation.status === 'flowed' &&
              typedCall('timer-operation', operation.entry)
            ) {
              result.push({
                ...slot,
                evidence: { kind: 'known', target: operation.entry, member: operation.member },
              })
            } else {
              const reason = operation.reason ?? delivery.reason
              if (reason) result.push({ ...slot, evidence: { kind: 'open', reason } })
            }
          }
        }
      }
      continue
    }
    if (slot.relation.startsWith('startup-')) {
      for (const delivery of engine.startupDeliveries ?? []) {
        if (delivery.status !== 'flowed') continue
        const scope = [delivery.site, delivery.entry]
        if (
          slot.relation === 'startup-task' &&
          same(delivery.site, [delivery.component, delivery.activation]) &&
          typedCall('startup-task', delivery.entry)
        ) {
          result.push({ ...slot, evidence: { kind: 'known', target: delivery.entry } })
        }
        for (const driver of delivery.drivers) {
          if (
            slot.relation === 'startup-acquire' &&
            driver.acquireStatus === 'flowed' &&
            same(driver.site, scope) &&
            typedCall('startup-acquire', driver.acquire)
          ) {
            result.push({ ...slot, evidence: { kind: 'known', target: driver.acquire } })
          }
          if (
            slot.relation === 'startup-release' &&
            driver.releaseStatus === 'flowed' &&
            same(driver.site, [...scope, driver.acquire]) &&
            driver.values.length &&
            driver.values.every(
              (span) => hasSourceIdentity(span) && jellySpanKey(span) === jellySpanKey(driver.lease),
            )
          ) {
            result.push({
              ...slot,
              evidence: { kind: 'known', target: driver.release, lease: driver.lease },
            })
          }
        }
        for (const provision of delivery.provisions) {
          if (
            slot.relation === 'startup-provision' &&
            provision.status === 'flowed' &&
            same(provision.site, scope)
          ) {
            result.push({ ...slot, evidence: { kind: 'known', target: provision.service } })
          }
        }
      }
      continue
    }
    const role =
      slot.relation === 'reaction-owner'
        ? 'owner'
        : slot.relation === 'reaction-subject'
          ? 'subject'
          : slot.relation === 'reaction-activation'
            ? 'activation'
            : undefined
    if (role) {
      for (const delivery of engine.reactionDeliveries ?? []) {
        if (!same(delivery.site, reactionCallerPath(delivery, role))) continue
        const target = role === 'activation' ? delivery.entry : delivery[role].component
        const targetKey = jellySpanKey(target)
        const retained =
          role === 'activation'
            ? typedCall('reaction-activation', target)
            : (role === 'owner' ? delivery.ownerCandidates : delivery.subjectCandidates)?.some(
                (span) => jellySpanKey(span) === targetKey,
              )
        if (delivery.status[role] === 'flowed' && retained) {
          result.push({ ...slot, evidence: { kind: 'known', target } })
        } else if (delivery.reason) {
          result.push({ ...slot, evidence: { kind: 'open', reason: delivery.reason } })
        }
      }
      continue
    }
    const publication =
      slot.relation === 'publication-scope' ||
      slot.relation === 'publication-operation' ||
      slot.relation === 'derivation-build'
    if (publication) {
      const reason = unresolvedSites.get(site)
      if (reason !== undefined) result.push({ ...slot, evidence: { kind: 'open', reason } })
    }
    const location = locations.get(site)
    if (!location || location.status !== 'mapped') continue
    if (slot.relation === 'publication-operation') {
      const [lease, producer] = slot.callers
      if (slot.callers.length !== 2 || !lease || !producer) continue
      for (const call of engine.modeledCalls) {
        if (
          call.kind === 'publication-operation' &&
          jellySpanKey(call.site) === site &&
          call.publicationSite &&
          jellySpanKey(call.publicationSite) === jellySpanKey(lease) &&
          call.producerSite &&
          jellySpanKey(call.producerSite) === jellySpanKey(producer) &&
          call.operationRecord &&
          call.member &&
          location.targets.some((target) => jellySpanKey(target) === jellySpanKey(call.entry))
        ) {
          result.push({
            ...slot,
            evidence: {
              kind: 'known',
              target: call.entry,
              lease: call.operationRecord,
              member: call.member,
            },
          })
        }
      }
      continue
    }
    const targets =
      slot.relation === 'javascript'
        ? location.targets
        : engine.modeledCalls.flatMap((candidate) =>
            candidate.kind === slot.relation &&
            jellySpanKey(candidate.site) === site &&
            location.targets.some((target) => jellySpanKey(target) === jellySpanKey(candidate.entry))
              ? [candidate.entry]
              : [],
          )
    for (const target of targets) result.push({ ...slot, evidence: { kind: 'known', target } })
  }
  return result
}

/** Audit the finite ground rules and require independent evidence for every retained target. */
export function auditJellyCoverageFacts(
  demands: readonly JellyCoverageDemand[],
  proposed: readonly JellyCoverageDemand[],
  engineIncomplete = false,
): JellyCoverageAudit {
  const observations = group(proposed)
  const slots: JellyCoverageAudit['slots'][number][] = []
  for (const [key, { slot, facts }] of group(demands)) {
    const retained = observations.get(key)?.facts
    const issues: CoverageIssue[] = []
    if (![slot.site, ...slot.callers].every(hasSourceIdentity)) issues.push({ kind: 'unbound-source' })
    for (const [id, evidence] of facts) {
      if (
        evidence.kind === 'known' &&
        (!hasSourceIdentity(evidence.target) || (evidence.lease && !hasSourceIdentity(evidence.lease)))
      ) {
        issues.push({ kind: 'unbound-source', evidence })
      }
      if (!retained?.has(id)) {
        issues.push({ kind: evidence.kind === 'open' ? 'missing-open' : 'missing-target', evidence })
      }
      if (evidence.kind === 'open') issues.push({ kind: 'open-source', evidence })
    }
    for (const [id, evidence] of retained ?? []) {
      if (evidence.kind === 'known' && !facts.has(id))
        issues.push({ kind: 'unexpected-target', evidence })
      if (evidence.kind === 'open' && !facts.has(id)) issues.push({ kind: 'open-source', evidence })
    }
    if (!retained || [...retained.values()].every(({ kind }) => kind === 'open')) {
      issues.push({ kind: 'no-target' })
    }
    slots.push({
      ...slot,
      status: issues.length || engineIncomplete ? 'unknown' : 'covered',
      required: [...facts.values()],
      retained: [...(retained?.values() ?? [])],
      issues,
    })
  }
  return {
    status: slots.length && slots.every(({ status }) => status === 'covered') ? 'covered' : 'unknown',
    engineIncomplete,
    slots,
  }
}

/** Coverage is bounded by the supplied source demands, including their Open entries. */
export function auditJellyCoverage(
  demands: readonly JellyCoverageDemand[],
  engine: JellyEngineResult,
): JellyCoverageAudit {
  return auditJellyCoverageFacts(
    demands,
    projectJellyCoverage(demands, engine),
    engine.diagnostics.incomplete,
  )
}
