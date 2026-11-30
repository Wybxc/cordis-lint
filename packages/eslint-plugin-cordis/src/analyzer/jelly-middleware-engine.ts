import type {
  EngineNativeCall,
  EngineNode,
  EngineToken,
  EngineVariable,
  JellySourceSpan,
} from './jelly-engine.js'
import {
  bindOwnedEntry,
  plainArguments,
  type JellyBoundCall,
  type OwnedEntryCandidate,
  type OwnedEntryEngine,
  type OwnedEntrySource,
} from './jelly-owned-entry.js'

export interface JellyMiddlewareRegistration extends OwnedEntrySource {
  readonly use: JellySourceSpan
  readonly projection: JellySourceSpan
  readonly selector: JellySourceSpan
  readonly order: JellySourceSpan
  readonly orderKey: string
  readonly priority: number
  readonly next?: { readonly site: JellySourceSpan; readonly explicitInput: boolean }
}

export interface JellyMiddlewareFlow {
  readonly site: JellySourceSpan
  readonly use: JellySourceSpan
  readonly scopeSite: JellySourceSpan
  readonly scopeEntry: JellySourceSpan
  readonly service: JellySourceSpan
  readonly projection: JellySourceSpan
  readonly member: string
  readonly selector: JellySourceSpan
  readonly key: string
  readonly registrations: readonly JellyMiddlewareRegistration[]
}

type Status = 'flowed' | 'open'
export interface JellyMiddlewareDelivery extends JellyMiddlewareFlow {
  readonly status: Status
  readonly reason?: string
  readonly registrations: readonly (JellyMiddlewareRegistration & {
    readonly status: Status
    readonly nextStatus?: Status
    readonly reason?: string
  })[]
}

interface MiddlewareEngine extends OwnedEntryEngine {
  readonly span: (node: EngineNode) => JellySourceSpan | undefined
  readonly native: (name: string, invoke?: (call: EngineNativeCall) => void) => EngineToken
  readonly scope: (name: string) => EngineToken
  readonly fields: (node: EngineNode | undefined) => Map<string, EngineNode> | undefined
  readonly modeled: (
    kind: 'middleware-dispatch' | 'middleware-next',
    site: JellySourceSpan,
    entry: JellySourceSpan,
  ) => void
}

interface BoundRegistration {
  readonly source: JellyMiddlewareRegistration
  readonly candidate: OwnedEntryCandidate
  readonly projected: () => boolean
  nextEntered: boolean
}

function member(node: EngineNode | undefined): unknown {
  if (node?.type !== 'MemberExpression') return
  return node.computed ? node.property?.value : node.property?.name
}

function ownField(node: EngineNode | undefined): EngineNode | undefined {
  if (node?.type === 'ObjectProperty') return node.value as EngineNode
}

function ordered(registrations: readonly JellyMiddlewareRegistration[]): boolean {
  return (
    registrations.length > 0 &&
    registrations.every(({ orderKey, priority }, index) => {
      const previous = registrations[index - 1]
      return (
        orderKey.length > 0 &&
        Number.isSafeInteger(priority) &&
        priority >= 0 &&
        (!previous ||
          previous.priority > priority ||
          (previous.priority === priority && previous.orderKey < orderKey))
      )
    })
  )
}

/** Add candidate transitions for one independently established, conditional ordered plan. */
export function prepareJellyMiddleware(
  bridge: MiddlewareEngine,
  flows: readonly JellyMiddlewareFlow[],
) {
  const { solver, paths, functions, key, span, native, scope, fields, callable, escapeMarker } = bridge
  const global = solver.globalState
  const variables = solver.varProducer
  const pending: (() => JellyMiddlewareDelivery)[] = []
  const sites = new Set<string>()
  const path = (source: JellySourceSpan) => paths.get(key(source))
  const same = (node: EngineNode | undefined, source: JellySourceSpan) => {
    const observed = node && span(node)
    return observed !== undefined && key(observed) === key(source)
  }
  const string = (node: EngineNode | null | undefined, value: string) =>
    node?.type === 'StringLiteral' && node.value === value
  const atMember = (call: JellyBoundCall, name: string, use: JellySourceSpan) =>
    member(call.path.node.callee) === name && same(call.path.node.callee?.object, use)

  for (const flow of flows) {
    const stamp = key(flow.site)
    const destination = path(flow.site)
    const service = path(flow.service)
    const factory = service && service.operation.expVar(service.path.node, service.path)
    const scopeCall = path(flow.scopeSite)
    const scopeBody = plainArguments(scopeCall)
    const scopeEntry = functions.get(key(flow.scopeEntry))
    const scopeOperand =
      scopeCall && scopeBody?.length === 1 && scopeCall.operation.expVar(scopeBody[0], scopeCall.path)
    const dispatch = plainArguments(destination)
    if (
      sites.has(stamp) ||
      !ordered(flow.registrations) ||
      flow.registrations.at(-1)?.next ||
      !destination ||
      !atMember(destination, flow.member, flow.use) ||
      dispatch?.length !== 2 ||
      !string(dispatch[0], flow.key) ||
      !same(dispatch[0], flow.selector) ||
      !scopeCall ||
      member(scopeCall.path.node.callee) !== 'withScope' ||
      !scopeEntry ||
      scopeEntry.generator ||
      scopeEntry.params?.length !== 1 ||
      scopeEntry.params[0].type !== 'Identifier' ||
      !scopeOperand ||
      !scopeBody ||
      !same(scopeBody[0], flow.scopeEntry) ||
      !factory ||
      plainArguments(service)?.length !== 2
    ) {
      pending.push(() => ({
        ...flow,
        status: 'open',
        reason: 'Could not bind an exact dispatch and an ordered registration vector.',
        registrations: flow.registrations.map((registration) => ({ ...registration, status: 'open' })),
      }))
      continue
    }
    sites.add(stamp)
    const serviceToken = native('cordis:middleware-service:' + stamp)
    solver.addTokenConstraint(serviceToken, factory)
    const projections = new Map<string, EngineToken>()
    const projection = (
      site: JellySourceSpan,
      phase: 'activate' | 'invoke',
    ): EngineToken | undefined => {
      const id = JSON.stringify([phase, key(site)])
      const known = projections.get(id)
      if (known) return known
      const selected = path(site)
      const inputs = plainArguments(selected)
      if (!selected || inputs?.length !== 2) return
      const policy = fields(inputs[1])
      const names = policy?.size === 1 && ownField(policy.get(phase))
      if (
        !names ||
        names.type !== 'ArrayExpression' ||
        names.elements?.length !== 1 ||
        !string(names.elements[0], flow.member)
      )
        return
      const base = selected.operation.expVar(inputs[0], selected.path)
      const result = selected.operation.expVar(selected.path.node, selected.path)
      if (!base || !result) return
      const token = native('cordis:middleware-projection:' + stamp + ':' + id)
      projections.set(id, token)
      solver.addForAllTokensConstraint(base, 65509, { n: selected.path.node, t: token }, (value) => {
        if (value === serviceToken) solver.addTokenConstraint(token, result)
      })
      return token
    }

    let dispatchCall: EngineNativeCall | undefined
    let started = false
    let ready = false
    let scopeOpen = false
    const registrations: BoundRegistration[] = []
    const available = ({ candidate, projected }: BoundRegistration) =>
      candidate.entered && !candidate.reason && projected()
    function start(): void {
      if (!ready || started || scopeOpen || !dispatchCall || !registrations.every(available)) return
      started = true
      const { op, path, callArgs } = dispatchCall
      move(0, dispatchCall, op.expVar(callArgs[1], path))
    }
    function move(index: number, call: EngineNativeCall, incoming: EngineVariable | undefined): void {
      const { op, path } = call
      const slot = registrations[index]
      const entry = slot && functions.get(key(slot.source.entry))
      if (!entry || !available(slot)) return
      const input = variables.intermediateVar(path.node, 'Cordis ordered request')
      solver.addSubsetConstraint(incoming, input)
      const continuation = native(
        'cordis:middleware-next:' + stamp + ':' + key(slot.source.site),
        (resume) => {
          const route = slot.source.next
          if (
            !route ||
            slot.nextEntered ||
            !same(resume.path.node, route.site) ||
            resume.callArgs.length !== (route.explicitInput ? 1 : 0) ||
            resume.callArgs.some(({ type }) => type === 'SpreadElement') ||
            global.getEnclosingFunctionOrModule(resume.path) !== global.functionInfos.get(entry) ||
            !registrations[index + 1] ||
            !available(registrations[index + 1])
          )
            return
          slot.nextEntered = true
          move(
            index + 1,
            resume,
            route.explicitInput ? resume.op.expVar(resume.callArgs[0], resume.path) : input,
          )
        },
      )
      op.callFunctionTokenBound(
        callable(entry),
        undefined,
        global.getEnclosingFunctionOrModule(path),
        [input, continuation, scope('middleware:' + stamp + ':' + key(slot.source.site))],
        // The returned Selection and completion of physical retirement remain opaque.
        undefined,
        false,
        path,
        { native: true },
      )
      const from = index === 0 ? flow.site : registrations[index - 1].source.next?.site
      if (from)
        bridge.modeled(index === 0 ? 'middleware-dispatch' : 'middleware-next', from, slot.source.entry)
    }

    for (const source of flow.registrations) {
      const expected = projection(source.projection, 'activate')
      const lookup = path(source.use)
      const lookupArgs = plainArguments(lookup)
      const access =
        lookup &&
        member(lookup.path.node.callee) === 'use' &&
        lookupArgs?.length === 1 &&
        lookup.operation.expVar(lookupArgs[0], lookup.path)
      let granted = false
      if (expected && access && lookup) {
        solver.addForAllTokensConstraint(
          access,
          65508,
          { n: lookup.path.node, t: expected },
          (value) => {
            if (value !== expected) return
            granted = true
            start()
          },
        )
      }
      const candidate = bindOwnedEntry(
        bridge,
        source,
        undefined,
        [65507, 65506],
        (registration, args, entry) => {
          if (
            !atMember(registration, flow.member, source.use) ||
            args.length !== 3 ||
            !string(args[0], flow.key) ||
            !same(args[0], source.selector) ||
            !same(args[1], source.order) ||
            !entry.params ||
            entry.params.length > 3 ||
            (source.next && entry.params[1]?.type !== 'Identifier')
          )
            return
          const order = fields(args[1])
          const priority = order && ownField(order.get('priority'))
          if (
            !order ||
            order.size !== (priority ? 2 : 1) ||
            !string(ownField(order.get('key')), source.orderKey) ||
            (priority
              ? priority.type !== 'NumericLiteral' || priority.value !== source.priority
              : source.priority !== 0)
          )
            return
          return args[2]
        },
        start,
      )
      registrations.push({ source, candidate, projected: () => granted, nextEntered: false })
    }

    const invoked = projection(flow.projection, 'invoke')
    if (invoked) {
      const facade = native('cordis:middleware-facade:' + stamp)
      const deliver = native('cordis:middleware-dispatch:' + stamp, (call) => {
        if (!same(call.path.node, flow.site) || call.callArgs.length !== 2) return
        dispatchCall = call
        start()
      })
      solver.addTokenConstraint(deliver, variables.objPropVar(facade, flow.member))
      const use = native('cordis:middleware-use:' + stamp, ({ path, op, callArgs }) => {
        if (!same(path.node, flow.use) || callArgs.length !== 1) return
        const argument = op.expVar(callArgs[0], path)
        const result = op.expVar(path.node, path)
        if (!argument || !result) return
        solver.addForAllTokensConstraint(argument, 65505, { n: path.node, t: use }, (value) => {
          if (value === invoked) solver.addTokenConstraint(facade, result)
        })
      })
      const child = scope('middleware-child:' + stamp)
      solver.addTokenConstraint(use, variables.objPropVar(child, 'use'))
      const target = callable(scopeEntry)
      let entered = false
      // Seed the exact authored child under the profile's admission premise.
      // Dispatch still requires the scope's actual use and the projection operand.
      solver.addForAllTokensConstraint(
        scopeOperand,
        65504,
        { n: scopeCall.path.node, t: target },
        (value) => {
          if (value !== target) {
            if (!escapeMarker(value)) scopeOpen = true
            return
          }
          if (entered || scopeOpen) return
          entered = true
          const { operation, path } = scopeCall
          operation.callFunctionTokenBound(
            target,
            undefined,
            global.getEnclosingFunctionOrModule(path),
            [child],
            undefined,
            false,
            path,
            { native: true },
          )
        },
      )
    }
    ready = true
    start()
    pending.push(() => {
      const closed = started && !scopeOpen && registrations.every(available)
      return {
        ...flow,
        status: closed ? 'flowed' : 'open',
        ...(!closed && {
          reason: 'Jelly did not connect the exact scope, projections and ordered callbacks.',
        }),
        registrations: registrations.map((slot) => {
          const { source, candidate, nextEntered } = slot
          return {
            ...source,
            status: available(slot) ? 'flowed' : 'open',
            ...(source.next && { nextStatus: closed && nextEntered ? 'flowed' : 'open' }),
            ...(candidate.reason && { reason: candidate.reason }),
          }
        }),
      }
    })
  }
  return { hasConstraints: sites.size > 0, deliveries: () => pending.map((result) => result()) }
}
