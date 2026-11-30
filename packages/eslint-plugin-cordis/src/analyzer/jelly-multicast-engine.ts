import type { EngineNativeCall, EngineNode, EngineToken, JellySourceSpan } from './jelly-engine.js'
import {
  bindOwnedEntry,
  plainArguments,
  type JellyBoundCall,
  type OwnedEntryCandidate,
  type OwnedEntryEngine,
  type OwnedEntrySource,
} from './jelly-owned-entry.js'

export interface JellyMulticastRegistration extends OwnedEntrySource {
  readonly use: JellySourceSpan
}

export interface JellyMulticastProvider {
  readonly component: JellySourceSpan
  readonly activation: JellySourceSpan
  readonly startup: JellySourceSpan
  readonly startupEntry: JellySourceSpan
  readonly provision: JellySourceSpan
  readonly implementation: JellySourceSpan
  readonly entry: JellySourceSpan
  readonly member: string
}

export interface JellyMulticastFlow {
  readonly site: JellySourceSpan
  readonly self: JellySourceSpan
  readonly service: JellySourceSpan
  readonly definition?: JellySourceSpan
  readonly member: string
  readonly provider: JellyMulticastProvider
  readonly registrations: readonly JellyMulticastRegistration[]
}

type Status = 'flowed' | 'open'
export interface JellyMulticastDelivery extends JellyMulticastFlow {
  readonly status: Status
  readonly reason?: string
  readonly registrations: readonly (JellyMulticastRegistration & {
    readonly status: Status
    readonly deliveryStatus: Status
  })[]
}

interface MulticastEngine extends OwnedEntryEngine {
  readonly span: (node: EngineNode) => JellySourceSpan | undefined
  readonly native: (name: string, invoke?: (call: EngineNativeCall) => void) => EngineToken
  readonly scope: (name: string) => EngineToken
  readonly fields: (node: EngineNode | undefined) => Map<string, EngineNode> | undefined
  readonly modeled: (kind: 'multicast-dispatch', site: JellySourceSpan, entry: JellySourceSpan) => void
}

function method(call: JellyBoundCall | undefined | null, name: string): EngineNode | undefined {
  const callee = call?.path.node.callee
  if (callee?.type === 'MemberExpression' && !callee.computed && callee.property?.name === name)
    return callee.object
}

function dataField(fields: Map<string, EngineNode> | undefined, name: string) {
  const field = fields?.get(name)
  if (field?.type === 'ObjectProperty') return field.value as EngineNode
}

/**
 * Create candidates for a supplied source route. Source hashes establish coordinate identity.
 * The project inspector establishes API provenance independently before it supplies these routes.
 */
export function prepareJellyMulticast(bridge: MulticastEngine, flows: readonly JellyMulticastFlow[]) {
  const { solver, key, span, native, scope, functions, paths, fields, callable, escapeMarker } = bridge
  const global = solver.globalState
  const variables = solver.varProducer
  const pending: (() => JellyMulticastDelivery)[] = []
  const sites = new Set<string>()
  const at = (site: JellySourceSpan) => paths.get(key(site))
  const same = (node: EngineNode | undefined, site: JellySourceSpan) => {
    const actual = node && span(node)
    return actual !== undefined && key(actual) === key(site)
  }
  const inside = (call: JellyBoundCall, entry: EngineNode) =>
    global.getEnclosingFunctionOrModule(call.path) === global.functionInfos.get(entry)

  function observe(
    call: JellyBoundCall,
    node: EngineNode,
    token: EngineToken,
    listener: number,
    matched: () => void,
    other?: (token: EngineToken) => void,
  ) {
    const operand = call.operation.expVar(node, call.path)
    solver.addForAllTokensConstraint(operand, listener, { n: call.path.node, t: token }, (value) => {
      if (value === token) matched()
      else if (!escapeMarker(value)) other?.(value)
    })
  }

  for (const flow of flows) {
    const stamp = key(flow.site)
    const source = flow.provider
    const producer = at(flow.service)
    const definition = at(flow.definition ?? flow.service)
    const wrappedDefinition =
      flow.definition && key(flow.definition) !== key(flow.service) ? flow.definition : undefined
    const factory = plainArguments(definition)
    const produced = producer && producer.operation.expVar(producer.path.node, producer.path)
    const descriptor = dataField(fields(factory?.[1]), flow.member)
    const producerArgs = plainArguments(producer)
    const provision = at(source.provision)
    const implementation = at(source.implementation)
    const provisionArgs = plainArguments(provision)
    const implementArgs = plainArguments(implementation)
    const startup = functions.get(key(source.startupEntry))
    const provider = functions.get(key(source.entry))
    const providerParameter = provider?.params?.[0]
    const startupParameter = startup?.params?.[0]
    const fromProvision = method(provision, 'provide')
    const fromImplementation = method(implementation, 'implement')
    const destination = at(flow.site)
    const self = at(flow.self)
    const selfArgs = plainArguments(self)
    if (
      sites.has(stamp) ||
      flow.registrations.length === 0 ||
      new Set(flow.registrations.map(({ site }) => key(site))).size !== flow.registrations.length ||
      !produced ||
      factory?.length !== 2 ||
      (wrappedDefinition &&
        (producerArgs?.length !== 2 || !same(producerArgs[1], wrappedDefinition))) ||
      descriptor?.type !== 'CallExpression' ||
      descriptor.arguments?.length !== 0 ||
      !startup ||
      startup.generator ||
      startup.params?.length !== 1 ||
      startupParameter?.type !== 'Identifier' ||
      !provider ||
      provider.generator ||
      providerParameter?.type !== 'Identifier' ||
      !provision ||
      !fromProvision ||
      !inside(provision, startup) ||
      provisionArgs?.length !== 2 ||
      !same(dataField(fields(provisionArgs[1]), source.member), source.implementation) ||
      !implementation ||
      !fromImplementation ||
      !inside(implementation, startup) ||
      implementArgs?.length !== 1 ||
      !same(implementArgs[0], source.entry) ||
      !self ||
      !inside(self, provider) ||
      !method(self, 'self') ||
      selfArgs?.length !== 1 ||
      !destination ||
      !inside(destination, provider) ||
      !same(method(destination, flow.member), flow.self) ||
      plainArguments(destination)?.length !== 1
    ) {
      pending.push(() => ({
        ...flow,
        status: 'open',
        reason: 'Could not bind the exact multicast protocol, provider and dispatch.',
        registrations: flow.registrations.map((registration) => ({
          ...registration,
          status: 'open',
          deliveryStatus: 'open',
        })),
      }))
      continue
    }
    sites.add(stamp)
    const service = native('cordis:multicast-service:' + stamp)
    const startupScope = native('cordis:multicast-startup:' + stamp)
    const providerScope = scope('multicast-provider:' + stamp)
    solver.addTokenConstraint(service, produced)

    let startupBound = false
    let provisionScopeBound = false
    let implementationScopeBound = false
    let provisionBound = false
    let implementationBound = false
    let providerBound = false
    let providerOpen = false
    const activateProvider = () => {
      if (
        !startupBound ||
        !provisionScopeBound ||
        !implementationScopeBound ||
        !provisionBound ||
        !implementationBound ||
        providerBound ||
        providerOpen
      )
        return
      providerBound = true
      // The authored provider admission is a premise. Seed its scope formal without creating
      // a call edge at startup.implement, which constructs the operation instead of invoking it.
      solver.addTokenConstraint(providerScope, variables.nodeVar(providerParameter))
    }
    const task = bindOwnedEntry(
      bridge,
      {
        component: source.component,
        activation: source.activation,
        site: source.startup,
        entry: source.startupEntry,
      },
      undefined,
      [65503, 65502],
      (registration, args, entry) =>
        method(registration, 'start') && args.length === 1 && same(args[0], source.startupEntry)
          ? entry
          : undefined,
      () => {
        startupBound = true
        solver.addTokenConstraint(startupScope, variables.nodeVar(startupParameter))
        activateProvider()
      },
    )
    observe(provision, fromProvision, startupScope, 65501, () => {
      provisionScopeBound = true
      activateProvider()
    })
    observe(implementation, fromImplementation, startupScope, 65500, () => {
      implementationScopeBound = true
      activateProvider()
    })
    observe(provision, provisionArgs[0], service, 65499, () => {
      provisionBound = true
      activateProvider()
    })
    observe(
      implementation,
      implementArgs[0],
      callable(provider),
      65498,
      () => {
        implementationBound = true
        activateProvider()
      },
      () => {
        providerOpen = true
      },
    )

    type Slot = {
      readonly registration: JellyMulticastRegistration
      readonly candidate: OwnedEntryCandidate
      readonly bound: () => boolean
      delivered: boolean
    }
    const slots: Slot[] = []
    const available = (slot: Slot) => slot.candidate.entered && !slot.candidate.reason && slot.bound()
    let dispatch: EngineNativeCall | undefined
    function deliver(): void {
      if (!dispatch || task.reason || providerOpen) return
      const { op, path, callArgs } = dispatch
      for (const slot of slots) {
        if (slot.delivered || !available(slot)) continue
        const { entry, site } = slot.registration
        const handler = functions.get(key(entry))
        if (!handler) continue
        slot.delivered = true
        op.callFunctionTokenBound(
          callable(handler),
          undefined,
          global.getEnclosingFunctionOrModule(path),
          [op.expVar(callArgs[0], path), scope('multicast-listener:' + stamp + ':' + key(site))],
          undefined,
          false,
          path,
          { native: true },
        )
        bridge.modeled('multicast-dispatch', flow.site, entry)
      }
    }
    for (const registration of flow.registrations) {
      const lookup = at(registration.use)
      const receiver = method(lookup, 'use')
      const args = plainArguments(lookup)
      const activation = functions.get(key(registration.activation))
      const parameter = activation?.params?.[0]
      const scopeToken = native('cordis:multicast-activation:' + stamp + ':' + key(registration.site))
      let authority = false
      let protocol = false
      if (lookup && receiver && args?.length === 1 && activation && inside(lookup, activation)) {
        observe(lookup, receiver, scopeToken, 65497, () => {
          authority = true
          deliver()
        })
        observe(lookup, args[0], service, 65496, () => {
          protocol = true
          deliver()
        })
      }
      const candidate = bindOwnedEntry(
        bridge,
        registration,
        undefined,
        [65495, 65494],
        (call, args, entry) => {
          if (
            !same(method(call, flow.member), registration.use) ||
            args.length !== 1 ||
            !same(args[0], registration.entry) ||
            !entry.params ||
            entry.params.length > 2 ||
            parameter?.type !== 'Identifier'
          )
            return
          return args[0]
        },
        () => {
          if (parameter) solver.addTokenConstraint(scopeToken, variables.nodeVar(parameter))
          deliver()
        },
      )
      slots.push({ registration, candidate, bound: () => authority && protocol, delivered: false })
    }

    const facade = native('cordis:multicast-facade:' + stamp)
    const broadcast = native('cordis:multicast-dispatch:' + stamp, (call) => {
      if (!same(call.path.node, flow.site) || call.callArgs.length !== 1) return
      dispatch = call
      deliver()
    })
    solver.addTokenConstraint(broadcast, variables.objPropVar(facade, flow.member))
    const selfMethod = native('cordis:multicast-self:' + stamp, ({ path, op, callArgs }) => {
      if (!same(path.node, flow.self) || callArgs.length !== 1) return
      const result = op.expVar(path.node, path)
      if (!result) return
      observe({ path, operation: op }, callArgs[0], service, 65493, () => {
        solver.addTokenConstraint(facade, result)
      })
    })
    solver.addTokenConstraint(selfMethod, variables.objPropVar(providerScope, 'self'))
    pending.push(() => {
      const bound = providerBound && !task.reason && !providerOpen && dispatch !== undefined
      const closed = bound && slots.every((slot) => available(slot) && slot.delivered)
      return {
        ...flow,
        status: closed ? 'flowed' : 'open',
        ...(!closed && { reason: 'Jelly left a multicast provider or registration route unresolved.' }),
        registrations: slots.map((slot) => ({
          ...slot.registration,
          status: available(slot) ? 'flowed' : 'open',
          deliveryStatus: bound && available(slot) && slot.delivered ? 'flowed' : 'open',
        })),
      }
    })
  }
  return { hasConstraints: sites.size > 0, deliveries: () => pending.map((result) => result()) }
}
