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
  readonly projection?: JellySourceSpan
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

interface ProtocolMember {
  readonly service: JellySourceSpan
  readonly definition?: JellySourceSpan
  readonly member: string
}

interface MulticastSource extends ProtocolMember {
  readonly site: JellySourceSpan
  readonly registrations: readonly JellyMulticastRegistration[]
}

export interface JellyProviderMulticastFlow extends MulticastSource {
  readonly self: JellySourceSpan
  readonly provider: JellyMulticastProvider
}

export interface JellyMulticastPublisher {
  readonly root: JellyMulticastRegistration & ProtocolMember
  readonly scopes: readonly { readonly site: JellySourceSpan; readonly entry: JellySourceSpan }[]
  readonly context: JellySourceSpan
  readonly port?: {
    readonly call: JellySourceSpan
    readonly helper: JellySourceSpan
    readonly methodCall: JellySourceSpan
  }
  readonly use: JellySourceSpan
  readonly projection: JellySourceSpan
}

export interface JellyProjectedMulticastFlow extends MulticastSource {
  readonly publisher: JellyMulticastPublisher
}

export type JellyMulticastFlow = JellyProviderMulticastFlow | JellyProjectedMulticastFlow

type Status = 'flowed' | 'open'
export type JellyMulticastDelivery = JellyMulticastFlow & {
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
  readonly childScope: (site: JellySourceSpan) => EngineToken
  readonly fields: (node: EngineNode | undefined) => Map<string, EngineNode> | undefined
  readonly modeled: (kind: 'multicast-dispatch', site: JellySourceSpan, entry: JellySourceSpan) => void
}

interface BoundRegistration {
  readonly registration: JellyMulticastRegistration
  readonly candidate: OwnedEntryCandidate
  readonly bound: () => boolean
}

interface PublisherRoute {
  readonly receiver: EngineToken
  readonly authority: EngineToken
  readonly ready: () => boolean
  readonly ordinaryPortEdges?: (() => boolean) | undefined
}

function method(call: JellyBoundCall | undefined | null, name: string): EngineNode | undefined {
  const callee = call?.path.node.callee
  if (
    callee?.type === 'MemberExpression' &&
    (callee.computed ? callee.property?.value === name : callee.property?.name === name)
  )
    return callee.object
}

function dataField(fields: Map<string, EngineNode> | undefined, name: string) {
  const field = fields?.get(name)
  if (field?.type === 'ObjectProperty') return field.value as EngineNode
}

function within(outer: JellySourceSpan, inner: JellySourceSpan): boolean {
  return (
    outer.file === inner.file &&
    outer.sha256 === inner.sha256 &&
    outer.start <= inner.start &&
    inner.end <= outer.end
  )
}

/**
 * Create candidates for a supplied source route. Source hashes establish coordinate identity.
 * The project inspector establishes API provenance independently before it supplies these routes.
 */
export function prepareJellyMulticast(bridge: MulticastEngine, flows: readonly JellyMulticastFlow[]) {
  const {
    solver,
    key,
    span,
    native,
    scope,
    childScope,
    functions,
    paths,
    fields,
    callable,
    escapeMarker,
  } = bridge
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
    if (operand) {
      solver.addForAllTokensConstraint(operand, listener, { n: call.path.node, t: token }, (value) => {
        if (value === token) matched()
        else if (!escapeMarker(value)) other?.(value)
      })
    }
  }

  for (const flow of flows) {
    const stamp = key(flow.site)
    const projected = 'publisher' in flow
    const use = projected ? flow.publisher.use : flow.self
    const lookup = at(use)
    const destination = at(flow.site)
    const candidates = new Map<string, EngineToken>()
    const projectionTokens = new Map<string, EngineToken>()
    let route: PublisherRoute | undefined
    let dispatch: EngineNativeCall | undefined
    const slots: (BoundRegistration & { delivered: boolean })[] = []
    const available = ({ candidate, bound }: BoundRegistration) =>
      candidate.entered && !candidate.reason && bound()

    function protocol(source: ProtocolMember): EngineToken | undefined {
      const producer = at(source.service)
      const definition = at(source.definition ?? source.service)
      const wrappedDefinition =
        source.definition && key(source.definition) !== key(source.service)
          ? source.definition
          : undefined
      const factory = plainArguments(definition)
      const produced = producer && producer.operation.expVar(producer.path.node, producer.path)
      const descriptor = dataField(fields(factory?.[1]), source.member)
      const producerArgs = plainArguments(producer)
      if (
        !produced ||
        factory?.length !== 2 ||
        (wrappedDefinition &&
          (producerArgs?.length !== 2 || !same(producerArgs[1], wrappedDefinition))) ||
        descriptor?.type !== 'CallExpression' ||
        descriptor.arguments?.length !== 0
      )
        return

      const identity = key(source.service)
      const known = candidates.get(identity)
      if (known) return known
      const token = native('cordis:multicast-service:' + stamp + ':' + identity)
      solver.addTokenConstraint(token, produced)
      candidates.set(identity, token)
      return token
    }

    function projection(
      site: JellySourceSpan | undefined,
      phase: 'activate' | 'invoke',
      member: string,
      service: EngineToken,
    ): EngineToken | undefined {
      if (!site) return service
      const selected = at(site)
      const args = plainArguments(selected)
      if (!selected || args?.length !== 2) return
      const policy = fields(args[1])
      const names = dataField(policy, phase)
      if (
        names?.type !== 'ArrayExpression' ||
        !names.elements?.every((node) => node?.type === 'StringLiteral') ||
        !names.elements.some((node) => node?.value === member)
      )
        return

      const identity = JSON.stringify([key(site), phase, member])
      const known = projectionTokens.get(identity)
      if (known) return known
      const result = selected.operation.expVar(selected.path.node, selected.path)
      if (!result) return
      const token = native('cordis:multicast-projection:' + stamp + ':' + identity)
      observe(selected, args[0], service, 65492, () => solver.addTokenConstraint(token, result))
      projectionTokens.set(identity, token)
      return token
    }

    function registration(
      registration: JellyMulticastRegistration,
      member: string,
      expected: EngineToken | undefined,
      role: 'publisher' | 'listener',
      onReady: (parameter?: EngineNode) => void,
    ): BoundRegistration {
      const lookup = at(registration.use)
      const receiver = method(lookup, 'use')
      const args = plainArguments(lookup)
      const activation = functions.get(key(registration.activation))
      const parameter = activation?.params?.[0]
      const scopeToken = native(
        'cordis:multicast-activation:' + stamp + ':' + role + ':' + key(registration.site),
      )
      let authority = false
      let protocol = false
      if (lookup && receiver && args?.length === 1 && activation && inside(lookup, activation)) {
        observe(lookup, receiver, scopeToken, 65497, () => {
          authority = true
          onReady()
        })
        if (expected) {
          observe(lookup, args[0], expected, 65496, () => {
            protocol = true
            onReady()
          })
        }
      }
      const candidate = bindOwnedEntry(
        bridge,
        registration,
        undefined,
        [65495, 65494],
        (call, args, entry) => {
          if (
            !same(method(call, member), registration.use) ||
            args.length !== 1 ||
            !same(args[0], registration.entry) ||
            !entry.params ||
            entry.params.length > 2 ||
            (role === 'publisher' && entry.params[1]?.type !== 'Identifier') ||
            parameter?.type !== 'Identifier'
          )
            return
          return args[0]
        },
        () => {
          if (parameter) solver.addTokenConstraint(scopeToken, variables.nodeVar(parameter))
          onReady()
        },
      )
      return { registration, candidate, bound: () => authority && protocol }
    }

    function deliver(): void {
      if (!dispatch || !route?.ready()) return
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

    function projectedRoute(
      source: JellyMulticastPublisher,
      invocation: JellyBoundCall,
      selection: JellyBoundCall,
      service: EngineToken,
    ): PublisherRoute | undefined {
      const authorization = projection(source.projection, 'invoke', flow.member, service)
      const rootService = protocol(source.root)
      const root = functions.get(key(source.root.entry))
      const parameter = root?.params?.[1]
      const context = functions.get(key(source.context))
      if (
        !authorization ||
        !rootService ||
        !root ||
        !parameter ||
        parameter.type !== 'Identifier' ||
        !context ||
        !inside(invocation, context) ||
        !inside(selection, context)
      )
        return

      const receiver = scope('multicast-publisher:' + stamp)
      let enclosing = root
      let enclosingSpan = source.root.entry
      let current = receiver
      const frames: { receiver: boolean; callback: boolean; ambiguous: boolean }[] = []
      for (const frame of source.scopes) {
        const call = at(frame.site)
        const body = functions.get(key(frame.entry))
        const args = plainArguments(call)
        const parent = method(call, 'withScope')
        if (
          !call ||
          !body ||
          !parent ||
          !inside(call, enclosing) ||
          args?.length !== 1 ||
          !same(args[0], frame.entry) ||
          body.generator ||
          body.params?.length !== 1 ||
          body.params[0].type !== 'Identifier'
        )
          return

        const binding = { receiver: false, callback: false, ambiguous: false }
        frames.push(binding)
        observe(call, parent, current, 65491, () => {
          binding.receiver = true
          deliver()
        })
        observe(
          call,
          args[0],
          callable(body),
          65490,
          () => {
            binding.callback = true
            deliver()
          },
          () => {
            binding.ambiguous = true
          },
        )
        // This is the child token produced by the shared modeled withScope transfer.
        current = childScope(frame.site)
        enclosing = body
        enclosingSpan = frame.entry
      }
      if (!within(enclosingSpan, source.context)) return

      let ordinaryPortEdges: (() => boolean) | undefined
      if (source.port) {
        const caller = at(source.port.call)
        const helper = functions.get(key(source.port.helper))
        const methodCall = at(source.port.methodCall)
        const contextInfo = global.functionInfos.get(context)
        const helperInfo = helper && global.functionInfos.get(helper)
        const invocation = methodCall?.path.node.callee
        const field =
          invocation?.type === 'MemberExpression' &&
          (invocation.computed ? invocation.property?.value : invocation.property?.name)
        if (
          !caller ||
          !helper ||
          !helperInfo ||
          !methodCall ||
          !contextInfo ||
          !inside(caller, enclosing) ||
          !inside(methodCall, helper) ||
          typeof field !== 'string' ||
          !plainArguments(caller)?.some((argument) => {
            const properties = fields(argument)
            const target = properties?.get(field)
            return same(
              target?.type === 'ObjectMethod' ? target : dataField(properties, field),
              source.context,
            )
          })
        )
          return
        const calls = solver.fragmentState.callToFunction
        ordinaryPortEdges = () =>
          !!calls.get(caller.path.node)?.has(helperInfo) &&
          !!calls.get(methodCall.path.node)?.has(contextInfo)
      }

      const expected = projection(source.root.projection, 'activate', source.root.member, rootService)
      let seeded = false
      const publish = () => {
        if (!seeded && available(entry)) {
          seeded = true
          // Admission supplies the live scope. Registration itself is a passive effect.
          solver.addTokenConstraint(receiver, variables.nodeVar(parameter))
        }
        deliver()
      }
      const entry = registration(source.root, source.root.member, expected, 'publisher', publish)
      return {
        receiver: current,
        authority: authorization,
        ready: () =>
          seeded &&
          available(entry) &&
          frames.every(({ receiver, callback, ambiguous }) => receiver && callback && !ambiguous),
        ordinaryPortEdges,
      }
    }

    function providerRoute(
      source: JellyMulticastProvider,
      invocation: JellyBoundCall,
      selection: JellyBoundCall,
      service: EngineToken,
    ): PublisherRoute | undefined {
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
      if (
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
        !inside(selection, provider) ||
        !inside(invocation, provider)
      )
        return

      const startupScope = native('cordis:multicast-startup:' + stamp)
      const receiver = scope('multicast-provider:' + stamp)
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
        // The authored provider admission is a premise. Avoid an edge from startup.implement.
        solver.addTokenConstraint(receiver, variables.nodeVar(providerParameter))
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
      return {
        receiver,
        authority: service,
        ready: () => providerBound && !task.reason && !providerOpen,
      }
    }

    function open(reason: string): JellyMulticastDelivery {
      return {
        ...flow,
        status: 'open',
        reason,
        registrations: flow.registrations.map((registration) => ({
          ...registration,
          status: 'open',
          deliveryStatus: 'open',
        })),
      }
    }
    const mechanism = projected ? 'use' : 'self'
    if (
      sites.has(stamp) ||
      flow.registrations.length === 0 ||
      new Set(flow.registrations.map(({ site }) => key(site))).size !== flow.registrations.length ||
      !lookup ||
      !method(lookup, mechanism) ||
      plainArguments(lookup)?.length !== 1 ||
      !destination ||
      !same(method(destination, flow.member), use) ||
      plainArguments(destination)?.length !== 1
    ) {
      pending.push(() => open('Could not bind the exact multicast protocol and dispatch.'))
      continue
    }
    const service = protocol(flow)
    if (!service) {
      pending.push(() => open('Could not bind the exact multicast protocol.'))
      continue
    }
    sites.add(stamp)
    route = projected
      ? projectedRoute(flow.publisher, destination, lookup, service)
      : providerRoute(flow.provider, destination, lookup, service)
    if (!route) {
      pending.push(() => open('Could not bind the authored multicast publisher.'))
      continue
    }
    const { receiver, authority } = route
    for (const subscription of flow.registrations) {
      const expected = projection(subscription.projection, 'activate', flow.member, service)
      const bound = registration(subscription, flow.member, expected, 'listener', deliver)
      slots.push({ ...bound, delivered: false })
    }
    const facade = native('cordis:multicast-facade:' + stamp)
    const broadcast = native('cordis:multicast-dispatch:' + stamp, (call) => {
      if (!same(call.path.node, flow.site) || call.callArgs.length !== 1) return
      dispatch = call
      deliver()
    })
    solver.addTokenConstraint(broadcast, variables.objPropVar(facade, flow.member))
    const select = native('cordis:multicast-access:' + stamp, ({ path, op, callArgs }) => {
      if (!same(path.node, use) || callArgs.length !== 1) return
      const result = op.expVar(path.node, path)
      if (!result) return
      observe({ path, operation: op }, callArgs[0], authority, 65493, () => {
        solver.addTokenConstraint(facade, result)
      })
    })
    solver.addTokenConstraint(select, variables.objPropVar(receiver, mechanism))
    const selected = route
    pending.push(() => {
      const bound =
        selected.ready() && dispatch !== undefined && (selected.ordinaryPortEdges?.() ?? true)
      const closed = bound && slots.every((slot) => available(slot) && slot.delivered)
      return {
        ...flow,
        status: closed ? 'flowed' : 'open',
        ...(!closed && {
          reason: 'Jelly left a multicast publisher or registration route unresolved.',
        }),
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
