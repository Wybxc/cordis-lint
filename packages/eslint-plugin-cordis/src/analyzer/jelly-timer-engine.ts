import type {
  EngineAllocationToken,
  EngineNativeCall,
  EngineNode,
  EngineToken,
  JellySourceSpan,
} from './jelly-engine.js'
import {
  bindOwnedEntry,
  callableParameters,
  plainArguments,
  type OwnedEntryCandidate,
  type OwnedEntryEngine,
  type OwnedEntrySource,
} from './jelly-owned-entry.js'

export interface JellyTimerOperation {
  readonly site: JellySourceSpan
  readonly use: JellySourceSpan
  readonly service: JellySourceSpan
  readonly provision: JellySourceSpan
  readonly member: string
  readonly entry: JellySourceSpan
}

export interface JellyTimerFlow extends OwnedEntrySource {
  readonly kind: 'interval' | 'timeout'
  readonly delay: JellySourceSpan
  readonly options?: JellySourceSpan
  readonly ref: boolean
  readonly operations: readonly JellyTimerOperation[]
  readonly signals: readonly JellySourceSpan[]
}

type Status = 'flowed' | 'open'
export interface JellyTimerDelivery extends JellyTimerFlow {
  readonly status: Status
  readonly operations: readonly (JellyTimerOperation & {
    readonly status: Status
    readonly reason?: string
  })[]
  readonly reason?: string
}

interface TimerEngine extends OwnedEntryEngine {
  readonly span: (node: EngineNode) => JellySourceSpan | undefined
  readonly native: (name: string, invoke?: (call: EngineNativeCall) => void) => EngineToken
  readonly scope: (name: string) => EngineToken
  readonly object: (token: EngineToken) => EngineAllocationToken | undefined
  readonly fields: (node: EngineNode | undefined) => Map<string, EngineNode> | undefined
  readonly modeled: (
    kind: 'timer-task' | 'timer-operation',
    site: JellySourceSpan,
    entry: JellySourceSpan,
  ) => void
}

function memberName(expression: EngineNode | undefined): unknown {
  if (expression?.type !== 'MemberExpression') return
  return expression.computed ? expression.property?.value : expression.property?.name
}

type Candidate = JellyTimerOperation & { invoked: boolean; reason?: string }
type Use = { readonly service: EngineToken; readonly facade: EngineToken }

/** Install a hypothetical admitted callback route and solve its exact scoped member calls. */
export function prepareJellyTimers(bridge: TimerEngine, flows: readonly JellyTimerFlow[]) {
  const { solver, paths, functions, key, span, native, callable, scope, object, fields, escapeMarker } =
    bridge
  const vp = solver.varProducer
  const global = solver.globalState
  const services = new Map<string, EngineToken>()
  const pending: { flow: JellyTimerFlow; callback: OwnedEntryCandidate; candidates: Candidate[] }[] = []
  const startSites = new Set<string>()
  const call = (site: JellySourceSpan) => paths.get(key(site))
  const serviceToken = (site: JellySourceSpan): EngineToken | undefined => {
    const id = key(site)
    const known = services.get(id)
    if (known) return known
    const constructor = call(site)
    if (!constructor || plainArguments(constructor)?.length !== 2) return
    const token = native('cordis:timer-service:' + id)
    const result = constructor.operation.expVar(constructor.path.node, constructor.path)
    if (!result) return
    services.set(id, token)
    solver.addTokenConstraint(token, result)
    return token
  }
  for (const flow of flows) {
    const startKey = key(flow.site)
    const candidates = flow.operations.map((operation): Candidate => ({ ...operation, invoked: false }))
    if (startSites.has(startKey)) {
      pending.push({
        flow,
        callback: { entered: false, reason: 'The timer source was ambiguous.' },
        candidates,
      })
      continue
    }
    startSites.add(startKey)
    const sourceScope = scope('timer:' + startKey)
    const uses = new Map<string, Use>()
    const members = new Map<string, Map<string, (call: EngineNativeCall) => void>>()
    for (const candidate of candidates) {
      const { site, use, service, provision, entry, member } = candidate
      const destination = call(site)
      const implementation = call(provision)
      const providerArgs = plainArguments(implementation)
      const target = functions.get(key(entry))
      const expected = serviceToken(service)
      if (
        !destination ||
        !plainArguments(destination) ||
        !implementation ||
        providerArgs?.length !== 2 ||
        memberName(implementation.path.node.callee) !== 'provide' ||
        !target ||
        !callableParameters(target) ||
        !expected
      ) {
        candidate.reason = 'Could not locate the exact timer operation and its provider.'
        continue
      }
      const [serviceArgument, literal] = providerArgs
      const field = fields(literal)?.get(member)
      const table = implementation.operation.expVar(literal, implementation.path)
      const providerService = implementation.operation.expVar(serviceArgument, implementation.path)
      if (!field || !table || !providerService) {
        candidate.reason = 'The provider did not have an exact own operation table.'
        continue
      }
      const useKey = key(use)
      let bound = uses.get(useKey)
      if (bound && bound.service !== expected) {
        candidate.reason = 'The timer lookup has competing source services.'
        continue
      }
      if (!bound) {
        bound = { service: expected, facade: native('cordis:timer-facade:' + startKey + ':' + useKey) }
        uses.set(useKey, bound)
      }

      const node = destination.path.node
      const targetToken = callable(target)
      const receiver = vp.intermediateVar(node, 'Cordis timer captured provider receiver')
      let provider = false
      let memberBound = false
      let invoking: EngineNativeCall | undefined
      const invoke = () => {
        if (!provider || !memberBound || !invoking || candidate.invoked || candidate.reason) return
        const { path, callArgs, op } = invoking
        candidate.invoked = true
        op.callFunctionTokenBound(
          targetToken,
          receiver,
          global.getEnclosingFunctionOrModule(path),
          callArgs.map((arg) => op.expVar(arg, path)),
          op.expVar(path.node, path),
          false,
          path,
          { native: true },
        )
        bridge.modeled('timer-operation', site, entry)
      }
      const memberKey = JSON.stringify([useKey, member])
      let registeredCalls = members.get(memberKey)
      if (!registeredCalls) {
        const invocations = new Map<string, (call: EngineNativeCall) => void>()
        const token = native('cordis:timer-member:' + startKey + ':' + memberKey, (nativeCall) => {
          const actual = span(nativeCall.path.node)
          if (actual && nativeCall.callArgs.every(({ type }) => type !== 'SpreadElement'))
            invocations.get(key(actual))?.(nativeCall)
        })
        members.set(memberKey, invocations)
        registeredCalls = invocations
        solver.addTokenConstraint(token, vp.objPropVar(bound.facade, member))
      }
      registeredCalls.set(key(site), (nativeCall) => {
        invoking = nativeCall
        invoke()
      })
      solver.addForAllTokensConstraint(providerService, 65512, { n: node, t: expected }, (value) => {
        if (value === expected) {
          provider = true
          invoke()
        }
      })
      let observedTable = false
      solver.addForAllTokensConstraint(table, 65511, { n: node, t: targetToken }, (value) => {
        const record = object(value)
        if (!record || record.allocSite !== literal) {
          if (!escapeMarker(value)) candidate.reason ??= 'The provider has another candidate table.'
          return
        }
        if (observedTable) return
        observedTable = true
        solver.addTokenConstraint(value, receiver)
        solver.addForAllTokensConstraint(
          vp.objPropVar(value, member),
          65510,
          { n: node, t: value },
          (method) => {
            if (method === targetToken) {
              memberBound = true
              invoke()
            } else if (!escapeMarker(method))
              candidate.reason ??= 'The provider member has another candidate.'
          },
        )
      })
    }

    const use = native('cordis:timer-use:' + startKey, ({ path, callArgs, op }) => {
      const actual = span(path.node)
      const source = actual && uses.get(key(actual))
      if (!source || callArgs.length !== 1 || callArgs[0].type === 'SpreadElement') return
      const operand = op.expVar(callArgs[0], path)
      const output = op.expVar(path.node, path)
      if (!output) return
      solver.addForAllTokensConstraint(operand, 65513, { n: path.node, t: use }, (token) => {
        if (token === source.service) solver.addTokenConstraint(source.facade, output)
      })
    })
    solver.addTokenConstraint(use, vp.objPropVar(sourceScope, 'use'))
    solver.addTokenConstraint(
      native('cordis:timer-signal:' + startKey),
      vp.objPropVar(sourceScope, 'signal'),
    )
    const callback = bindOwnedEntry(
      bridge,
      flow,
      sourceScope,
      [65515, 65514],
      (registration, args, entry) => {
        const delay = args[0] && span(args[0])
        const options = args[2] && span(args[2])
        if (
          memberName(registration.path.node.callee) !== flow.kind ||
          args.length !== (flow.options ? 3 : 2) ||
          !delay ||
          key(delay) !== key(flow.delay) ||
          !entry.params ||
          entry.params.length > 1 ||
          (flow.options && (!options || key(options) !== key(flow.options)))
        )
          return
        const optionFields = flow.options ? fields(args[2]) : new Map<string, EngineNode>()
        const ref = optionFields?.get('ref')
        const value = ref && (ref.value as EngineNode)
        if (
          !optionFields ||
          optionFields.size !== (ref ? 1 : 0) ||
          (ref && (value?.type !== 'BooleanLiteral' || value.value !== flow.ref)) ||
          (!ref && !flow.ref)
        )
          return
        return args[1]
      },
      () => bridge.modeled('timer-task', flow.site, flow.entry),
    )
    pending.push({ flow, callback, candidates })
  }
  return {
    hasConstraints: startSites.size > 0,
    deliveries(): JellyTimerDelivery[] {
      return pending.map(({ flow, callback, candidates }) => ({
        ...flow,
        status: callback.entered && !callback.reason ? 'flowed' : 'open',
        ...(callback.reason && { reason: callback.reason }),
        operations: candidates.map(({ invoked, reason, ...operation }) => ({
          ...operation,
          status: invoked && !reason ? 'flowed' : 'open',
          ...(reason && { reason }),
        })),
      }))
    },
  }
}
