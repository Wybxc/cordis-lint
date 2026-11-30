import type {
  EngineAllocationToken,
  EngineFunctionToken,
  EngineNativeCall,
  EngineNode,
  EngineOperations,
  EnginePath,
  EngineSolver,
  EngineToken,
  EngineVariable,
  JellySourceSpan,
} from './jelly-engine.js'

export interface JellyStartupDriver {
  readonly site: JellySourceSpan
  readonly acquire: JellySourceSpan
  readonly release: JellySourceSpan
  readonly lease: JellySourceSpan
}

export interface JellyStartupProvision {
  readonly site: JellySourceSpan
  readonly service: JellySourceSpan
}

export interface JellyStartupFlow {
  readonly component: JellySourceSpan
  readonly activation: JellySourceSpan
  readonly site: JellySourceSpan
  readonly entry: JellySourceSpan
  readonly drivers: readonly JellyStartupDriver[]
  readonly provisions?: readonly JellyStartupProvision[]
}

type Status = 'flowed' | 'open'

export interface JellyStartupDelivery extends JellyStartupFlow {
  readonly status: Status
  readonly drivers: readonly (JellyStartupDriver & {
    readonly acquireStatus: Status
    readonly releaseStatus: Status
    readonly values: readonly JellySourceSpan[]
    readonly reason?: string
  })[]
  readonly provisions: readonly (JellyStartupProvision & { readonly status: Status })[]
  readonly reason?: string
}

type Call = { readonly path: EnginePath; readonly operation: EngineOperations }

interface StartupEngine {
  readonly solver: EngineSolver
  readonly paths: ReadonlyMap<string, Call | null>
  readonly functions: ReadonlyMap<string, EngineNode | null>
  readonly key: (span: JellySourceSpan) => string
  readonly span: (node: EngineNode) => JellySourceSpan | undefined
  readonly native: (name: string, invoke?: (call: EngineNativeCall) => void) => EngineToken
  readonly callable: (node: EngineNode) => EngineFunctionToken
  readonly object: (token: EngineToken) => EngineAllocationToken | undefined
  readonly escapeMarker: (token: EngineToken) => boolean
  readonly fields: (node: EngineNode | undefined) => Map<string, EngineNode> | undefined
  readonly fulfillment: (
    input: EngineVariable,
    key: number,
    node: EngineNode,
    accept: (token: EngineToken) => void,
    context?: EngineToken,
  ) => void
  readonly fulfilledProperty: string
  readonly modeled: (
    kind: 'startup-task' | 'startup-acquire',
    site: JellySourceSpan,
    entry: JellySourceSpan,
  ) => void
}

function argsOf(call: Call | null | undefined, count: number): readonly EngineNode[] | undefined {
  const node = call?.path.node
  if (
    node?.type === 'CallExpression' &&
    node.arguments?.length === count &&
    node.arguments.every(({ type }) => type !== 'SpreadElement')
  )
    return node.arguments
}

function callableParameter(node: EngineNode, count: number): boolean {
  return (
    !node.generator &&
    node.params?.length === count &&
    node.params.every(({ type }) => type === 'Identifier' || type === 'ObjectPattern')
  )
}

interface DriverCandidates {
  readonly driver: JellyStartupDriver
  readonly values: Map<string, JellySourceSpan>
  entered: boolean
  reason?: string
  fulfillmentReason?: string
}

interface ProvisionCandidate {
  readonly provision: JellyStartupProvision
  readonly token?: EngineToken
  delivered: boolean
}

interface StartupCandidates {
  readonly flow: JellyStartupFlow
  readonly drivers: Map<string, DriverCandidates>
  readonly provisions: Map<string, ProvisionCandidate>
  entered: boolean
  reason?: string
}

/** Model startup delivery separately from the runtime's readiness and retirement receipts. */
export function prepareJellyStartups(bridge: StartupEngine, flows: readonly JellyStartupFlow[]) {
  const { solver, paths, functions, key, span, native, callable, object, fields } = bridge
  const vp = solver.varProducer
  const global = solver.globalState
  const pending: StartupCandidates[] = []
  const services = new Map<string, EngineToken>()
  const sources = new Set<string>()
  const call = (site: JellySourceSpan) => paths.get(key(site))
  const exp = (record: Call, node: EngineNode) => record.operation.expVar(node, record.path)
  const knownService = (site: JellySourceSpan): EngineToken | undefined => {
    const id = key(site)
    const known = services.get(id)
    if (known) return known
    const record = call(site)
    if (!record || !argsOf(record, 2)) return
    const result = exp(record, record.path.node)
    if (!result) return
    const token = native('cordis:startup-service:' + id)
    services.set(id, token)
    solver.addTokenConstraint(token, result)
    return token
  }
  for (const flow of flows) {
    const keyOfStart = key(flow.site)
    const drivers = new Map(
      flow.drivers.map((driver): [string, DriverCandidates] => [
        key(driver.site),
        { driver, values: new Map(), entered: false },
      ]),
    )
    const provisions = new Map(
      (flow.provisions ?? []).map((provision): [string, ProvisionCandidate] => [
        key(provision.site),
        { provision, token: knownService(provision.service), delivered: false },
      ]),
    )
    const route: StartupCandidates = { flow, drivers, provisions, entered: false }
    pending.push(route)
    const start = call(flow.site)
    const definition = call(flow.component)
    const startArgs = argsOf(start, 1)
    const definitionArgs = argsOf(definition, 2)
    const activation = functions.get(key(flow.activation))
    const task = functions.get(key(flow.entry))
    if (
      sources.has(keyOfStart) ||
      !start ||
      !startArgs ||
      !definition ||
      !definitionArgs ||
      !activation ||
      !task ||
      !callableParameter(task, 1) ||
      global.functionInfos.get(activation) !== global.getEnclosingFunctionOrModule(start.path)
    ) {
      route.reason = 'Could not bind the startup task to its exact activation.'
      continue
    }
    sources.add(keyOfStart)
    const activationValue = exp(definition, definitionArgs[1])
    const taskValue = exp(start, startArgs[0])
    if (!activationValue || !taskValue) {
      route.reason = 'The startup or activation callback operand was unavailable.'
      continue
    }
    const scope = native('cordis:startup-scope:' + keyOfStart)
    const acquire = native('cordis:startup-acquire:' + keyOfStart, (nativeCall) => {
      const { path, callArgs, op } = nativeCall
      const site = span(path.node)
      const candidate = site && drivers.get(key(site))
      if (!site || !candidate || callArgs.length !== 1 || candidate.entered || candidate.reason) return
      const { driver } = candidate
      const literal = callArgs[0]
      const members = fields(literal)
      const left = functions.get(key(driver.acquire))
      const right = functions.get(key(driver.release))
      if (
        !members ||
        members.size !== 2 ||
        !members.has('acquire') ||
        !members.has('release') ||
        !left ||
        !right ||
        (!callableParameter(left, 0) && !callableParameter(left, 1)) ||
        !callableParameter(right, 1)
      ) {
        candidate.reason = 'The authored acquisition did not have an exact own driver table.'
        return
      }
      const record = op.expVar(literal, path)
      if (!record) return
      const leftToken = callable(left)
      const rightToken = callable(right)
      const result = vp.intermediateVar(path.node, 'Cordis private startup driver result')
      let observedTable = false
      solver.addForAllTokensConstraint(record, 65520, { n: path.node, t: acquire }, (token) => {
        const table = object(token)
        if (!table || table.allocSite !== literal) {
          if (!bridge.escapeMarker(token))
            candidate.reason ??= 'The driver table had another candidate value.'
          return
        }
        if (observedTable) return
        observedTable = true
        let leftBound = false
        let rightBound = false
        const startDriver = () => {
          if (!leftBound || !rightBound || candidate.entered || candidate.reason) return
          candidate.entered = true
          op.callFunctionTokenBound(
            leftToken,
            record,
            global.getEnclosingFunctionOrModule(path),
            [native('cordis:startup-signal:' + key(site))],
            undefined,
            false,
            path,
            { native: true },
          )
          solver.addSubsetConstraint(vp.returnVar(left), result)
          bridge.modeled('startup-acquire', site, driver.acquire)
        }
        solver.addForAllTokensConstraint(
          vp.objPropVar(token, 'acquire'),
          65519,
          { n: path.node, t: token },
          (value) => {
            if (value === leftToken) {
              leftBound = true
              startDriver()
            } else if (!bridge.escapeMarker(value))
              candidate.reason ??= 'The acquire callable had another candidate value.'
          },
        )
        solver.addForAllTokensConstraint(
          vp.objPropVar(token, 'release'),
          65518,
          { n: path.node, t: token },
          (value) => {
            if (value === rightToken) {
              rightBound = true
              startDriver()
            } else if (!bridge.escapeMarker(value))
              candidate.reason ??= 'The release callable had another candidate value.'
          },
        )
      })
      const output = op.expVar(path.node, path)
      const promise = output && op.newPromiseToken(path.node)
      if (output && promise) solver.addTokenConstraint(promise, output)
      bridge.fulfillment(
        result,
        65517,
        path.node,
        (value) => {
          // Own fresh returns use the independently checked non-thenable lease.
          // Jelly widens escaped values with @Unknown, so still require the exact allocation.
          if (bridge.escapeMarker(value)) return
          const allocation = object(value)?.allocSite
          const arrived = allocation && span(allocation)
          if (
            !arrived ||
            key(arrived) !== key(driver.lease) ||
            fields(allocation)?.has('then') !== false
          ) {
            candidate.fulfillmentReason ??= 'The startup driver can fulfill with an unresolved lease.'
            return
          }
          candidate.values.set(key(arrived), arrived)
          if (right.type !== 'ArrowFunctionExpression') {
            solver.addSubsetConstraint(record, vp.thisVar(right))
          }
          solver.addTokenConstraint(value, vp.nodeVar(right.params![0]))
          if (promise)
            solver.addTokenConstraint(value, vp.objPropVar(promise, bridge.fulfilledProperty))
        },
        acquire,
      )
    })
    const provide = native('cordis:startup-provide:' + keyOfStart, ({ path, callArgs, op }) => {
      const site = span(path.node)
      const candidate = site && provisions.get(key(site))
      if (
        !candidate?.token ||
        callArgs.length !== 2 ||
        callArgs.some(({ type }) => type === 'SpreadElement')
      )
        return
      const service = op.expVar(callArgs[0], path)
      solver.addForAllTokensConstraint(service, 65516, { n: path.node, t: provide }, (token) => {
        if (token === candidate.token) candidate.delivered = true
      })
    })
    solver.addTokenConstraint(acquire, vp.objPropVar(scope, 'acquire'))
    solver.addTokenConstraint(provide, vp.objPropVar(scope, 'provide'))
    const activationToken = callable(activation)
    const taskToken = callable(task)
    let activationBound = false
    let taskBound = false
    const enter = () => {
      if (!activationBound || !taskBound || route.entered || route.reason) return
      route.entered = true
      start.operation.callFunctionTokenBound(
        taskToken,
        undefined,
        global.getEnclosingFunctionOrModule(start.path),
        [scope],
        undefined,
        false,
        start.path,
        { native: true },
      )
      bridge.modeled('startup-task', flow.site, flow.entry)
    }
    solver.addForAllTokensConstraint(
      activationValue,
      65522,
      { n: start.path.node, t: activationToken },
      (token) => {
        if (token === activationToken) {
          activationBound = true
          enter()
        } else if (!bridge.escapeMarker(token))
          route.reason ??= 'The activation callback had an extra candidate.'
      },
    )
    solver.addForAllTokensConstraint(
      taskValue,
      65521,
      { n: start.path.node, t: taskToken },
      (token) => {
        if (token === taskToken) {
          taskBound = true
          enter()
        } else if (!bridge.escapeMarker(token))
          route.reason ??= 'The startup callback had an extra candidate.'
      },
    )
  }
  return {
    hasConstraints: sources.size > 0,
    deliveries(): JellyStartupDelivery[] {
      return pending.map(({ flow, drivers, provisions, entered, reason }) => ({
        ...flow,
        status: entered && !reason ? 'flowed' : 'open',
        drivers: [...drivers.values()].map(({ driver, entered, values, reason, fulfillmentReason }) => {
          const unresolved = reason ?? fulfillmentReason
          return {
            ...driver,
            acquireStatus: entered && !reason ? 'flowed' : 'open',
            releaseStatus: entered && !unresolved && values.size ? 'flowed' : 'open',
            values: [...values.values()],
            ...(unresolved && { reason: unresolved }),
          }
        }),
        provisions: [...provisions.values()].map(({ provision, delivered }) => ({
          ...provision,
          status: delivered ? 'flowed' : 'open',
        })),
        ...(reason && { reason }),
      }))
    },
  }
}
