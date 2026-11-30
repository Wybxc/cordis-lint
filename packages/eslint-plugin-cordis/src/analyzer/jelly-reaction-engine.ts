import type {
  EngineFunctionToken,
  EngineNode,
  EngineOperations,
  EnginePath,
  EngineSolver,
  EngineToken,
  EngineVariable,
  JellySourceSpan,
} from './jelly-engine.js'

export interface JellyReactionEndpoint {
  readonly component: JellySourceSpan
  readonly install: JellySourceSpan
  readonly frames: readonly { readonly site: JellySourceSpan; readonly entry: JellySourceSpan }[]
}

export interface JellyReactionFlow {
  readonly site: JellySourceSpan
  readonly entry: JellySourceSpan
  readonly runtime: JellySourceSpan
  readonly declaration: JellySourceSpan
  readonly component: JellySourceSpan
  readonly service: JellySourceSpan
  readonly projection?: JellySourceSpan
  readonly caller: JellySourceSpan
  readonly owner: JellyReactionEndpoint
  readonly subject: JellyReactionEndpoint
}

export type JellyReactionRole = 'owner' | 'subject' | 'activation'
export type JellyReactionDelivery = JellyReactionFlow & {
  readonly status: Readonly<Record<JellyReactionRole, 'flowed' | 'open'>>
  readonly ownerCandidates: readonly JellySourceSpan[]
  readonly subjectCandidates: readonly JellySourceSpan[]
  readonly reason?: string
}

export function reactionCallerPath(
  { caller, runtime, declaration, component, service, projection, owner, subject }: JellyReactionFlow,
  role: JellyReactionRole,
): readonly JellySourceSpan[] {
  if (role === 'activation') {
    return [caller, runtime, declaration, component, service, ...(projection ? [projection] : [])]
  }
  const endpoint = role === 'owner' ? owner : subject
  return [
    caller,
    runtime,
    declaration,
    ...endpoint.frames.flatMap(({ site, entry }) => [site, entry]),
    endpoint.install,
  ]
}

type Call = { readonly path: EnginePath; readonly operation: EngineOperations }

interface ReactionEngine {
  readonly solver: EngineSolver
  readonly paths: ReadonlyMap<string, Call | null>
  readonly functions: ReadonlyMap<string, EngineNode | null>
  readonly key: (span: JellySourceSpan) => string
  readonly native: (name: string) => EngineToken
  readonly callable: (node: EngineNode) => EngineFunctionToken
}

function plainArgs(call: Call | undefined | null): readonly EngineNode[] | undefined {
  const node = call?.path.node
  if (
    node?.type === 'CallExpression' &&
    !node.arguments?.some(({ type }) => type === 'SpreadElement')
  ) {
    return node.arguments
  }
}

function memberReceiver(call: Call, name: string): EngineVariable | undefined {
  const callee = call.path.node.callee
  if (callee?.type !== 'MemberExpression' || !callee.object) return
  const property = callee.property
  const member = callee.computed ? property?.value : property?.name
  if (member === name) return call.operation.expVar(callee.object, call.path)
}

/** Attach reaction roles to Jelly's value-flow graph; selected path authority is checked separately. */
export function prepareJellyReactions(engine: ReactionEngine, flows: readonly JellyReactionFlow[]) {
  const { solver, paths, functions, key, native, callable } = engine
  const global = solver.globalState
  const at = (source: JellySourceSpan) => paths.get(key(source))
  const value = (call: Call, node: EngineNode) => call.operation.expVar(node, call.path)
  const origins = new Map<string, EngineToken>()
  const handles = new Map<string, EngineToken>()
  const components = new Map<EngineToken, JellySourceSpan>()
  const listeners = new Map<EngineNode, { left: Set<EngineToken>; right: Set<EngineToken> }>()
  const activated = new Set<EngineNode>()
  const activationInputs = new Map<
    string,
    {
      selected: EngineFunctionToken
      bodyValues: Set<EngineToken>
      targetValues: Set<EngineToken>
      matchesRuntime: () => boolean
    }
  >()

  function origin(kind: 'runtime' | 'component', span: JellySourceSpan): EngineToken | undefined {
    const id = kind + ':' + key(span)
    const existing = origins.get(id)
    if (existing) return existing
    const call = at(span)
    const args = plainArgs(call)
    if (!call || args?.length !== (kind === 'component' ? 2 : 1)) return
    const result = value(call, call.path.node)
    if (!result) return
    const token = native('cordis:reaction-' + id)
    origins.set(id, token)
    solver.addTokenConstraint(token, result)
    return token
  }

  function endpoint(runtime: JellySourceSpan, role: JellyReactionEndpoint): EngineToken | undefined {
    const id = JSON.stringify([key(runtime), key(role.install), key(role.component)])
    const existing = handles.get(id)
    if (existing) return existing
    const call = at(role.install)
    const args = plainArgs(call)
    if (!call || !args || (args.length !== 2 && args.length !== 3)) return
    const receiver = memberReceiver(call, 'install')
    const component = origin('component', role.component)
    const host = origin('runtime', runtime)
    const result = value(call, call.path.node)
    const operand = value(call, args[0])
    if (!receiver || !component || !host || !result || !operand) return
    const token = native('cordis:reaction-handle:' + id)
    handles.set(id, token)
    components.set(token, role.component)
    let matchesRuntime = false
    let matchesComponent = false
    const seed = () => {
      if (matchesRuntime && matchesComponent) solver.addTokenConstraint(token, result)
    }
    solver.addForAllTokensConstraint(receiver, 65529, { n: call.path.node, t: token }, (actual) => {
      if (actual !== host) return
      matchesRuntime = true
      seed()
    })
    solver.addForAllTokensConstraint(operand, 65528, { n: call.path.node, t: token }, (actual) => {
      if (actual !== component) return
      matchesComponent = true
      seed()
    })
    return token
  }

  const pending = flows.map((flow) => {
    const react = at(flow.site)
    const args = plainArgs(react)
    const child = at(flow.component)
    const specification = plainArgs(child)
    const activation = functions.get(key(flow.entry))
    const caller = at(flow.caller)
    if (!react || args?.length !== 4 || !child || specification?.length !== 2 || !activation || !caller)
      return { flow, reason: 'The reaction call, its source caller, or its child could not be bound.' }
    const receiver = memberReceiver(react, 'react')
    const runtime = origin('runtime', flow.runtime)
    const owner = endpoint(flow.runtime, flow.owner)
    const subject = endpoint(flow.runtime, flow.subject)
    const leftArgument = value(react, args[0])
    const rightArgument = value(react, args[2])
    const targetComponent = value(react, args[1])
    const expectedComponent = origin('component', flow.component)
    const body = value(child, specification[1])
    if (
      !receiver ||
      !runtime ||
      !owner ||
      !subject ||
      owner === subject ||
      !leftArgument ||
      !rightArgument ||
      !targetComponent ||
      !expectedComponent ||
      !body
    ) {
      return { flow, reason: 'Could not attach distinct handles to the exact runtime and child.' }
    }

    const activationKey = JSON.stringify([
      key(flow.site),
      key(flow.runtime),
      key(flow.entry),
      key(flow.component),
    ])
    let inputs = activationInputs.get(activationKey)
    if (!inputs) {
      const selected = callable(activation)
      const targetValues = new Set<EngineToken>()
      const bodyValues = new Set<EngineToken>()
      let matchesRuntime = false
      solver.addForAllTokensConstraint(receiver, 65527, { n: react.path.node, t: runtime }, (token) => {
        if (token === runtime) matchesRuntime = true
      })
      solver.addForAllTokensConstraint(
        targetComponent,
        65526,
        { n: react.path.node, t: expectedComponent },
        (token) => {
          if (token === expectedComponent) targetValues.add(token)
        },
      )
      solver.addForAllTokensConstraint(body, 65525, { n: react.path.node, t: selected }, (token) => {
        bodyValues.add(token)
      })
      inputs = { selected, targetValues, bodyValues, matchesRuntime: () => matchesRuntime }
      activationInputs.set(activationKey, inputs)
    }
    const previous = listeners.get(react.path.node)
    const roleValues = previous ?? { left: new Set<EngineToken>(), right: new Set<EngineToken>() }
    if (!previous) {
      listeners.set(react.path.node, roleValues)
      solver.addForAllTokensConstraint(leftArgument, 65524, { n: react.path.node }, (token) => {
        if (components.has(token)) roleValues.left.add(token)
      })
      solver.addForAllTokensConstraint(rightArgument, 65523, { n: react.path.node }, (token) => {
        if (components.has(token)) roleValues.right.add(token)
      })
    }
    return {
      flow,
      react,
      caller,
      ...inputs,
      expectedComponent,
      owner,
      subject,
      roleValues,
    }
  })

  function helperFrame({ site, entry }: JellyReactionEndpoint['frames'][number]): boolean {
    const call = at(site)
    const fn = functions.get(key(entry))
    const target = fn && global.functionInfos.get(fn)
    return !!call && !!target && !!solver.fragmentState.callToFunction.get(call.path.node)?.has(target)
  }

  function candidates(values: ReadonlySet<EngineToken>): readonly JellySourceSpan[] {
    return [
      ...new Map(
        [...values].flatMap((token) => {
          const component = components.get(token)
          return component ? [[key(component), component] as const] : []
        }),
      ).values(),
    ]
  }

  return {
    hasConstraints: handles.size > 0,
    finish(
      delivered: (site: JellySourceSpan, entry: JellySourceSpan) => void,
    ): JellyReactionDelivery[] {
      return pending.map((row) => {
        const { flow } = row
        if (!('react' in row) || !row.matchesRuntime()) {
          return {
            ...flow,
            status: { owner: 'open', subject: 'open', activation: 'open' },
            ownerCandidates: [],
            subjectCandidates: [],
            reason: row.reason ?? 'The reaction receiver did not flow from the authored runtime.',
          }
        }
        const { react, caller, owner, subject, roleValues, selected, bodyValues } = row
        const actor = global.getEnclosingFunctionOrModule(react.path)
        const callerBound =
          caller.path.node === react.path.node ||
          solver.fragmentState.callToFunction.get(caller.path.node)?.has(actor)
        const ownerBound =
          callerBound && roleValues.left.has(owner) && flow.owner.frames.every(helperFrame)
        const subjectBound =
          callerBound && roleValues.right.has(subject) && flow.subject.frames.every(helperFrame)
        const bodyBound =
          ownerBound &&
          subjectBound &&
          row.targetValues.has(row.expectedComponent) &&
          bodyValues.size === 1 &&
          bodyValues.has(selected)
        if (bodyBound && !activated.has(react.path.node)) {
          activated.add(react.path.node)
          const authority = native('cordis:reaction-activation:' + key(flow.site))
          const config = value(react, react.path.node.arguments![3])
          react.operation.callFunctionTokenBound(
            selected,
            undefined,
            actor,
            [authority, config],
            undefined,
            false,
            react.path,
            { native: true },
          )
          delivered(flow.site, flow.entry)
        }
        return {
          ...flow,
          status: {
            owner: ownerBound ? 'flowed' : 'open',
            subject: subjectBound ? 'flowed' : 'open',
            activation: bodyBound ? 'flowed' : 'open',
          },
          ownerCandidates: candidates(roleValues.left),
          subjectCandidates: candidates(roleValues.right),
          ...(!bodyBound && {
            reason:
              !ownerBound || !subjectBound
                ? 'An endpoint or its authored helper path did not flow through the candidate graph.'
                : 'The child activation callback did not flow uniquely from its declaration.',
          }),
        }
      })
    },
  }
}
