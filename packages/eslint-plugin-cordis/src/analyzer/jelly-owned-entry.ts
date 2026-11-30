import type {
  EngineFunctionToken,
  EngineNode,
  EngineOperations,
  EnginePath,
  EngineSolver,
  EngineToken,
  JellySourceSpan,
} from './jelly-engine.js'

export type JellyBoundCall = { readonly path: EnginePath; readonly operation: EngineOperations }

export interface OwnedEntryEngine {
  readonly solver: EngineSolver
  readonly paths: ReadonlyMap<string, JellyBoundCall | null>
  readonly functions: ReadonlyMap<string, EngineNode | null>
  readonly key: (span: JellySourceSpan) => string
  readonly callable: (node: EngineNode) => EngineFunctionToken
  readonly escapeMarker: (token: EngineToken) => boolean
}

export interface OwnedEntrySource {
  readonly component: JellySourceSpan
  readonly activation: JellySourceSpan
  readonly site: JellySourceSpan
  readonly entry: JellySourceSpan
}

export interface OwnedEntryCandidate {
  entered: boolean
  reason?: string
}

export function plainArguments(
  call: JellyBoundCall | undefined | null,
): readonly EngineNode[] | undefined {
  const node = call?.path.node
  if (node?.type === 'CallExpression' && node.arguments?.every(({ type }) => type !== 'SpreadElement'))
    return node.arguments
}

export function callableParameters(node: EngineNode): boolean {
  return (
    !node.generator &&
    !!node.params &&
    node.params.every(({ type }) => type === 'Identifier' || type === 'ObjectPattern')
  )
}

/** Bind the two live operands of an owned callback. Provide a scope to model its delivery. */
export function bindOwnedEntry(
  engine: OwnedEntryEngine,
  source: OwnedEntrySource,
  scope: EngineToken | undefined,
  listeners: readonly [number, number],
  callback: (
    registration: JellyBoundCall,
    args: readonly EngineNode[],
    entry: EngineNode,
  ) => EngineNode | undefined,
  delivered: () => void,
): OwnedEntryCandidate {
  const { solver, paths, functions, key, callable, escapeMarker } = engine
  const global = solver.globalState
  const registration = paths.get(key(source.site))
  const definition = paths.get(key(source.component))
  const args = plainArguments(registration)
  const definitionArgs = plainArguments(definition)
  const activation = functions.get(key(source.activation))
  const entry = functions.get(key(source.entry))
  if (
    !registration ||
    !args ||
    !definition ||
    definitionArgs?.length !== 2 ||
    !activation ||
    !entry ||
    !callableParameters(entry) ||
    global.functionInfos.get(activation) !== global.getEnclosingFunctionOrModule(registration.path)
  ) {
    return { entered: false, reason: 'Could not bind the callback to its exact activation.' }
  }
  const operand = callback(registration, args, entry)
  const owner = definition.operation.expVar(definitionArgs[1], definition.path)
  const body = operand && registration.operation.expVar(operand, registration.path)
  if (!owner || !body)
    return { entered: false, reason: 'The authored callback operand was unavailable.' }
  const result: OwnedEntryCandidate = { entered: false }
  const target = callable(entry)
  const ownerToken = callable(activation)
  let ownerBound = false
  let bodyBound = false
  const enter = () => {
    if (!ownerBound || !bodyBound || result.entered || result.reason) return
    result.entered = true
    const { operation, path } = registration
    if (scope) {
      operation.callFunctionTokenBound(
        target,
        undefined,
        global.getEnclosingFunctionOrModule(path),
        [scope],
        undefined,
        false,
        path,
        { native: true },
      )
    }
    delivered()
  }
  solver.addForAllTokensConstraint(
    owner,
    listeners[0],
    { n: registration.path.node, t: ownerToken },
    (token) => {
      if (token === ownerToken) {
        ownerBound = true
        enter()
      } else if (!escapeMarker(token))
        result.reason ??= 'The activation had another callback candidate.'
    },
  )
  solver.addForAllTokensConstraint(
    body,
    listeners[1],
    { n: registration.path.node, t: target },
    (token) => {
      if (token === target) {
        bodyBound = true
        enter()
      } else if (!escapeMarker(token)) result.reason ??= 'The task had another callback candidate.'
    },
  )
  return result
}
