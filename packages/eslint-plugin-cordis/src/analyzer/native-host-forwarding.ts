import ts from 'typescript'
import { bindingsAreStable, unwrap } from './effects-reachability.js'
import { immutableDeclaration, staticMember, valueSymbol } from './lifecycle-value-flow.js'
import { nativeRange, NativeProvenance, type NativeSourceRange } from './native-provenance.js'

type HostHandler =
  ts.FunctionDeclaration | ts.FunctionExpression | ts.ArrowFunction | ts.MethodDeclaration

const assumptions = Object.freeze([
  'independently-selected-handler-and-authenticated-live-binding',
  'execution-signal-belongs-to-selected-caller',
  'ordinary-object-and-promise-semantics',
] as const)

export type NativeHostForwarding =
  | {
      readonly status: 'forwarded'
      readonly handler: NativeSourceRange
      readonly binding: NativeSourceRange
      readonly execution: NativeSourceRange
      readonly signal: NativeSourceRange
      readonly signalArgument: NativeSourceRange
      readonly invocation: NativeSourceRange
      readonly settlement: NativeSourceRange
      readonly consumption: 'returned' | 'awaited'
      readonly assumptions: typeof assumptions
    }
  | { readonly status: 'unknown'; readonly reason: string }

type Signal = { readonly kind: 'signal'; readonly capture: ts.Node }
type Invocation = {
  readonly kind: 'invocation'
  readonly call: ts.CallExpression
  readonly signal: Signal
  readonly awaited?: ts.AwaitExpression
}
type Value = { readonly kind: 'input' | 'execution' | 'binding' } | Signal | Invocation

function lexicalRegion(declaration: ts.Node, source: ts.SourceFile) {
  for (let node = declaration.parent; node && node !== source; node = node.parent) {
    if (ts.isFunctionLike(node)) return node
  }
  return source
}

function oneSignal(name: ts.BindingName): ts.BindingElement | undefined {
  if (!ts.isObjectBindingPattern(name) || name.elements.length !== 1) return
  const [entry] = name.elements
  const property = entry.propertyName ?? entry.name
  if (
    (ts.isIdentifier(property) || ts.isStringLiteral(property)) &&
    property.text === 'signal' &&
    !entry.initializer &&
    !entry.dotDotDotToken &&
    ts.isIdentifier(entry.name)
  )
    return entry
}

/** Trace a selected host adapter, conditional on its caller and binding identities. */
export function inspectNativeHostForwarding(
  program: ts.Program,
  handler: HostHandler,
  binding: ts.Identifier,
): NativeHostForwarding {
  const unknown = (reason: string): NativeHostForwarding => ({ status: 'unknown', reason })
  const provenance = new NativeProvenance(program.getTypeChecker())
  const source = handler.getSourceFile()
  if (
    !source ||
    source.isDeclarationFile ||
    program.getSourceFile(source.fileName) !== source ||
    binding.getSourceFile() !== source
  )
    return unknown('The selected handler and binding must belong to one compiler source.')
  if (
    !handler.body ||
    ('asteriskToken' in handler && handler.asteriskToken) ||
    handler.parameters.length !== 2 ||
    handler.parameters.some(({ initializer, dotDotDotToken }) => initializer || dotDotDotToken)
  )
    return unknown('The selected handler must be an ordinary two-argument function.')

  const [input, execution] = handler.parameters
  const exactBinding = valueSymbol(binding, provenance)
  const origin = exactBinding?.valueDeclaration
  const region = origin && lexicalRegion(origin, source)
  if (
    !exactBinding ||
    !origin ||
    origin.getSourceFile() !== source ||
    region === handler ||
    (!immutableDeclaration(origin) && !ts.isParameter(origin)) ||
    !region ||
    !bindingsAreStable(region, new Set([exactBinding]), provenance)
  )
    return unknown('The selected host binding has no stable captured declaration.')

  const values = new Map<ts.Symbol, Value>([[exactBinding, { kind: 'binding' }]])
  function bind(name: ts.BindingName, value: Value): boolean {
    if (ts.isIdentifier(name)) {
      const symbol = provenance.symbol(name)
      if (!symbol || values.has(symbol)) return false
      values.set(symbol, value)
      return true
    }
    const entry = value.kind === 'execution' && oneSignal(name)
    return !!entry && bind(entry.name, { kind: 'signal', capture: entry })
  }
  if (
    !ts.isIdentifier(input.name) ||
    !bind(input.name, { kind: 'input' }) ||
    !bind(execution.name, { kind: 'execution' })
  )
    return unknown('The handler does not expose the input and execution signal as distinct bindings.')

  const invocations = new Set<ts.CallExpression>()
  const isAsync = ts.getModifiers(handler)?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword)
  function inspect(expression: ts.Expression): Value | undefined {
    const node = unwrap(expression)
    if (ts.isIdentifier(node)) {
      const symbol = valueSymbol(node, provenance)
      return symbol && values.get(symbol)
    }
    if (ts.isAwaitExpression(node) && isAsync) {
      const awaited = inspect(node.expression)
      if (awaited?.kind === 'invocation' && !awaited.awaited) return { ...awaited, awaited: node }
      return
    }
    const field = staticMember(node)
    if (field?.key === 'signal' && inspect(field.base)?.kind === 'execution')
      return { kind: 'signal', capture: node }
    if (
      !ts.isCallExpression(node) ||
      ts.isOptionalChain(node) ||
      node.arguments.length !== 2 ||
      node.arguments.some(ts.isSpreadElement)
    )
      return
    const member = staticMember(node.expression)
    if (
      member?.key !== 'invoke' ||
      inspect(member.base)?.kind !== 'binding' ||
      inspect(node.arguments[0])?.kind !== 'input'
    )
      return
    const signal = inspect(node.arguments[1])
    if (signal?.kind !== 'signal') return
    invocations.add(node)
    return { kind: 'invocation', call: node, signal }
  }
  const body = handler.body
  let returned: ts.Expression
  let terminal: ts.Node
  if (ts.isBlock(body)) {
    const last = body.statements.at(-1)
    if (!last || !ts.isReturnStatement(last) || !last.expression || body.statements.length > 64)
      return unknown('The handler does not have one bounded, direct returned settlement.')
    for (const statement of body.statements.slice(0, -1)) {
      if (!ts.isVariableStatement(statement))
        return unknown('The handler has work outside its direct returned settlement.')
      for (const declaration of statement.declarationList.declarations) {
        const value =
          immutableDeclaration(declaration) &&
          declaration.initializer &&
          inspect(declaration.initializer)
        if (!value || !bind(declaration.name, value))
          return unknown('The handler has an unresolved alias, signal, or invocation.')
      }
    }
    returned = last.expression
    terminal = last
  } else {
    returned = terminal = body
  }
  const result = inspect(returned)
  if (result?.kind !== 'invocation' || invocations.size !== 1)
    return unknown('The handler does not return exactly one invocation with the same execution signal.')

  const at = (node: ts.Node) => nativeRange(source, node)
  return {
    status: 'forwarded',
    handler: at(handler),
    binding: at(origin),
    execution: at(execution),
    signal: at(result.signal.capture),
    signalArgument: at(result.call.arguments[1]),
    invocation: at(result.call),
    settlement: at(result.awaited ?? terminal),
    consumption: result.awaited ? 'awaited' : 'returned',
    assumptions,
  }
}
