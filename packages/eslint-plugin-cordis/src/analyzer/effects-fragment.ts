import { DEFAULT_ACTIVATION_EFFECT_LIMIT } from 'cordis-safe'
import ts from 'typescript'
import {
  certificateValue,
  opaqueValue,
  type CertificateValue,
  type EffectCertificateRecorder,
} from './effects-certificate.js'
import { constInitializer, type NativeProvenance } from './native-provenance.js'

import {
  emptyWord,
  unknownWord,
  type StructuralStep,
  type StructuralWord,
} from './effects-structural.js'
import { immediateNodes } from './effects-reachability.js'
import {
  comparePrimitives,
  literalPrimitive,
  type KnownPrimitive,
  type Primitive,
} from './effects-primitives.js'
import {
  joinEffects,
  noEffects,
  prefixEffects,
  sequenceEffects,
  type EffectExits,
  type EffectSummary,
} from './effects-summary.js'

export type Callback =
  ts.ArrowFunction | ts.FunctionExpression | ts.FunctionDeclaration | ts.MethodDeclaration

export type ProtocolRegistration =
  'callback' | 'cataloged' | 'multicast' | 'projected' | 'priority' | 'multiset' | 'executable'
export type ProtocolSignature = 'callback' | 'cataloged' | 'multicast' | 'data' | 'executable'

export interface ProtocolShape {
  readonly registrations: ReadonlyMap<string, ProtocolRegistration>
  readonly operations: ReadonlySet<string>
  readonly published: ReadonlySet<string>
  readonly observations: ReadonlySet<string>
  readonly catalogWriters: ReadonlySet<ts.CallExpression>
  readonly projection?: {
    readonly invocationMembers: ReadonlySet<string>
    readonly invocationRegistrations: ReadonlyMap<string, ProtocolRegistration>
    readonly hostMembers: ReadonlySet<string>
  }
}

type RegistrationShape = 'registry' | 'event' | ProtocolShape
type ReferenceShape = RegistrationShape | 'component' | 'operational'

interface Syntax {
  readonly provenance: NativeProvenance
  unwrap(expression: ts.Expression): ts.Expression
  reference(expression: ts.Expression): ReferenceShape | undefined
  singleton(expression: ts.Expression): ts.CallExpression | undefined
  method(call: ts.CallExpression): string | undefined
  protocolRegistration(call: ts.CallExpression): ProtocolSignature | undefined
}

export interface CallbackProof {
  readonly complete: boolean
  readonly obstruction?: { readonly node: ts.Node; readonly reason: string }
}

export interface ActivationProof extends CallbackProof {
  readonly synchronous: boolean
  readonly effectUpperBound?: number
  readonly effectLimit?: number
  readonly structural?: StructuralWord
  readonly handlers: ReadonlyMap<Callback, CallbackProof>
  readonly orderedHandlers: ReadonlyMap<Callback, DeferredCallback>
  readonly timerHandlers: ReadonlyMap<Callback, CallbackProof & DeferredCallback>
  readonly startup: readonly StartupCallback[]
  readonly providers: ReadonlyMap<Callback, ProviderProof>
}

interface DeferredCallback {
  readonly node: Callback
  readonly authority: ReadonlySet<ts.Symbol>
}

interface StartupCallback extends DeferredCallback {
  readonly projection: boolean
  readonly release: boolean
  readonly site: ts.CallExpression
}

interface ProviderProof extends CallbackProof, DeferredCallback {
  readonly scoped: boolean
}

type Data = 'undefined' | 'scalar' | 'string' | 'number' | 'plain' | 'tuple'
type Environment = ReadonlyMap<ts.Symbol, Value>

interface LexicalFrame {
  readonly body: ts.ConciseBody
  readonly parent: LexicalFrame | undefined
  readonly initialized: Map<ts.Symbol, Value>
}

interface DataValue {
  readonly kind: 'data'
  readonly shape: Data
  readonly primitive?: KnownPrimitive
  readonly allocationOwner?: object
  readonly json: boolean
  readonly safePriority?: boolean
  readonly nonemptyString?: boolean
  readonly properties?: ReadonlyMap<string, DataValue>
}

type Value =
  | DataValue
  | { readonly kind: 'opaque' }
  | {
      readonly kind: 'reference'
      readonly shape: ReferenceShape
      readonly identity?: ts.CallExpression
    }
  | { readonly kind: 'startup-driver'; readonly callbacks: ReadonlyMap<string, Closure> }
  | {
      readonly kind: 'operation-table'
      readonly callbacks: ReadonlyMap<string, Closure>
      readonly properties: ReadonlyMap<string, DataValue>
    }
  | { readonly kind: 'scope'; readonly owner: object }
  | {
      readonly kind: 'registration'
      readonly shape: RegistrationShape
      readonly owner: object
      readonly optional: boolean
    }
  | {
      readonly kind: 'method'
      readonly name: string
      readonly target: Extract<Value, { kind: 'scope' | 'registration' }>
    }
  | {
      readonly kind: 'callback'
      readonly node: Callback
      readonly environment: Environment
      readonly frame?: LexicalFrame
      readonly scoped?: true
    }

type Closure = Extract<Value, { kind: 'callback' }>

const data = (shape: Data, allocationOwner?: object): DataValue => ({
  kind: 'data',
  shape,
  allocationOwner,
  json: shape === 'string' || shape === 'scalar',
  ...(shape === 'undefined' && { primitive: { value: undefined } }),
})

function primitiveData(value: Primitive): DataValue {
  if (value === undefined) return data('undefined')
  if (typeof value === 'string') {
    return { ...data('string'), primitive: { value }, nonemptyString: value.length > 0 }
  }
  if (typeof value === 'number') {
    return {
      ...data('number'),
      primitive: { value },
      json: Number.isFinite(value),
      safePriority: Number.isSafeInteger(value) && value >= 0,
    }
  }
  return { ...data('scalar'), primitive: { value } }
}

function knownPrimitive(value: Value): KnownPrimitive | undefined {
  return value.kind === 'data' ? value.primitive : undefined
}

function knownTruth(value: Value): boolean | undefined {
  const primitive = knownPrimitive(value)
  if (primitive) return !!primitive.value
}

function within(node: ts.Node, ancestor: ts.Node | undefined): boolean {
  for (let current: ts.Node | undefined = node; current; current = current.parent) {
    if (current === ancestor) return true
  }
  return false
}

const activationFields = new Set([
  'implement',
  'use',
  'optional',
  'has',
  'provide',
  'provideAsync',
  'spawn',
  'acquire',
  'start',
  'timeout',
  'interval',
])
const handlerFields = new Set(['use', 'dispatch', 'emit', 'acquire'])
const opaque: Value = { kind: 'opaque' }

class Unsupported extends Error {
  constructor(
    readonly node: ts.Node,
    message: string,
  ) {
    super(message)
  }
}

function priorityInput(value: Value | undefined): boolean {
  if (value?.kind !== 'data' || !value.properties) return false
  const payload = value.properties.get('value')
  const priority = value.properties.get('priority')
  return (
    !!payload?.json &&
    (!priority || priority.shape === 'undefined' || !!priority.safePriority) &&
    [...value.properties.keys()].every((key) => key === 'value' || key === 'priority')
  )
}

function executableOrderInput(value: Value | undefined): boolean {
  if (value?.kind !== 'data' || !value.properties) return false
  const key = value.properties.get('key')
  const priority = value.properties.get('priority')
  return (
    !!key?.nonemptyString &&
    (!priority || priority.shape === 'undefined' || !!priority.safePriority) &&
    [...value.properties.keys()].every((name) => name === 'key' || name === 'priority')
  )
}

// Arrays get tuple shape only when no descendant is a plain object or undefined.
function tupleKey(value: Value): boolean {
  return value.kind === 'data' && value.json && value.shape !== 'plain'
}

function capturedAuthorities(closure: Closure, previous?: ReadonlySet<ts.Symbol>): Set<ts.Symbol> {
  const result = new Set(previous)
  function add(environment: Environment): void {
    for (const [symbol, value] of environment) {
      if (value.kind === 'scope' || value.kind === 'registration' || value.kind === 'method') {
        result.add(symbol)
      }
    }
  }
  add(closure.environment)
  for (let frame = closure.frame; frame; frame = frame.parent) add(frame.initialized)
  return result
}

function outside(node: ts.Node, reason: string): never {
  throw new Unsupported(node, reason)
}

function propertyName(node: ts.PropertyName | ts.BindingName): string | undefined {
  if (ts.isIdentifier(node) || ts.isStringLiteral(node) || ts.isNumericLiteral(node)) return node.text
}

function runtimeParameters(callback: Callback): readonly ts.ParameterDeclaration[] {
  const [first] = callback.parameters
  return first && ts.isIdentifier(first.name) && first.name.text === 'this'
    ? callback.parameters.slice(1)
    : callback.parameters
}

function explicitAsync(callback: Callback): boolean {
  return !!ts.getModifiers(callback)?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword)
}

function generator(callback: Callback): boolean {
  return 'asteriskToken' in callback && !!callback.asteriskToken
}

/** Follow immutable bindings to a particular function value. Type shape cannot prove identity. */
function immutableCallback(
  input: ts.Expression | undefined,
  syntax: Syntax,
  seen = new Set<ts.Symbol>(),
): Callback | undefined {
  if (!input) return
  const expression = syntax.unwrap(input)
  if (ts.isArrowFunction(expression) || ts.isFunctionExpression(expression)) return expression
  if (!ts.isIdentifier(expression)) return
  const symbol = syntax.provenance.symbol(expression)
  if (!symbol || seen.has(symbol) || seen.size >= 128) return
  seen.add(symbol)
  return immutableCallback(constInitializer(symbol), syntax, seen)
}

function undefinedValue(expression: ts.Expression, syntax: Syntax): boolean {
  const value = syntax.unwrap(expression)
  if (ts.isVoidExpression(value)) return true
  if (!ts.isIdentifier(value) || value.text !== 'undefined') return false
  const symbol = syntax.provenance.symbol(value)
  return !!symbol && !symbol.valueDeclaration
}

function synchronousReturn(callback: Callback, syntax: Syntax): boolean {
  if (explicitAsync(callback) || generator(callback) || !callback.body) return false
  if (!ts.isBlock(callback.body)) return undefinedValue(callback.body, syntax)
  let known = true
  immediateNodes(callback.body, (node) => {
    if (
      ts.isAwaitExpression(node) ||
      (ts.isReturnStatement(node) && node.expression && !undefinedValue(node.expression, syntax))
    ) {
      known = false
    }
  })
  return known
}

function declaredLimit(input: ts.Expression, syntax: Syntax): number | undefined {
  const object = syntax.unwrap(input)
  if (!ts.isObjectLiteralExpression(object)) return
  let limit = DEFAULT_ACTIVATION_EFFECT_LIMIT
  for (const item of object.properties) {
    if (!ts.isPropertyAssignment(item) && !ts.isShorthandPropertyAssignment(item)) return
    const name = propertyName(item.name)
    if (!name || name === '__proto__') return
    if (name === 'maxEffects') {
      if (!ts.isPropertyAssignment(item)) return
      const value = syntax.unwrap(item.initializer)
      if (!ts.isNumericLiteral(value)) return
      limit = Number(value.text)
      if (!Number.isSafeInteger(limit) || limit < 0) return
    }
  }
  return limit
}

function same(left: Value, right: Value): boolean {
  if (left.kind === 'reference' && right.kind === 'reference' && left.identity) {
    return left.identity === right.identity
  }
  if (left.kind === 'data' && right.kind === 'data') {
    return (
      left.shape === right.shape &&
      (left.primitive
        ? !!right.primitive && Object.is(left.primitive.value, right.primitive.value)
        : !right.primitive) &&
      left.allocationOwner === right.allocationOwner &&
      left.json === right.json &&
      left.safePriority === right.safePriority &&
      left.nonemptyString === right.nonemptyString &&
      left.properties === right.properties
    )
  }
  if (left.kind === 'opaque' && right.kind === 'opaque') return true
  return left === right
}

/**
 * A syntax-directed proof over abstract values. No application functions are called, no
 * selectors are evaluated, and both branch arms are checked. The count is an upper bound.
 */
class Fragment {
  readonly handlers: Closure[] = []
  readonly orderedHandlers: Closure[] = []
  readonly timerHandlers: Closure[] = []
  readonly providers: Closure[] = []
  readonly startup: StartupCallback[] = []
  readonly #syntax: Syntax
  readonly #owner = {}
  readonly #activation: boolean
  readonly #active = new Set<Callback>()
  readonly #resolving = new Set<ts.Symbol>()
  readonly #checkedCleanups = new Set<ts.Symbol>()
  #fuel = 4096
  #effects = noEffects
  #frame: LexicalFrame | undefined

  constructor(
    syntax: Syntax,
    activation: boolean,
    readonly certificate?: EffectCertificateRecorder,
  ) {
    this.#syntax = syntax
    this.#activation = activation
  }

  check(closure: Closure, scopeIndex: number | undefined): CallbackProof {
    const args = runtimeParameters(closure.node).map((_, index): Value =>
      index === scopeIndex ? { kind: 'scope', owner: this.#owner } : opaque,
    )
    try {
      const result = this.#body(closure, args, !this.#activation)
      if (result.kind !== 'data' || (this.#activation && result.shape !== 'undefined')) {
        outside(closure.node, 'The callback result is outside the closed data and return fragment.')
      }
      return { complete: true }
    } catch (error) {
      if (!(error instanceof Unsupported)) throw error
      return { complete: false, obstruction: { node: error.node, reason: error.message } }
    }
  }

  get effects(): EffectSummary {
    return this.#effects
  }

  #appendEffects(effect: EffectSummary): void {
    this.#effects = sequenceEffects(this.#effects, effect)
  }

  #capture<T>(operation: () => T): { value: T; effects: EffectSummary } {
    const outer = this.#effects
    this.#effects = noEffects
    try {
      const value = operation()
      return { value, effects: this.#effects }
    } finally {
      this.#effects = outer
    }
  }

  #charge(structural: StructuralWord = emptyWord): void {
    this.#appendEffects({ upperBound: 1, structural })
  }

  #structuralEffect(
    op: StructuralStep['op'],
    site: ts.Node,
    reference: Extract<Value, { kind: 'reference' }>,
  ): void {
    this.#charge(
      reference.identity
        ? { kind: 'word', steps: [{ op, identity: reference.identity, site }] }
        : unknownWord(site, 'The structural effect needs a singleton constructor identity.'),
    )
  }

  #work(node: ts.Node): void {
    if (--this.#fuel < 0) outside(node, 'The static callback traversal limit was reached.')
  }

  #closure(node: Callback, environment: Environment): Closure {
    const value: Closure = {
      kind: 'callback',
      node,
      environment: new Map(environment),
      frame: this.#frame,
    }
    this.certificate?.capture(value, this.#frame, node)
    return value
  }

  #certificateValue(value: Value): CertificateValue {
    if (value.kind === 'callback') return this.certificate!.closureValue(value)
    const primitive = knownPrimitive(value)
    return primitive ? certificateValue(primitive.value) : opaqueValue
  }

  #body(closure: Closure, args: readonly Value[], allowAsync = false, call?: ts.CallExpression): Value {
    const { node } = closure
    this.#work(node)
    if (
      !node.body ||
      generator(node) ||
      (!allowAsync && explicitAsync(node)) ||
      this.#active.has(node) ||
      this.#active.size >= 24
    ) {
      outside(node, 'The callback or helper has no supported acyclic body.')
    }
    const environment = new Map(closure.environment)
    const caller = this.#frame
    const frame = { body: node.body, parent: closure.frame, initialized: new Map<ts.Symbol, Value>() }
    this.#frame = frame
    this.certificate?.enter(frame, call ?? node, call && closure)
    this.#active.add(node)
    try {
      for (const [index, parameter] of runtimeParameters(node).entries()) {
        if (parameter.dotDotDotToken || parameter.initializer) {
          outside(parameter, 'Rest and default parameters are outside the proof fragment.')
        }
        this.#bind(parameter.name, args[index] ?? data('undefined'), environment)
      }
      if (!ts.isBlock(node.body)) return this.#expression(node.body, environment)
      const returns: Value[] = []
      const flow = this.#statements(node.body.statements, environment, returns)
      if (flow.continuing) returns.push(data('undefined'))
      const effects = joinEffects(flow.continuing, flow.returning, node)
      if (!effects) outside(node, 'No supported normal completion path.')
      this.#appendEffects(effects)
      const [first, ...rest] = returns
      if (rest.every((value) => same(first, value))) return first
      if (returns.every((value) => value.kind === 'data')) return data('plain', this.#owner)
      return outside(node, 'Helper return paths do not have a common supported value.')
    } finally {
      this.certificate?.leave(frame, node)
      this.#active.delete(node)
      this.#frame = caller
    }
  }

  #member(value: Value, name: string, node: ts.Node): Value {
    const property = value.kind === 'data' && value.properties?.get(name)
    if (property) return property
    if (value.kind === 'scope' || value.kind === 'registration') {
      if (value.owner !== this.#owner)
        outside(node, 'This callback would use authority from a different scope.')
      const known =
        value.kind === 'registration'
          ? typeof value.shape === 'object'
            ? value.shape.registrations.has(name)
            : name === (value.shape === 'event' ? 'on' : 'register')
          : (this.#activation ? activationFields : handlerFields).has(name)
      if (known) return { kind: 'method', name, target: value }
    }
    return outside(
      node,
      'Property reads require an inspectable own data field or a genuine scope facade.',
    )
  }

  #bind(name: ts.BindingName, value: Value, environment: Map<ts.Symbol, Value>): void {
    if (ts.isIdentifier(name)) {
      const symbol = this.#syntax.provenance.symbol(name)
      if (!symbol) outside(name, 'The analyzer could not resolve a lexical binding.')
      environment.set(symbol, value)
      this.#frame?.initialized.set(symbol, value)
      if (this.certificate) this.certificate.initialize(symbol, this.#certificateValue(value), name)
      return
    }
    if (!ts.isObjectBindingPattern(name))
      outside(name, 'Array destructuring is outside the proof fragment.')
    for (const entry of name.elements) {
      const property = propertyName(entry.propertyName ?? entry.name)
      if (
        !property ||
        entry.initializer ||
        entry.dotDotDotToken ||
        (value.kind === 'registration' && value.optional)
      ) {
        outside(entry, 'Destructuring requires known own data fields or direct scope methods.')
      }
      this.#bind(entry.name, this.#member(value, property, entry), environment)
    }
  }

  #statements(
    statements: readonly ts.Statement[],
    environment: Map<ts.Symbol, Value>,
    returns: Value[],
  ): EffectExits {
    let continuing: EffectSummary | undefined = noEffects
    let returning: EffectSummary | undefined
    for (const statement of statements) {
      if (!continuing) break
      const flow = prefixEffects(continuing, this.#statement(statement, environment, returns))
      returning = joinEffects(returning, flow.returning, statement)
      continuing = flow.continuing
    }
    return { continuing, returning }
  }

  #statement(node: ts.Statement, environment: Map<ts.Symbol, Value>, returns: Value[]): EffectExits {
    this.#work(node)
    if (ts.isBlock(node)) return this.#statements(node.statements, new Map(environment), returns)
    if (ts.isFunctionDeclaration(node) && this.#localFunctionBody(node))
      return { continuing: noEffects }
    if (ts.isEmptyStatement(node) || ts.isTypeAliasDeclaration(node) || ts.isInterfaceDeclaration(node))
      return { continuing: noEffects }
    if (ts.isExpressionStatement(node)) {
      const { effects } = this.#capture(() => this.#expression(node.expression, environment))
      return { continuing: effects }
    }
    if (ts.isReturnStatement(node)) {
      const expression = node.expression
      const { value, effects } = this.#capture(() =>
        expression ? this.#expression(expression, environment) : data('undefined'),
      )
      returns.push(value)
      return { returning: effects }
    }
    if (ts.isIfStatement(node)) {
      const { value, effects } = this.#capture(() => this.#expression(node.expression, environment))
      const truth = knownTruth(value)
      this.certificate?.guard(node.expression, truth)
      if (truth !== undefined) {
        const branch = truth ? node.thenStatement : node.elseStatement
        return prefixEffects(
          effects,
          branch ? this.#statement(branch, new Map(environment), returns) : { continuing: noEffects },
        )
      }
      const left = this.#statement(node.thenStatement, new Map(environment), returns)
      const right = node.elseStatement
        ? this.#statement(node.elseStatement, new Map(environment), returns)
        : { continuing: noEffects }
      return prefixEffects(effects, {
        continuing: joinEffects(left.continuing, right.continuing, node),
        returning: joinEffects(left.returning, right.returning, node),
      })
    }
    if (
      ts.isVariableStatement(node) &&
      (node.declarationList.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const
    ) {
      const { effects } = this.#capture(() => {
        for (const declaration of node.declarationList.declarations) {
          if (!declaration.initializer)
            outside(declaration, 'A local constant must have an initializer.')
          this.#bind(
            declaration.name,
            this.#expression(declaration.initializer, environment),
            environment,
          )
        }
      })
      return { continuing: effects }
    }
    return outside(node, 'This statement is outside the closed callback fragment.')
  }

  #valueSymbol(node: ts.Identifier): ts.Symbol | undefined {
    const { checker } = this.#syntax.provenance
    const parent = node.parent
    const binding =
      ts.isShorthandPropertyAssignment(parent) && parent.name === node
        ? checker.getShorthandAssignmentValueSymbol(parent)
        : this.#syntax.provenance.symbol(node)
    return binding && binding.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(binding) : binding
  }

  #evaluateIdentifier(node: ts.Identifier, environment: Environment): Value {
    const symbol = this.#valueSymbol(node)
    const declaration = symbol?.valueDeclaration
    let local = symbol && environment.get(symbol)
    for (let frame = this.#frame; symbol && !local && frame; frame = frame.parent) {
      local = frame.initialized.get(symbol)
      if (!local && declaration && within(declaration, frame.body)) {
        outside(node, 'The lexical constant has not been initialized in this defining invocation.')
      }
    }
    if (local) {
      const authority = local.kind === 'method' ? local.target : local
      if (
        (authority.kind === 'scope' || authority.kind === 'registration') &&
        authority.owner !== this.#owner
      ) {
        outside(node, 'This callback would capture authority from a different scope.')
      }
      if (local.kind === 'data' && local.allocationOwner && local.allocationOwner !== this.#owner) {
        outside(node, 'Mutable data allocated by a different callback needs separate evidence.')
      }
      if (this.certificate && symbol) {
        let owner = this.#frame
        while (owner && owner.initialized.get(symbol) !== local) owner = owner.parent
        this.certificate.read(symbol, owner, this.#certificateValue(local), node)
      }
      return local
    }
    if (undefinedValue(node, this.#syntax)) return data('undefined')
    const initial = constInitializer(symbol)
    if (!initial) return outside(node, 'External or mutable values require separate evidence.')
    const expression = this.#syntax.unwrap(initial)
    if (ts.isCallExpression(expression)) {
      const shape = this.#syntax.reference(expression)
      if (shape) return { kind: 'reference', shape, identity: this.#syntax.singleton(node) }
    }
    const callback = immutableCallback(expression, this.#syntax)
    if (callback) return { kind: 'callback', node: callback, environment: new Map() }
    // Module literals/aliases require their own initialized-module certificate.
    this.certificate?.reject()
    const literal = this.#literal(expression)
    if (literal) return literal
    if (
      symbol &&
      (ts.isIdentifier(expression) ||
        ts.isPropertyAccessExpression(expression) ||
        ts.isElementAccessExpression(expression)) &&
      !this.#resolving.has(symbol) &&
      this.#resolving.size < 128
    ) {
      this.#resolving.add(symbol)
      try {
        return this.#expression(expression, environment)
      } finally {
        this.#resolving.delete(symbol)
      }
    }
    return outside(node, 'The referenced constant is outside the closed data fragment.')
  }

  #literal(node: ts.Expression): DataValue | undefined {
    const literal = literalPrimitive(node)
    if (literal) return primitiveData(literal.value)
  }

  #plain(node: ts.Expression, environment: Environment): DataValue {
    const value = this.#expression(node, environment)
    if (value.kind !== 'data') outside(node, 'Only closed plain data may cross this boundary.')
    return value
  }

  #localFunctionBody(declaration: ts.FunctionDeclaration): ts.Block | undefined {
    const body = declaration.parent
    if (
      declaration.name &&
      declaration.body &&
      !generator(declaration) &&
      ts.isBlock(body) &&
      [...this.#active].some((callback) => callback.body === body)
    ) {
      return body
    }
  }

  #cleanupRead(node: ts.Identifier, releaseProperty: ts.Node): boolean {
    let value: ts.Expression = node
    while (ts.isExpression(value.parent) && this.#syntax.unwrap(value.parent) === node) {
      value = value.parent
    }
    const parent = value.parent
    return (
      (ts.isCallExpression(parent) && parent.expression === value) ||
      (parent === releaseProperty &&
        ((ts.isPropertyAssignment(parent) && parent.initializer === value) ||
          (ts.isShorthandPropertyAssignment(parent) && parent.name === value)))
    )
  }

  #localCleanup(input: ts.Expression, environment: Environment): Closure | undefined {
    const expression = this.#syntax.unwrap(input)
    if (!ts.isIdentifier(expression)) return
    const symbol = this.#valueSymbol(expression)
    const declaration = symbol?.valueDeclaration
    if (!declaration || !ts.isFunctionDeclaration(declaration)) return
    const body = this.#localFunctionBody(declaration)
    if (!body || symbol.declarations?.length !== 1) {
      return outside(
        expression,
        'A named cleanup must resolve to one function in the current callback.',
      )
    }
    if (!this.#checkedCleanups.has(symbol)) {
      const pending: ts.Node[] = [body]
      while (pending.length) {
        const node = pending.pop()!
        this.#work(node)
        if (ts.isTypeNode(node)) continue
        if (ts.isWithStatement(node) || (ts.isCallExpression(node) && this.#directEval(node))) {
          outside(node, 'Dynamic lexical access can change a named cleanup binding.')
        }
        if (
          ts.isIdentifier(node) &&
          node !== declaration.name &&
          this.#valueSymbol(node) === symbol &&
          !this.#cleanupRead(node, input.parent)
        ) {
          outside(node, 'A named cleanup binding may only be called or passed directly as release.')
        }
        ts.forEachChild(node, (child) => {
          pending.push(child)
        })
      }
      this.#checkedCleanups.add(symbol)
    }
    return this.#closure(declaration, environment)
  }

  #directEval(call: ts.CallExpression): boolean {
    const target = this.#syntax.unwrap(call.expression)
    return ts.isIdentifier(target) && target.text === 'eval'
  }

  #effectStartup(
    node: ts.CallExpression,
    driver: Extract<Value, { kind: 'startup-driver' }>,
    provision: boolean,
  ): Value {
    const projection = driver.callbacks.get('operations')
    if (provision && (!projection || explicitAsync(projection.node) || generator(projection.node))) {
      outside(node, 'An async provision needs an inspectable synchronous operations projection.')
    }
    for (const [name, callback] of driver.callbacks) {
      if (name === 'operations' && !provision) continue
      const authority = new Set<ts.Symbol>()
      for (const [symbol, value] of callback.environment) {
        if (value.kind === 'scope' || value.kind === 'registration' || value.kind === 'method') {
          authority.add(symbol)
        }
      }
      this.startup.push({
        node: callback.node,
        authority,
        projection: name === 'operations',
        release: name === 'release',
        site: node,
      })
    }
    return data('undefined')
  }

  #expression(input: ts.Expression, environment: Environment): Value {
    const node = this.#syntax.unwrap(input)
    this.#work(node)
    if (this.#activation && ts.isOptionalChain(node)) {
      this.certificate?.reject()
      this.#appendEffects({
        upperBound: 0,
        structural: unknownWord(node, 'Optional chaining can skip structural effects.'),
      })
    }
    const literal = this.#literal(node)
    if (literal) return literal
    if (ts.isIdentifier(node)) return this.#evaluateIdentifier(node, environment)
    if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) {
      return this.#closure(node, environment)
    }
    if (ts.isVoidExpression(node)) {
      this.#expression(node.expression, environment)
      return data('undefined')
    }
    if (ts.isTypeOfExpression(node)) {
      const value = knownPrimitive(this.#expression(node.expression, environment))
      return value ? primitiveData(typeof value.value) : data('string')
    }
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken) {
      const truth = knownTruth(this.#expression(node.operand, environment))
      return truth === undefined ? data('scalar') : primitiveData(!truth)
    }
    if (ts.isConditionalExpression(node)) {
      const truth = knownTruth(this.#expression(node.condition, environment))
      this.certificate?.guard(node.condition, truth)
      if (truth !== undefined)
        return this.#expression(truth ? node.whenTrue : node.whenFalse, environment)
      const left = this.#capture(() => this.#expression(node.whenTrue, environment))
      const right = this.#capture(() => this.#expression(node.whenFalse, environment))
      this.#appendEffects(joinEffects(left.effects, right.effects, node)!)
      return same(left.value, right.value) ? left.value : opaque
    }
    if (ts.isBinaryExpression(node)) {
      const operator = node.operatorToken.kind
      if (
        operator === ts.SyntaxKind.AmpersandAmpersandToken ||
        operator === ts.SyntaxKind.BarBarToken ||
        operator === ts.SyntaxKind.QuestionQuestionToken
      ) {
        const left = this.#expression(node.left, environment)
        const primitive = knownPrimitive(left)
        const takeRight =
          primitive &&
          (operator === ts.SyntaxKind.QuestionQuestionToken
            ? primitive.value === null || primitive.value === undefined
            : !!primitive.value === (operator === ts.SyntaxKind.AmpersandAmpersandToken))
        this.certificate?.guard(
          node.left,
          primitive &&
            (operator === ts.SyntaxKind.QuestionQuestionToken
              ? primitive.value === null || primitive.value === undefined
              : !!primitive.value),
          operator === ts.SyntaxKind.QuestionQuestionToken ? 'nullish' : 'truth',
        )
        if (takeRight !== undefined) return takeRight ? this.#expression(node.right, environment) : left
        const right = this.#capture(() => this.#expression(node.right, environment))
        this.#appendEffects(joinEffects(noEffects, right.effects, node)!)
        return same(left, right.value) ? left : opaque
      }
      const strict =
        operator === ts.SyntaxKind.EqualsEqualsEqualsToken ||
        operator === ts.SyntaxKind.ExclamationEqualsEqualsToken
      if (
        !strict &&
        operator !== ts.SyntaxKind.PlusToken &&
        operator !== ts.SyntaxKind.LessThanToken &&
        operator !== ts.SyntaxKind.LessThanEqualsToken &&
        operator !== ts.SyntaxKind.GreaterThanToken &&
        operator !== ts.SyntaxKind.GreaterThanEqualsToken
      )
        return outside(node, 'This operator would require an unsupported value conversion.')
      const left = this.#expression(node.left, environment)
      const right = this.#expression(node.right, environment)
      const a = knownPrimitive(left)
      const b = knownPrimitive(right)
      if (a && b) {
        const compared = comparePrimitives(operator, a.value, b.value)
        if (compared !== undefined) return primitiveData(compared)
      }
      if (strict) return data('scalar')
      if (operator === ts.SyntaxKind.PlusToken && left.kind === 'data' && right.kind === 'data') {
        if (left.shape === 'string' && right.shape === 'string') return data('string')
        if (left.shape === 'number' && right.shape === 'number') return data('number')
      }
      return outside(node, 'This operator would require an unsupported value conversion.')
    }
    if (ts.isArrayLiteralExpression(node)) {
      const elements = node.elements.map((element) => this.#plain(element, environment))
      const tuple = elements.every(
        (element) => element.shape !== 'plain' && element.shape !== 'undefined',
      )
      return {
        ...data(tuple ? 'tuple' : 'plain', this.#owner),
        json: elements.every((element) => element.json),
      }
    }
    if (ts.isObjectLiteralExpression(node)) {
      const names = node.properties.map((item) => item.name && propertyName(item.name))
      const possibleDriver =
        names.includes('acquire') &&
        names.includes('release') &&
        names.every((name) => name === 'acquire' || name === 'release' || name === 'operations') &&
        new Set(names).size === names.length
      const properties = new Map<string, DataValue>()
      const callbacks = new Map<string, Closure>()
      for (const property of node.properties) {
        const name = property.name && propertyName(property.name)
        if (name === undefined || name === '__proto__') {
          outside(property, 'Objects in this fragment need own data or method names.')
        }
        const initial = ts.isPropertyAssignment(property)
          ? property.initializer
          : ts.isShorthandPropertyAssignment(property) && !property.objectAssignmentInitializer
            ? property.name
            : undefined
        const value = ts.isMethodDeclaration(property)
          ? this.#closure(property, environment)
          : initial &&
            ((possibleDriver && name === 'release' && this.#localCleanup(initial, environment)) ||
              this.#expression(initial, environment))
        if (value?.kind === 'data') {
          properties.set(name, value)
          callbacks.delete(name)
        } else if (value?.kind === 'callback') {
          callbacks.set(name, value)
          properties.delete(name)
        } else outside(property, 'Objects in this fragment contain only plain data or closed methods.')
      }
      if (callbacks.size) {
        const kind =
          possibleDriver &&
          callbacks.size === names.length &&
          [...callbacks.values()].every((callback) => !callback.scoped)
            ? 'startup-driver'
            : 'operation-table'
        return kind === 'startup-driver' ? { kind, callbacks } : { kind, callbacks, properties }
      }
      return {
        ...data('plain', this.#owner),
        json: [...properties.values()].every((value) => value.json),
        properties,
      }
    }
    if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
      const shape = this.#syntax.reference(node)
      if (shape) return { kind: 'reference', shape, identity: this.#syntax.singleton(node) }
      if (ts.isPropertyAccessExpression(node)) {
        return this.#member(this.#expression(node.expression, environment), node.name.text, node)
      }
    }
    if (ts.isCallExpression(node)) {
      const target = this.#expression(node.expression, environment)
      const args = node.arguments.map((argument) => this.#expression(argument, environment))
      if (target.kind === 'callback' && !target.scoped) return this.#body(target, args, false, node)
      if (target.kind === 'method') return this.#call(node, target, args)
    }
    return outside(node, 'This expression requires separate interprocedural or effect evidence.')
  }

  #call(
    node: ts.CallExpression,
    method: Extract<Value, { kind: 'method' }>,
    args: readonly Value[],
  ): Value {
    const protocol =
      method.target.kind === 'registration' && typeof method.target.shape === 'object'
        ? method.target.shape
        : undefined
    const registration = protocol?.registrations.get(method.name)
    const contributesData = registration === 'priority' || registration === 'multiset'
    const expected = contributesData ? 'data' : registration === 'projected' ? 'callback' : registration
    const managed = protocol
      ? expected !== undefined && this.#syntax.protocolRegistration(node) === expected
      : this.#syntax.method(node) === method.name
    if (!this.#activation || method.target.owner !== this.#owner || !managed) {
      return outside(
        node,
        'A call lacks a proven managed activation target or invokes an opaque service.',
      )
    }
    if (this.certificate) {
      const reference = args[0]?.kind === 'reference' ? args[0].identity : undefined
      if (
        protocol &&
        (registration === 'executable' || registration === 'callback' || registration === 'multicast')
      ) {
        this.certificate.managed(node, 'register')
      } else if (
        reference &&
        (method.name === 'use' || method.name === 'provide' || method.name === 'spawn')
      ) {
        this.certificate.managed(node, method.name, reference)
      } else {
        this.certificate.reject()
      }
    }
    if (protocol) {
      if (registration === 'executable') {
        const handler = args.at(-1)
        if (
          handler?.kind !== 'callback' ||
          handler.scoped ||
          !executableOrderInput(args.at(-2)) ||
          !args.slice(0, -2).every(tupleKey)
        ) {
          return outside(
            node,
            'Ordered registration requires closed tuple keys, a nonempty order key, a natural priority and an inspectable handler.',
          )
        }
        this.orderedHandlers.push(handler)
        this.#charge()
        return data('undefined')
      }
      if (registration === 'cataloged') {
        return outside(node, 'Cataloged registration requires separate metadata and handler evidence.')
      }
      const tail = args.at(-1)
      const keys = args.slice(0, -1)
      if (contributesData) {
        const matchesPayload =
          registration === 'priority' ? priorityInput(tail) : tail?.kind === 'data' && tail.json
        if (!matchesPayload || !keys.every(tupleKey)) {
          return outside(
            node,
            'Data contributions require closed tuple keys and an admissible plain JSON payload.',
          )
        }
        this.#charge()
        return data('undefined')
      }
      if (
        tail?.kind !== 'callback' ||
        tail.scoped ||
        registration === 'projected' ||
        (registration === 'multicast' && keys.length !== 0) ||
        keys.some(
          (value) => value.kind !== 'data' || value.shape === 'plain' || value.shape === 'undefined',
        )
      ) {
        return outside(
          node,
          'Protocol registration requires closed tuple keys and an inspectable handler; projectors require separate evidence.',
        )
      }
      this.handlers.push(tail)
      this.#charge()
      return data('undefined')
    }
    const [first, second, third] = args
    if (
      (method.name === 'provide' || method.name === 'provideAsync') &&
      first?.kind === 'reference' &&
      typeof first.shape === 'object' &&
      first.shape.projection
    ) {
      return outside(node, 'A capability projection is a dependency, rather than a service provision.')
    }
    if (method.target.kind === 'registration') {
      const allowedPriority =
        method.target.shape === 'registry' &&
        third?.kind === 'data' &&
        (third.shape === 'number' || third.shape === 'undefined')
      if (
        first?.kind !== 'data' ||
        first.shape !== 'string' ||
        second?.kind !== 'callback' ||
        second.scoped ||
        (args.length !== 2 && !(args.length === 3 && allowedPriority))
      ) {
        return outside(node, 'Registration needs a plain key or topic and an inspectable callback.')
      }
      this.handlers.push(second)
      this.#charge()
      return data('undefined')
    }
    if (
      (method.name === 'timeout' || method.name === 'interval') &&
      first?.kind === 'data' &&
      first.shape === 'number' &&
      second?.kind === 'callback' &&
      !second.scoped &&
      (args.length === 2 ||
        (args.length === 3 && third?.kind === 'data' && third.shape === 'plain' && third.json))
    ) {
      this.timerHandlers.push(second)
      this.#charge(unknownWord(node, 'A timer registration needs a lifecycle replay of its own.'))
      return data('undefined')
    }
    if (
      method.name === 'implement' &&
      first?.kind === 'callback' &&
      !first.scoped &&
      args.length === 1
    ) {
      return { ...first, scoped: true }
    }
    if (method.name === 'start' && first?.kind === 'startup-driver' && args.length === 1) {
      const result = this.#effectStartup(node, first, false)
      this.#charge()
      return result
    }
    if (
      method.name === 'provideAsync' &&
      first?.kind === 'reference' &&
      (first.shape === 'operational' || typeof first.shape === 'object') &&
      second?.kind === 'startup-driver' &&
      args.length === 2
    ) {
      const result = this.#effectStartup(node, second, true)
      this.#structuralEffect('provideAsync', node, first)
      return result
    }
    if (
      method.name === 'provide' &&
      first?.kind === 'reference' &&
      typeof first.shape === 'object' &&
      (first.shape.operations.size > 0 || first.shape.published.size > 0) &&
      args.length === 2
    ) {
      const properties =
        second?.kind === 'data' || second?.kind === 'operation-table' ? second.properties : undefined
      if ([...first.shape.published].some((name) => !properties?.get(name)?.json)) {
        return outside(node, 'A published member needs inspectable finite immutable data.')
      }
      const callbacks =
        second?.kind === 'operation-table' || second?.kind === 'startup-driver'
          ? second.callbacks
          : undefined
      const provided: Closure[] = []
      for (const name of first.shape.operations) {
        const operation = callbacks?.get(name)
        if (!operation) {
          return outside(node, 'The operational protocol provider lacks an inspectable own method.')
        }
        provided.push(operation)
      }
      for (const operation of provided) this.providers.push(operation)
      this.#structuralEffect('provide', node, first)
      return data('undefined')
    }
    if (
      first?.kind === 'reference' &&
      first.shape !== 'component' &&
      first.shape !== 'operational' &&
      args.length === 1
    ) {
      switch (method.name) {
        case 'has':
          return data('scalar')
        case 'use':
          return { kind: 'registration', shape: first.shape, owner: this.#owner, optional: false }
        case 'optional':
          return { kind: 'registration', shape: first.shape, owner: this.#owner, optional: true }
        case 'provide':
          if (
            typeof first.shape === 'object' &&
            (first.shape.operations.size || first.shape.published.size)
          )
            return outside(node, 'A protocol provider needs implementation evidence for its members.')
          this.#structuralEffect('provide', node, first)
          return data('undefined')
      }
    }
    if (
      method.name === 'spawn' &&
      first?.kind === 'reference' &&
      first.shape === 'component' &&
      second?.kind === 'data' &&
      second.shape !== 'plain' &&
      second.shape !== 'tuple' &&
      args.length === 2
    ) {
      this.#structuralEffect('spawn', node, first)
      return data('undefined')
    }
    return outside(node, 'This operation needs separate resource, service or declaration evidence.')
  }
}

export function proveActivation(
  declaration: ts.Expression | undefined,
  input: ts.Expression | undefined,
  syntax: Syntax,
  certificate?: EffectCertificateRecorder,
): ActivationProof {
  const callback = immutableCallback(input, syntax)
  const handlers = new Map<Callback, CallbackProof>()
  const orderedHandlers = new Map<Callback, DeferredCallback>()
  const timerHandlers = new Map<Callback, CallbackProof & DeferredCallback>()
  const providers = new Map<Callback, ProviderProof>()
  if (!callback)
    return {
      complete: false,
      synchronous: false,
      handlers,
      orderedHandlers,
      timerHandlers,
      startup: [],
      providers,
    }
  const fragment = new Fragment(syntax, true, certificate)
  const activation = fragment.check({ kind: 'callback', node: callback, environment: new Map() }, 0)
  for (const closure of fragment.handlers) {
    const proof = new Fragment(syntax, false).check(closure, 1)
    const previous = handlers.get(closure.node)
    if (!previous || previous.complete) handlers.set(closure.node, proof)
  }
  for (const closure of fragment.timerHandlers) {
    const { node } = closure
    const proof = new Fragment(syntax, false).check(closure, 0)
    const previous = timerHandlers.get(node)
    timerHandlers.set(node, {
      ...(!previous || previous.complete ? proof : previous),
      node,
      authority: capturedAuthorities(closure, previous?.authority),
    })
  }
  for (const closure of fragment.orderedHandlers) {
    const { node } = closure
    orderedHandlers.set(node, {
      node,
      authority: capturedAuthorities(closure, orderedHandlers.get(node)?.authority),
    })
  }
  for (const closure of fragment.providers) {
    const proof = closure.scoped
      ? {
          complete: false,
          obstruction: {
            node: closure.node,
            reason: 'Scoped provider execution requires separate runtime evidence.',
          },
        }
      : new Fragment(syntax, false).check(closure, undefined)
    const previous = providers.get(closure.node)
    providers.set(closure.node, {
      ...(!previous || previous.complete ? proof : previous),
      node: closure.node,
      authority: capturedAuthorities(closure, previous?.authority),
      scoped: !!closure.scoped || !!previous?.scoped,
    })
  }
  const metadata = declaration && syntax.unwrap(declaration)
  const reactions =
    metadata &&
    ts.isObjectLiteralExpression(metadata) &&
    metadata.properties.find((property) => property.name && propertyName(property.name) === 'reactions')
  return {
    ...activation,
    complete: activation.complete && !reactions,
    ...(reactions && {
      obstruction: {
        node: reactions,
        reason:
          'Declared reactions require separate evidence for their endpoint ranks and grants, and for attachment execution.',
      },
    }),
    synchronous: activation.complete || synchronousReturn(callback, syntax),
    effectUpperBound: activation.complete ? fragment.effects.upperBound : undefined,
    effectLimit: declaration && declaredLimit(declaration, syntax),
    structural: activation.complete && !reactions ? fragment.effects.structural : undefined,
    handlers,
    orderedHandlers,
    timerHandlers,
    startup: fragment.startup,
    providers,
  }
}
