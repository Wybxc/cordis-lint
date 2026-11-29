import ts from 'typescript'
import {
  certificateValue,
  opaqueValue,
  type CertificateValue,
  type EffectCertificateRecorder,
} from './effects-certificate.js'
import type { Callback } from './effects-fragment.js'
import type { NativeProvenance } from './native-provenance.js'
import { bindingsAreStable, literalTruth } from './effects-reachability.js'
import { comparePrimitives, literalPrimitive, type Primitive } from './effects-primitives.js'
import {
  immutableBindingDeclaration,
  immutableDeclaration,
  runtimeClassBase,
  staticMember,
  valueSymbol,
} from './lifecycle-value-flow.js'
import { PlainRecordSyntax, simpleBindings, type PlainRecord } from './plain-record.js'

export type ContinuationAnalysis =
  | { readonly verdict: 'verified'; readonly upperBound: 0 | 1; readonly helperCalls: number }
  | {
      readonly verdict: 'refuted'
      readonly witness: readonly ts.Node[]
    }
  | {
      readonly verdict: 'unknown'
      readonly at: ts.Node
      readonly reason: ContinuationStopReason
      readonly candidate?: ContinuationCandidate
    }

export type ContinuationStopReason = 'analysis-limitation' | 'precision-limitation' | 'outside-profile'

export type ContinuationOpenPremise =
  | 'opaque-evaluation'
  | 'branch-outcome'
  | 'callee-initialization'
  | 'await-settlement'
  | 'forward-completion'
  | 'helper-rejection'

type Attempt = {
  readonly site: ts.CallExpression
  readonly via: readonly ts.CallExpression[]
}

type ContinuationCandidate = {
  readonly attempts: readonly [Attempt, Attempt]
  readonly openPremises: readonly ContinuationOpenPremise[]
}

type Callable = ts.ArrowFunction | ts.FunctionExpression | ts.FunctionDeclaration
type Subject = object
type Probe =
  | { readonly kind: 'number-type'; readonly subject: Subject }
  | {
      readonly kind: 'number-order'
      readonly subject: Subject
      readonly pivot: number
      readonly mask: number
    }
type Knowledge =
  | { readonly kind: 'literal'; readonly value: Primitive }
  | { readonly kind: 'subject'; readonly subject: Subject }
  | { readonly kind: 'type-query'; readonly subject: Subject }
  | { readonly kind: 'probe'; readonly probe: Probe; readonly negated?: boolean }
type Atom = { readonly kind: 'next' } | { readonly kind: 'ordinary'; readonly knowledge?: Knowledge }
type Constraint = {
  readonly numeric?: boolean
  readonly orders?: ReadonlyMap<number, number>
}
type Frames = ReadonlyMap<Callable, object>
type Closure = { readonly kind: 'closure'; readonly body: Callable; readonly frames: Frames }
type RecordField = Atom | Closure
type Value = RecordField | PlainRecord<RecordField>

type LexicalScope = {
  readonly frames: Frames
  readonly slots: ReadonlyMap<object, ReadonlyMap<ts.Symbol, Value>>
}

type State = LexicalScope & {
  readonly constraints: ReadonlyMap<Subject, Constraint>
  readonly firstAttempt?: Attempt
  readonly via: readonly ts.CallExpression[]
  readonly openPremises: readonly ContinuationOpenPremise[]
}
type Completion<K extends 'continue' | 'return' | 'throw'> = {
  readonly state: State
  readonly value: Value
  readonly exit: K
}
type Evaluated = Completion<'continue'>
type Threw = Completion<'throw'>
type Result = Evaluated | Threw
type Exit = Result | Completion<'return'>

const ordinary: Value = { kind: 'ordinary' }
const next: Value = { kind: 'next' }

const below = 1
const equal = 2
const above = 4
const unordered = 8
const allOrders = below | equal | above | unordered
const comparisons = new Map([
  [ts.SyntaxKind.LessThanToken, below],
  [ts.SyntaxKind.LessThanEqualsToken, below | equal],
  [ts.SyntaxKind.GreaterThanToken, above],
  [ts.SyntaxKind.GreaterThanEqualsToken, above | equal],
  [ts.SyntaxKind.EqualsEqualsEqualsToken, equal],
  [ts.SyntaxKind.ExclamationEqualsEqualsToken, allOrders ^ equal],
])

function known(knowledge: Knowledge): Atom {
  return { kind: 'ordinary', knowledge }
}

function literal(value: Primitive): Atom {
  return known({ kind: 'literal', value })
}

function subject(): Atom {
  return known({ kind: 'subject', subject: {} })
}

function literalValue(node: ts.Expression): Atom | undefined {
  const primitive = literalPrimitive(node)
  if (primitive) return literal(primitive.value)
  if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken) {
    const truth = literalTruth(node)
    if (truth !== undefined) return literal(truth)
  }
}

class Unknown extends Error {
  constructor(
    readonly at: ts.Node,
    readonly reason: ContinuationStopReason = 'outside-profile',
  ) {
    super()
  }
}

class Repeated extends Error {
  constructor(readonly sites: readonly ts.Node[]) {
    super()
  }
}

function asyncFunction(node: Callable): boolean {
  return !!ts.getModifiers(node)?.some((modifier) => modifier.kind === ts.SyntaxKind.AsyncKeyword)
}

function callable(node: ts.Node | undefined): node is Callable {
  return (
    !!node &&
    (ts.isArrowFunction(node) || ts.isFunctionExpression(node) || ts.isFunctionDeclaration(node))
  )
}

function esModule(node: ts.Node): boolean {
  return node.getSourceFile().impliedNodeFormat === ts.ModuleKind.ESNext
}

function lexicalParent(node: ts.Node): Callable | undefined {
  for (let current: ts.Node | undefined = node.parent; current; current = current.parent) {
    if (ts.isFunctionLike(current)) return callable(current) ? current : undefined
  }
}

class AffineAnalysis {
  readonly #active = new Set<Callable>()
  readonly #helpers = new Set<ts.CallExpression>()
  readonly #functionBindings = new Map<ts.Symbol, boolean>()
  readonly #bindingOwners = new WeakMap<ts.Symbol, Callable | undefined>()
  readonly #formals = new WeakMap<Callable, readonly ts.Identifier[]>()
  #budget = 8192
  #possibleRepeat?: ContinuationCandidate
  readonly #records: PlainRecordSyntax

  constructor(
    readonly provenance: NativeProvenance,
    readonly unwrap: (node: ts.Expression) => ts.Expression,
    readonly certificate?: EffectCertificateRecorder,
  ) {
    this.#records = new PlainRecordSyntax(provenance)
  }

  #tick(node: ts.Node): void {
    if (--this.#budget < 0) throw new Unknown(node, 'analysis-limitation')
  }

  #symbol(node: ts.Identifier): ts.Symbol | undefined {
    return valueSymbol(node, this.provenance)
  }

  #bind(state: State, name: ts.Identifier, value: Value): State {
    const target = this.#symbol(name)
    const frame = target && this.#definingFrame(target, state)
    if (!target || !frame) throw new Unknown(name)
    const initialized = state.slots.get(frame)
    if (initialized?.has(target)) throw new Unknown(name)
    if (this.certificate) this.certificate.initialize(target, this.#certificateValue(value), name)
    return { ...state, slots: new Map(state.slots).set(frame, new Map(initialized).set(target, value)) }
  }

  #uncertain(state: State, premise: ContinuationOpenPremise): State {
    this.certificate?.reject()
    if (state.openPremises.includes(premise)) return state
    return { ...state, openPremises: [...state.openPremises, premise] }
  }

  #guard(node: ts.Node): void {
    if (
      ts.isWithStatement(node) ||
      ts.isJsxElement(node) ||
      ts.isJsxSelfClosingElement(node) ||
      ts.isJsxFragment(node) ||
      (ts.isIdentifier(node) && (node.text === 'eval' || node.text === 'arguments'))
    ) {
      throw new Unknown(node)
    }
  }

  #bindingOwner(symbol: ts.Symbol): Callable | undefined {
    if (this.#bindingOwners.has(symbol)) return this.#bindingOwners.get(symbol)
    const declaration = symbol.valueDeclaration
    const owner =
      declaration && (ts.isFunctionExpression(declaration) ? declaration : lexicalParent(declaration))
    this.#bindingOwners.set(symbol, owner)
    return owner
  }

  #definingFrame(symbol: ts.Symbol, scope: LexicalScope): object | undefined {
    const owner = this.#bindingOwner(symbol)
    return owner && scope.frames.get(owner)
  }

  #lookup(symbol: ts.Symbol, scope: LexicalScope): Value | undefined {
    const frame = this.#definingFrame(symbol, scope)
    return frame && scope.slots.get(frame)?.get(symbol)
  }

  #closure(body: Callable, scope: LexicalScope): Closure {
    const frames = new Map<Callable, object>()
    for (let outer = lexicalParent(body); outer; outer = lexicalParent(outer)) {
      const frame = scope.frames.get(outer)
      if (frame) frames.set(outer, frame)
    }
    // A closure keeps its defining frames. Later initialization writes to the
    // current path's slots and stays visible after a defining invocation returns.
    const value: Closure = { kind: 'closure', body, frames }
    if (this.certificate) {
      const owner = lexicalParent(body)
      this.certificate.capture(value, owner && frames.get(owner), body)
    }
    return value
  }

  #certificateValue(value: Value): CertificateValue {
    if (value.kind === 'closure') return this.certificate!.closureValue(value)
    if (value.kind === 'ordinary' && value.knowledge?.kind === 'literal')
      return certificateValue(value.knowledge.value)
    return opaqueValue
  }

  #recordRead(symbol: ts.Symbol, node: ts.Identifier, state: State, value: Value): void {
    if (!this.certificate) return
    this.certificate.read(
      symbol,
      this.#definingFrame(symbol, state),
      this.#certificateValue(value),
      node,
    )
  }

  #containsAuthority(
    node: ts.Node,
    scope: LexicalScope,
    scanned = new Map<LexicalScope['frames'], Set<ts.Node>>(),
    depth = 0,
  ): boolean {
    const visited = scanned.get(scope.frames) ?? new Set()
    if (visited.has(node)) return false
    const base = runtimeClassBase(node)
    if (base) return this.#containsAuthority(base, scope, scanned, depth + 1)
    if (ts.isTypeNode(node)) return false
    if (depth > 128) throw new Unknown(node, 'analysis-limitation')
    visited.add(node)
    scanned.set(scope.frames, visited)
    this.#tick(node)
    this.#guard(node)
    if (ts.isIdentifier(node)) {
      const symbol = this.#symbol(node)
      const value = symbol && this.#lookup(symbol, scope)
      if (value) return this.#carries(value, scope, scanned, depth + 1)
      const declaration = symbol?.valueDeclaration
      const owner = symbol && this.#bindingOwner(symbol)
      if (!value && declaration && owner && scope.frames.has(owner)) {
        // A closure can escape before a captured declaration runs and be
        // called later. Inspect the whole const, including destructuring.
        const pending = immutableBindingDeclaration(declaration)
        if (pending && this.#containsAuthority(pending, scope, scanned, depth + 1)) return true
        if (
          ts.isFunctionDeclaration(declaration) &&
          declaration.body &&
          this.#containsAuthority(declaration.body, scope, scanned, depth + 1)
        )
          return true
      }
    }
    return (
      ts.forEachChild(node, (child) =>
        this.#containsAuthority(child, scope, scanned, depth + 1) ? true : undefined,
      ) ?? false
    )
  }

  #carries(value: Value, scope: LexicalScope, scanned?: Map<Frames, Set<ts.Node>>, depth = 0): boolean {
    if (value.kind === 'next') return true
    if (value.kind === 'closure') {
      return this.#containsAuthority(
        value.body,
        { frames: value.frames, slots: scope.slots },
        scanned,
        depth,
      )
    }
    return (
      value.kind === 'record' &&
      [...value.fields.values()].some((field) => this.#carries(field, scope, scanned, depth))
    )
  }

  #rememberCall(state: State, node: ts.CallExpression): State {
    const attempt = { site: node, via: state.via }
    if (state.firstAttempt) {
      if (state.openPremises.length === 0) throw new Repeated([state.firstAttempt.site, node])
      this.#possibleRepeat ??= {
        attempts: [state.firstAttempt, attempt],
        openPremises: state.openPremises,
      }
      return state
    }
    this.#used = true
    return { ...state, firstAttempt: attempt }
  }

  /** Authenticated function declarations are resolved through a sealed set of lexical uses. */
  #fixedBinding(symbol: ts.Symbol, declaration: ts.FunctionDeclaration): boolean {
    const prior = this.#functionBindings.get(symbol)
    if (prior !== undefined) return prior
    const source = declaration.getSourceFile()
    if (!esModule(declaration) || symbol.declarations?.length !== 1) return false
    function erased(node: ts.Node): ts.Expression | undefined {
      return ts.isExpression(node) ? node : undefined
    }
    const inspect = (node: ts.Node): boolean => {
      this.#tick(node)
      const base = runtimeClassBase(node)
      if (base) return inspect(base)
      if (ts.isTypeNode(node)) return true
      if (ts.isIdentifier(node)) {
        if (node.text === 'eval') return false
        const value = this.#symbol(node)
        if (value === symbol && node !== declaration.name) {
          let expression: ts.Expression = node
          for (
            let parent = erased(expression.parent);
            parent && this.unwrap(parent) === node;
            parent = erased(expression.parent)
          ) {
            expression = parent
          }
          if (
            (!ts.isCallExpression(expression.parent) || expression.parent.expression !== expression) &&
            !ts.isExportSpecifier(expression.parent) &&
            !(immutableDeclaration(expression.parent) && expression.parent.initializer === expression)
          )
            return false
        }
      }
      return !ts.forEachChild(node, (child) => (inspect(child) ? undefined : true))
    }
    const fixed = inspect(source)
    this.#functionBindings.set(symbol, fixed)
    return fixed
  }

  #callee(expression: ts.Expression, state: State): Value {
    let input = this.unwrap(expression)
    const checker = this.provenance.checker
    const seen = new Set<ts.Symbol>()
    while (ts.isIdentifier(input) && seen.size < 64) {
      let symbol = checker.getSymbolAtLocation(input)
      while (symbol && (symbol.flags & ts.SymbolFlags.Alias) !== 0) {
        const [binding] = symbol.declarations ?? []
        if (
          !binding ||
          !esModule(binding) ||
          (!ts.isImportSpecifier(binding) && !ts.isExportSpecifier(binding)) ||
          seen.has(symbol) ||
          seen.size >= 64
        )
          return ordinary
        seen.add(symbol)
        symbol = checker.getImmediateAliasedSymbol(symbol)
      }
      if (!symbol || seen.has(symbol)) break
      seen.add(symbol)
      const local = this.#lookup(symbol, state)
      if (local) return local
      const declaration = symbol.valueDeclaration
      if (!declaration || declaration.getSourceFile().isDeclarationFile) break
      if (
        declaration.getSourceFile() !== input.getSourceFile() &&
        (!esModule(input) || !esModule(declaration))
      )
        break
      if (
        ts.isFunctionDeclaration(declaration) &&
        declaration.body &&
        this.#fixedBinding(symbol, declaration)
      ) {
        return this.#closure(declaration, state)
      }
      if (!immutableDeclaration(declaration)) break
      // Local consts enter their captured frame only when their initializer runs.
      const owner = this.#bindingOwner(symbol)
      if (owner && state.frames.has(owner)) break
      if (!declaration.initializer) break
      input = this.unwrap(declaration.initializer)
    }
    return callable(input) && input.body ? this.#closure(input, state) : ordinary
  }

  #normal(state: State, value = ordinary): Evaluated {
    return { exit: 'continue', state, value }
  }

  #throw(state: State): Threw {
    return { exit: 'throw', state, value: ordinary }
  }

  #opaqueState(node: ts.Node, state: State): State {
    if (this.#containsAuthority(node, state)) throw new Unknown(node)
    return this.#uncertain(state, 'opaque-evaluation')
  }

  #hasLocalStatement(node: ts.Node, matches: (node: ts.Node) => boolean, depth = 0): boolean {
    this.#tick(node)
    if (depth > 128) throw new Unknown(node, 'analysis-limitation')
    if (matches(node)) return true
    if (ts.isFunctionLike(node) || ts.isClassLike(node) || ts.isTypeNode(node)) return false
    return (
      ts.forEachChild(
        node,
        (child) => this.#hasLocalStatement(child, matches, depth + 1) || undefined,
      ) ?? false
    )
  }

  #opaqueExpression(node: ts.Expression, state: State): Result[] {
    const abstract = this.#opaqueState(node, state)
    return [this.#normal(abstract), this.#throw(abstract)]
  }

  #opaqueStatement(node: ts.Statement, state: State): Exit[] {
    const abstract = this.#opaqueState(node, state)
    const outcomes: Exit[] = [this.#normal(abstract), this.#throw(abstract)]
    // A return statement inside an unsupported block, loop or switch can
    // resume the caller of this function without reaching later statements.
    if (this.#hasLocalStatement(node, ts.isReturnStatement))
      outcomes.push({ exit: 'return', state: abstract, value: ordinary })
    return outcomes
  }

  #literalRecord(node: ts.ObjectLiteralExpression, state: State): PlainRecord<RecordField> | undefined {
    const properties = this.#records.fields(node)
    if (!properties) return
    const fields = new Map<string, RecordField>()
    for (const { key, input } of properties) {
      const initializer = this.unwrap(input)
      this.#tick(initializer)
      this.#guard(initializer)
      if (ts.isIdentifier(initializer)) {
        const symbol = this.#symbol(initializer)
        const value = symbol && this.#lookup(symbol, state)
        if (value?.kind !== 'next' && !(value?.kind === 'closure' && ts.isArrowFunction(value.body)))
          return
        fields.set(key, value)
      } else if (ts.isArrowFunction(initializer)) {
        fields.set(key, this.#closure(initializer, state))
      } else {
        const value = literalValue(initializer)
        if (!value) return
        fields.set(key, value)
      }
    }
    return { kind: 'record', fields }
  }

  #closedLiteralRecord(node: ts.ObjectLiteralExpression): boolean {
    return node.properties.every((property) => {
      this.#tick(property)
      return (
        ts.isPropertyAssignment(property) &&
        (ts.isIdentifier(property.name) || ts.isStringLiteral(property.name)) &&
        property.name.text !== '__proto__' &&
        literalValue(this.unwrap(property.initializer)) !== undefined
      )
    })
  }

  #closedLeaf(body: Callable): boolean {
    if (!body.body || ts.isBlock(body.body) || asyncFunction(body)) return false
    const expression = this.unwrap(body.body)
    return (
      literalValue(expression) !== undefined ||
      (ts.isObjectLiteralExpression(expression) && this.#closedLiteralRecord(expression))
    )
  }

  #recordProjection(node: ts.Expression, state: State): RecordField | undefined {
    const access = staticMember(node)
    if (!access) return
    const receiver = this.unwrap(access.base)
    if (ts.isObjectLiteralExpression(receiver)) {
      return this.#literalRecord(receiver, state)?.fields.get(access.key)
    }
    if (!ts.isIdentifier(receiver)) return
    const symbol = this.#symbol(receiver)
    const value = symbol && this.#lookup(symbol, state)
    if (value?.kind === 'record') return value.fields.get(access.key)
  }

  #constBinding(name: ts.BindingName, value: Value, state: State): State {
    if (ts.isIdentifier(name)) {
      return this.#bind(state, name, value.kind === 'ordinary' && !value.knowledge ? subject() : value)
    }
    const parts = simpleBindings(name)
    if (!parts || value.kind !== 'record') throw new Unknown(name)
    for (const part of parts) {
      const field = value.fields.get(part.key)
      if (!field) throw new Unknown(name)
      state = this.#bind(state, part.name, field)
    }
    return state
  }

  #expression(input: ts.Expression, state: State, joined = false): Result[] {
    const node = this.unwrap(input)
    this.#tick(node)
    this.#guard(node)
    const result = (value: Value, current = state): Result[] => [this.#normal(current, value)]
    if (ts.isIdentifier(node)) {
      const symbol = this.#symbol(node)
      const value = symbol && this.#lookup(symbol, state)
      if (symbol && value) {
        this.#recordRead(symbol, node, state, value)
        return result(value)
      }
      const identified = this.#callee(node, state)
      const abstract = this.#uncertain(state, 'opaque-evaluation')
      return [this.#normal(abstract, identified), this.#throw(abstract)]
    }
    if (ts.isObjectLiteralExpression(node)) {
      const record = this.#literalRecord(node, state)
      if (record) {
        this.certificate?.reject()
        return result(record)
      }
    }
    if (ts.isObjectLiteralExpression(node) && this.#closedLiteralRecord(node)) return result(ordinary)
    const projected = this.#recordProjection(node, state)
    if (projected) {
      this.certificate?.reject()
      return result(projected)
    }
    if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) {
      return result(this.#closure(node, state))
    }
    const constant = literalValue(node)
    if (constant) return result(constant)
    if (ts.isTypeOfExpression(node)) {
      return this.#expression(node.expression, state).map((entry) => {
        if (entry.exit === 'throw') return entry
        const { state, value } = entry
        const knowledge = value.kind === 'ordinary' ? value.knowledge : undefined
        return this.#normal(
          state,
          knowledge?.kind === 'literal'
            ? literal(typeof knowledge.value)
            : knowledge?.kind === 'subject'
              ? known({ kind: 'type-query', subject: knowledge.subject })
              : ordinary,
        )
      })
    }
    if (ts.isBinaryExpression(node)) {
      const operator = node.operatorToken.kind
      const comparison = comparisons.get(operator)
      if (comparison !== undefined) return this.#comparison(node, state, comparison)
      if (
        operator === ts.SyntaxKind.AmpersandAmpersandToken ||
        operator === ts.SyntaxKind.BarBarToken
      ) {
        return this.#expression(node.left, state).flatMap((entry): Result[] =>
          entry.exit === 'throw'
            ? [entry]
            : this.#truth<Result>(node.left, entry, (truth, state) =>
                truth === (operator === ts.SyntaxKind.AmpersandAmpersandToken)
                  ? this.#expression(node.right, state, joined)
                  : [this.#normal(state, entry.value)],
              ),
        )
      }
    }
    if (ts.isVoidExpression(node)) {
      return this.#expression(node.expression, state).map((entry) =>
        entry.exit === 'throw' ? entry : this.#normal(entry.state, literal(undefined)),
      )
    }
    if (ts.isAwaitExpression(node)) {
      return this.#expression(node.expression, state, true).flatMap((entry): Result[] => {
        if (entry.exit === 'throw') return [entry]
        if (this.#carries(entry.value, entry.state)) throw new Unknown(node)
        const settled = this.#uncertain(entry.state, 'await-settlement')
        return [this.#normal(settled), this.#throw(settled)]
      })
    }
    if (ts.isConditionalExpression(node)) {
      return this.#branch<Result>(
        node.condition,
        state,
        (yes, branch) => this.#expression(yes ? node.whenTrue : node.whenFalse, branch, joined),
        (thrown) => thrown,
      )
    }
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken) {
      return this.#expression(node.operand, state).map((entry) => {
        if (entry.exit === 'throw') return entry
        const { state, value } = entry
        const knowledge = value.kind === 'ordinary' ? value.knowledge : undefined
        return this.#normal(
          state,
          knowledge?.kind === 'literal'
            ? literal(!knowledge.value)
            : knowledge?.kind === 'probe'
              ? known({ ...knowledge, negated: !knowledge.negated })
              : ordinary,
        )
      })
    }
    if (ts.isCallExpression(node) && !ts.isOptionalChain(node)) return this.#call(node, state, joined)
    return this.#opaqueExpression(node, state)
  }

  #branch<T>(
    condition: ts.Expression,
    state: State,
    execute: (yes: boolean, state: State) => readonly T[],
    onThrow: (completion: Threw) => T,
  ): T[] {
    return this.#expression(condition, state).flatMap((entry) =>
      entry.exit === 'throw' ? [onThrow(entry)] : this.#truth(condition, entry, execute),
    )
  }

  #truth<T>(
    at: ts.Expression,
    { state, value }: Evaluated,
    execute: (yes: boolean, state: State) => readonly T[],
  ): T[] {
    if (this.#carries(value, state)) throw new Unknown(at)
    const knowledge = value.kind === 'ordinary' ? value.knowledge : undefined
    if (knowledge?.kind === 'literal') {
      this.certificate?.guard(at, !!knowledge.value)
      return [...execute(!!knowledge.value, state)]
    }
    // A finite certificate describes just the deterministic closed primitive profile.
    this.certificate?.reject()
    if (knowledge?.kind === 'type-query') return [...execute(true, state)]
    if (knowledge?.kind === 'probe') {
      const yes = this.#refine(state, knowledge.probe, !knowledge.negated)
      const no = this.#refine(state, knowledge.probe, !!knowledge.negated)
      if (!yes) return no ? [...execute(false, no)] : []
      if (!no) return [...execute(true, yes)]
      return [
        ...execute(true, this.#uncertain(yes, 'branch-outcome')),
        ...execute(false, this.#uncertain(no, 'branch-outcome')),
      ]
    }
    const branch = this.#uncertain(state, 'branch-outcome')
    return [...execute(true, branch), ...execute(false, branch)]
  }

  #refine(state: State, probe: Probe, truth: boolean): State | undefined {
    const previous = state.constraints.get(probe.subject)
    let constraint: Constraint
    if (probe.kind === 'number-type') {
      if (previous?.numeric !== undefined) return previous.numeric === truth ? state : undefined
      constraint = { numeric: truth }
    } else {
      const old = previous?.orders?.get(probe.pivot) ?? allOrders
      const mask = old & (truth ? probe.mask : allOrders ^ probe.mask)
      if (!mask) return
      if (mask === old) return state
      constraint = { numeric: true, orders: new Map(previous?.orders).set(probe.pivot, mask) }
    }
    return { ...state, constraints: new Map(state.constraints).set(probe.subject, constraint) }
  }

  #comparison(node: ts.BinaryExpression, state: State, mask: number): Result[] {
    const operator = node.operatorToken.kind
    const strict =
      operator === ts.SyntaxKind.EqualsEqualsEqualsToken ||
      operator === ts.SyntaxKind.ExclamationEqualsEqualsToken
    return this.#expression(node.left, state).flatMap((left): Result[] => {
      if (left.exit === 'throw') return [left]
      return this.#expression(node.right, left.state).flatMap((right): Result[] => {
        if (right.exit === 'throw') return [right]
        const { state } = right
        if (this.#carries(left.value, state) || this.#carries(right.value, state))
          throw new Unknown(node)
        const a = left.value.kind === 'ordinary' ? left.value.knowledge : undefined
        const b = right.value.kind === 'ordinary' ? right.value.knowledge : undefined
        if (a?.kind === 'literal' && b?.kind === 'literal') {
          const compared = comparePrimitives(operator, a.value, b.value)
          if (compared !== undefined) return [this.#normal(state, literal(compared))]
        }
        // Normalize the tested binding to the left. The operands were still
        // evaluated above in their original JavaScript order.
        const reversed = a?.kind === 'literal'
        const subject = reversed ? b : a
        const threshold = reversed ? a : b
        if (threshold?.kind === 'literal') {
          if (strict && subject?.kind === 'type-query' && threshold.value === 'number') {
            const probe: Probe = { kind: 'number-type', subject: subject.subject }
            return [this.#normal(state, known({ kind: 'probe', probe, negated: mask !== equal }))]
          }
          if (
            subject?.kind === 'subject' &&
            typeof threshold.value === 'number' &&
            state.constraints.get(subject.subject)?.numeric === true
          ) {
            const direction = reversed
              ? (mask & (equal | unordered)) | ((mask & below) << 2) | ((mask & above) >> 2)
              : mask
            const probe: Probe = {
              kind: 'number-order',
              subject: subject.subject,
              pivot: threshold.value,
              mask: direction,
            }
            return [this.#normal(state, known({ kind: 'probe', probe }))]
          }
        }
        if (strict) return [this.#normal(state)]
        // Relational coercion can invoke user JavaScript for unknown values.
        const opaque = this.#uncertain(state, 'opaque-evaluation')
        return [this.#normal(opaque), this.#throw(opaque)]
      })
    })
  }

  #call(node: ts.CallExpression, state: State, joined: boolean): Result[] {
    // A spread expression can occupy any number of runtime argument slots.
    if (node.arguments.some(ts.isSpreadElement)) return this.#opaqueExpression(node, state)
    const callee = this.unwrap(node.expression)
    const projected = this.#recordProjection(callee, state)
    const target = projected ?? this.#callee(node.expression, state)
    if (target.kind === 'ordinary' && this.#containsAuthority(node.expression, state)) {
      throw new Unknown(node.expression, 'precision-limitation')
    }
    const name = ts.isIdentifier(callee) ? this.#symbol(callee) : undefined
    if (name && ts.isIdentifier(callee) && this.#lookup(name, state) === target) {
      this.#recordRead(name, callee, state, target)
    } else if (projected) {
      this.certificate?.reject()
    }
    const initialized =
      target.kind !== 'ordinary' &&
      (projected !== undefined ||
        ts.isArrowFunction(callee) ||
        ts.isFunctionExpression(callee) ||
        (name !== undefined && this.#lookup(name, state) !== undefined))
    type Arguments = { exit: 'continue'; state: State; args: readonly Value[] }
    const resolved = initialized ? state : this.#uncertain(state, 'callee-initialization')
    let paths: (Arguments | Threw)[] = [{ exit: 'continue', state: resolved, args: [] }]
    if (!initialized) paths.push(this.#throw(resolved))
    for (const argument of node.arguments) {
      paths = paths.flatMap((path): (Arguments | Threw)[] =>
        path.exit === 'throw'
          ? [path]
          : this.#expression(argument, path.state).map((entry) =>
              entry.exit === 'throw'
                ? entry
                : { exit: 'continue', state: entry.state, args: [...path.args, entry.value] },
            ),
      )
    }
    return paths.flatMap((path): Result[] => {
      if (path.exit === 'throw') return [path]
      const { state, args } = path
      const borrowed = args.some((value) => this.#carries(value, state))
      if (target.kind === 'next') {
        if (borrowed) throw new Unknown(node)
        const attempted = this.#rememberCall(state, node)
        return [this.#normal(attempted), this.#throw(this.#uncertain(attempted, 'forward-completion'))]
      }
      if (
        target.kind === 'closure' &&
        (borrowed || this.#carries(target, state) || this.#closedLeaf(target.body))
      ) {
        const asynchronous = asyncFunction(target.body)
        if (asynchronous && !joined) throw new Unknown(node)
        this.#helpers.add(node)
        const entering = {
          ...state,
          frames: target.frames,
          via: [...state.via, node],
        }
        return this.#body(target.body, args, entering, joined, { target, site: node }).flatMap(
          (exit): Result[] => {
            const restored = {
              ...exit.state,
              frames: state.frames,
              via: state.via,
            }
            if (exit.exit === 'throw') {
              if (!asynchronous) return [this.#throw(restored)]
              // A rejected async helper returns a promise. At a joined call
              // site it may be returned or awaited by the surrounding code.
              const pending = this.#uncertain(restored, 'helper-rejection')
              return [this.#normal(pending), this.#throw(pending)]
            }
            if (asynchronous && this.#carries(exit.value, exit.state)) throw new Unknown(node)
            return [this.#normal(restored, exit.exit === 'return' ? exit.value : ordinary)]
          },
        )
      }
      if (borrowed) throw new Unknown(node, 'precision-limitation')
      const abstract = this.#uncertain(state, 'opaque-evaluation')
      return [this.#normal(abstract), this.#throw(abstract)]
    })
  }

  /**
   * Keep one representative of equivalent paths at a statement boundary. A business
   * branch can leave the same continuation state on both arms. Equality here preserves
   * the completion and its value, lexical storage, guard facts, and witness provenance.
   * In particular an open path must never replace a closed error witness.
   */
  #joinEquivalent(paths: Exit[], statement: ts.Statement): Exit[] {
    if (paths.length < 2) return paths
    const unique: Exit[] = []
    for (const path of paths) {
      const { state } = path
      if (
        !unique.some(
          (other) =>
            other.exit === path.exit &&
            other.value === path.value &&
            other.state.slots === state.slots &&
            other.state.frames === state.frames &&
            other.state.constraints === state.constraints &&
            other.state.via === state.via &&
            other.state.firstAttempt === state.firstAttempt &&
            other.state.openPremises.length === state.openPremises.length &&
            state.openPremises.every((premise) => other.state.openPremises.includes(premise)),
        )
      ) {
        if (unique.length === 64) throw new Unknown(statement, 'analysis-limitation')
        unique.push(path)
      }
    }
    return unique
  }

  #block(statements: readonly ts.Statement[], state: State, joined: boolean): Exit[] {
    let paths: Exit[] = [this.#normal(state)]
    for (const statement of statements) {
      paths = paths.flatMap((path) =>
        path.exit === 'continue' ? this.#statement(statement, path.state, joined) : [path],
      )
      if (!this.certificate) paths = this.#joinEquivalent(paths, statement)
      if (paths.length > 64) throw new Unknown(statement, 'analysis-limitation')
    }
    return paths
  }

  #loop(
    node: ts.ForStatement | ts.WhileStatement | ts.DoStatement,
    state: State,
    joined: boolean,
  ): Exit[] {
    let condition: boolean | undefined
    if (ts.isForStatement(node)) {
      if (node.initializer || node.incrementor) return this.#opaqueStatement(node, state)
      condition = node.condition ? literalTruth(node.condition) : true
    } else {
      condition = literalTruth(node.expression)
    }
    const postTest = ts.isDoStatement(node)
    if (!postTest && condition === false) return [this.#normal(state)]
    if (
      (!postTest && condition === undefined) ||
      this.#hasLocalStatement(
        node.statement,
        (child) => ts.isBreakStatement(child) || ts.isContinueStatement(child),
      )
    ) {
      return this.#opaqueStatement(node, state)
    }
    const first = this.#statement(node.statement, state, joined)
    // When the first iteration always exits abruptly, the loop test and the
    // remaining iterations cannot affect the caller's continuation.
    if (condition === false || first.every(({ exit }) => exit !== 'continue')) return first
    return this.#opaqueStatement(node, state)
  }

  #statement(node: ts.Statement, state: State, joined: boolean): Exit[] {
    this.#tick(node)
    this.#guard(node)
    if (ts.isBlock(node)) return this.#block(node.statements, state, joined)
    if (ts.isForStatement(node) || ts.isWhileStatement(node) || ts.isDoStatement(node)) {
      this.certificate?.reject()
      return this.#loop(node, state, joined)
    }
    if (ts.isIfStatement(node)) {
      return this.#branch<Exit>(
        node.expression,
        state,
        (yes, branch) => {
          const selected = yes ? node.thenStatement : node.elseStatement
          return selected ? this.#statement(selected, branch, joined) : [this.#normal(branch)]
        },
        (thrown) => thrown,
      )
    }
    if (ts.isReturnStatement(node) || ts.isThrowStatement(node)) {
      const exit = ts.isReturnStatement(node) ? 'return' : 'throw'
      if (!node.expression) return [{ exit, state, value: ordinary }]
      return this.#expression(node.expression, state, exit === 'return' && joined).map((entry) => {
        if (entry.exit === 'throw') return entry
        const { state, value } = entry
        if (exit === 'throw' && this.#carries(value, state)) throw new Unknown(node)
        if (this.certificate && value.kind === 'closure' && this.#carries(value, state))
          this.certificate.reject()
        return { exit, state, value }
      })
    }
    if (ts.isExpressionStatement(node)) {
      return this.#expression(node.expression, state).map((entry) =>
        entry.exit === 'throw' ? entry : this.#normal(entry.state),
      )
    }
    if (
      ts.isVariableStatement(node) &&
      (node.declarationList.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const
    ) {
      let paths: Result[] = [this.#normal(state)]
      for (const declaration of node.declarationList.declarations) {
        const { name, initializer } = declaration
        if (!initializer) throw new Unknown(declaration)
        paths = paths.flatMap((path) =>
          path.exit === 'throw'
            ? [path]
            : this.#expression(initializer, path.state).map((entry) =>
                entry.exit === 'throw'
                  ? entry
                  : this.#normal(this.#constBinding(name, entry.value, entry.state)),
              ),
        )
      }
      return paths
    }
    if (ts.isTryStatement(node) && !node.catchClause && node.finallyBlock) {
      this.certificate?.reject()
      const finallyBlock = node.finallyBlock
      if (this.#containsAuthority(finallyBlock, state)) throw new Unknown(finallyBlock)
      return this.#block(node.tryBlock.statements, state, joined).flatMap((incoming) =>
        this.#block(finallyBlock.statements, incoming.state, joined).map((finalizer) =>
          finalizer.exit === 'continue' ? { ...incoming, state: finalizer.state } : finalizer,
        ),
      )
    }
    if (
      ts.isEmptyStatement(node) ||
      ts.isTypeAliasDeclaration(node) ||
      ts.isInterfaceDeclaration(node) ||
      ts.isFunctionDeclaration(node)
    )
      return [this.#normal(state)]
    return this.#opaqueStatement(node, state)
  }

  #runtimeParameters(body: Callable): readonly ts.Identifier[] {
    const cached = this.#formals.get(body)
    if (cached) return cached
    const parameters: ts.Identifier[] = []
    const symbols = new Set<ts.Symbol>()
    for (const parameter of body.parameters) {
      const { name, initializer, dotDotDotToken } = parameter
      if (!ts.isIdentifier(name) || initializer || dotDotDotToken) throw new Unknown(parameter)
      // TypeScript erases the explicit receiver annotation.
      if (name.text === 'this' && parameter === body.parameters[0]) continue
      const symbol = this.#symbol(name)
      if (!symbol) throw new Unknown(parameter)
      parameters.push(name)
      symbols.add(symbol)
    }
    if (symbols.size && !bindingsAreStable(body, symbols, this.provenance)) throw new Unknown(body)
    this.#formals.set(body, parameters)
    return parameters
  }

  #body(
    body: Callable,
    args: readonly Value[],
    state: State,
    joined: boolean,
    invocation?: { readonly target: Closure; readonly site: ts.CallExpression },
  ): Exit[] {
    if (this.#active.has(body) || this.#active.size >= 24) {
      throw new Unknown(body, 'analysis-limitation')
    }
    if (
      !body.body ||
      (!ts.isArrowFunction(body) && !esModule(body)) ||
      ('asteriskToken' in body && body.asteriskToken)
    ) {
      throw new Unknown(body)
    }
    const parameters = this.#runtimeParameters(body)
    if (args.slice(parameters.length).some((value) => this.#carries(value, state))) {
      throw new Unknown(body)
    }
    this.#active.add(body)
    if (this.certificate && asyncFunction(body)) this.certificate.reject()
    const frame = {}
    this.certificate?.enter(frame, invocation?.site ?? body, invocation?.target)
    try {
      state = { ...state, frames: new Map(state.frames).set(body, frame) }
      if (ts.isFunctionExpression(body) && body.name) {
        // The inner name refers to the same closure even when its outer alias is different.
        state = this.#bind(state, body.name, this.#closure(body, state))
      }
      for (const [index, parameter] of parameters.entries()) {
        state = this.#bind(state, parameter, args[index] ?? ordinary)
      }
      if (ts.isBlock(body.body)) return this.#block(body.body.statements, state, joined)
      return this.#expression(body.body, state, joined).map((entry) => {
        if (entry.exit === 'throw') return entry
        const { state, value } = entry
        if (this.certificate && value.kind === 'closure' && this.#carries(value, state))
          this.certificate.reject()
        return { exit: 'return', state, value }
      })
    } finally {
      this.certificate?.leave(frame, body)
      this.#active.delete(body)
    }
  }

  analyze(callback: Callback): ContinuationAnalysis {
    if (!ts.isArrowFunction(callback)) return this.#unknown(callback, 'outside-profile')
    try {
      const input = subject()
      const args = callback.parameters.length > 1 ? [input, next] : [input]
      const initial: State = {
        frames: new Map(),
        slots: new Map(),
        constraints: new Map(),
        via: [],
        openPremises: [],
      }
      const paths = this.#body(callback, args, initial, true)
      const escaped = paths.find(({ value, state }) => this.#carries(value, state))
      if (this.#possibleRepeat) {
        return this.#unknown(this.#possibleRepeat.attempts[1].site, 'precision-limitation')
      }
      if (escaped) return this.#unknown(callback, 'outside-profile')
      return {
        verdict: 'verified',
        upperBound: this.#used ? 1 : 0,
        helperCalls: this.#helpers.size,
      }
    } catch (error) {
      if (error instanceof Repeated) {
        return { verdict: 'refuted', witness: error.sites }
      }
      if (error instanceof Unknown) return this.#unknown(error.at, error.reason)
      throw error
    }
  }

  #unknown(at: ts.Node, reason: ContinuationStopReason): ContinuationAnalysis {
    const candidate = this.#possibleRepeat
    return { verdict: 'unknown', at, reason, ...(candidate && { candidate }) }
  }

  #used = false
}

/** Analyze the exact invocation continuation through its authenticated source callback. */
export function analyzeOrderedContinuation(
  callback: Callback,
  provenance: NativeProvenance,
  unwrap: (node: ts.Expression) => ts.Expression,
  certificate?: EffectCertificateRecorder,
): ContinuationAnalysis {
  if (certificate && (!ts.isArrowFunction(callback) || asyncFunction(callback))) certificate.reject()
  return new AffineAnalysis(provenance, unwrap, certificate).analyze(callback)
}
