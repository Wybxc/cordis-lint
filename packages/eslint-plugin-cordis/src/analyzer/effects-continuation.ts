import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { constInitializer, type NativeProvenance } from './native-provenance.js'
import { bindingsAreStable, literalTruth } from './effects-reachability.js'
import {
  PlainRecordSyntax,
  simpleBindings,
  staticMember,
  valueSymbol,
  type PlainRecord,
} from './plain-record.js'

export type ContinuationAnalysis =
  | { readonly verdict: 'verified'; readonly upperBound: 0 | 1; readonly helperCalls: number }
  | {
      readonly verdict: 'refuted'
      readonly witness: readonly ts.Node[]
    }
  | {
      readonly verdict: 'unknown'
      readonly at: ts.Node
      readonly candidate?: ContinuationCandidate
    }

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
type RecordField = { readonly kind: 'next' } | { readonly kind: 'ordinary'; readonly truth?: boolean }
type Value =
  | RecordField
  | PlainRecord<RecordField>
  | {
      readonly kind: 'closure'
      readonly body: Callable
      readonly environment: ReadonlyMap<ts.Symbol, Value>
    }

type State = {
  readonly environment: ReadonlyMap<ts.Symbol, Value>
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

class Unknown extends Error {
  constructor(readonly at: ts.Node) {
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

function constLocal(node: ts.Node | undefined): node is ts.VariableDeclaration {
  return (
    !!node &&
    ts.isVariableDeclaration(node) &&
    ts.isVariableDeclarationList(node.parent) &&
    (node.parent.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const
  )
}

function within(node: ts.Node, scope: ts.Node): boolean {
  for (let current: ts.Node | undefined = node; current; current = current.parent) {
    if (current === scope) return true
  }
  return false
}

/** TypeScript classifies the runtime base of a class as a type node. */
function classBase(node: ts.Node): ts.Expression | undefined {
  if (
    ts.isExpressionWithTypeArguments(node) &&
    ts.isHeritageClause(node.parent) &&
    node.parent.token === ts.SyntaxKind.ExtendsKeyword &&
    ts.isClassLike(node.parent.parent)
  ) {
    return node.expression
  }
}

class AffineAnalysis {
  readonly #active = new Set<Callable>()
  readonly #helpers = new Set<ts.CallExpression>()
  readonly #functionBindings = new Map<ts.Symbol, boolean>()
  readonly #formals = new WeakMap<Callable, readonly ts.Identifier[]>()
  #budget = 8192
  #possibleRepeat?: ContinuationCandidate
  readonly #records: PlainRecordSyntax

  constructor(
    readonly provenance: NativeProvenance,
    readonly unwrap: (node: ts.Expression) => ts.Expression,
  ) {
    this.#records = new PlainRecordSyntax(provenance)
  }

  #tick(node: ts.Node): void {
    if (--this.#budget < 0) throw new Unknown(node)
  }

  #symbol(node: ts.Identifier): ts.Symbol | undefined {
    return valueSymbol(node, this.provenance)
  }

  #bind(state: State, name: ts.Identifier, value: Value): State {
    const target = this.#symbol(name)
    if (!target) throw new Unknown(name)
    return { ...state, environment: new Map(state.environment).set(target, value) }
  }

  #uncertain(state: State, premise: ContinuationOpenPremise): State {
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

  #containsAuthority(
    node: ts.Node,
    environment: ReadonlyMap<ts.Symbol, Value>,
    scanned = new Set<ts.Node>(),
    depth = 0,
  ): boolean {
    if (scanned.has(node)) return false
    const base = classBase(node)
    if (base) return this.#containsAuthority(base, environment, scanned)
    if (ts.isTypeNode(node)) return false
    if (depth > 128) throw new Unknown(node)
    scanned.add(node)
    this.#tick(node)
    this.#guard(node)
    if (ts.isIdentifier(node)) {
      const symbol = this.#symbol(node)
      const value = symbol && environment.get(symbol)
      if (value && this.#carriesRecord(value)) return true
      if (value?.kind === 'closure') {
        return this.#containsAuthority(
          value.body,
          new Map([...value.environment, ...environment]),
          scanned,
        )
      }
      const declaration = symbol?.valueDeclaration
      if (!value && declaration && [...this.#active].some((active) => within(declaration, active))) {
        const initial = constInitializer(symbol)
        if (initial && this.#containsAuthority(initial, environment, scanned, depth + 1)) return true
        if (
          ts.isFunctionDeclaration(declaration) &&
          declaration.body &&
          this.#containsAuthority(declaration.body, environment, scanned, depth + 1)
        )
          return true
      }
    }
    return (
      ts.forEachChild(node, (child) =>
        this.#containsAuthority(child, environment, scanned, depth + 1) ? true : undefined,
      ) ?? false
    )
  }

  #carriesRecord(value: Value): boolean {
    return (
      value.kind === 'next' ||
      (value.kind === 'record' && [...value.fields.values()].some(({ kind }) => kind === 'next'))
    )
  }

  #carries(value: Value, state: State): boolean {
    return (
      this.#carriesRecord(value) ||
      (value.kind === 'closure' &&
        this.#containsAuthority(value.body, new Map([...value.environment, ...state.environment])))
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
      const base = classBase(node)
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
            !(constLocal(expression.parent) && expression.parent.initializer === expression)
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
      const local = state.environment.get(symbol)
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
        return { kind: 'closure', body: declaration, environment: state.environment }
      }
      if (!constLocal(declaration)) break
      // Active-region consts enter the environment only as their initializer runs.
      if ([...this.#active].some((active) => within(declaration, active))) break
      if (!declaration.initializer) break
      input = this.unwrap(declaration.initializer)
    }
    return callable(input) && input.body
      ? { kind: 'closure', body: input, environment: state.environment }
      : ordinary
  }

  #normal(state: State, value = ordinary): Evaluated {
    return { exit: 'continue', state, value }
  }

  #throw(state: State): Threw {
    return { exit: 'throw', state, value: ordinary }
  }

  #opaqueState(node: ts.Node, state: State): State {
    if (this.#containsAuthority(node, state.environment)) throw new Unknown(node)
    return this.#uncertain(state, 'opaque-evaluation')
  }

  #hasLocalStatement(node: ts.Node, matches: (node: ts.Node) => boolean, depth = 0): boolean {
    this.#tick(node)
    if (depth > 128) throw new Unknown(node)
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
        const value = symbol && state.environment.get(symbol)
        if (value?.kind !== 'next') return
        fields.set(key, value)
      } else {
        const truth = literalTruth(initializer)
        if (truth === undefined) return
        fields.set(key, { kind: 'ordinary', truth })
      }
    }
    return { kind: 'record', fields }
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
    const value = symbol && state.environment.get(symbol)
    if (value?.kind === 'record') return value.fields.get(access.key)
  }

  #constBinding(name: ts.BindingName, value: Value, state: State): State {
    if (ts.isIdentifier(name)) return this.#bind(state, name, value)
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
      const value = symbol && state.environment.get(symbol)
      if (value) return result(value)
      const identified = this.#callee(node, state)
      const abstract = this.#uncertain(state, 'opaque-evaluation')
      return [this.#normal(abstract, identified), this.#throw(abstract)]
    }
    if (ts.isObjectLiteralExpression(node)) {
      const record = this.#literalRecord(node, state)
      if (record) return result(record)
    }
    const projected = this.#recordProjection(node, state)
    if (projected) return result(projected)
    if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) {
      return result({ kind: 'closure', body: node, environment: state.environment })
    }
    if (node.kind === ts.SyntaxKind.TrueKeyword) return result({ kind: 'ordinary', truth: true })
    if (node.kind === ts.SyntaxKind.FalseKeyword || node.kind === ts.SyntaxKind.NullKeyword) {
      return result({ kind: 'ordinary', truth: false })
    }
    if (ts.isStringLiteralLike(node)) return result({ kind: 'ordinary', truth: !!node.text })
    if (ts.isNumericLiteral(node)) return result({ kind: 'ordinary', truth: !!Number(node.text) })
    if (ts.isVoidExpression(node)) {
      return this.#expression(node.expression, state).map((entry) =>
        entry.exit === 'throw' ? entry : this.#normal(entry.state, { kind: 'ordinary', truth: false }),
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
        return this.#normal(state, {
          kind: 'ordinary',
          truth: value.kind === 'ordinary' && value.truth !== undefined ? !value.truth : undefined,
        })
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
    return this.#expression(condition, state).flatMap((entry) => {
      if (entry.exit === 'throw') return [onThrow(entry)]
      const { state, value } = entry
      if (this.#carries(value, state)) throw new Unknown(condition)
      if (value.kind === 'ordinary' && value.truth !== undefined) return execute(value.truth, state)
      const branch = this.#uncertain(state, 'branch-outcome')
      return [...execute(true, branch), ...execute(false, branch)]
    })
  }

  #call(node: ts.CallExpression, state: State, joined: boolean): Result[] {
    // A spread expression can occupy any number of runtime argument slots.
    if (node.arguments.some(ts.isSpreadElement)) return this.#opaqueExpression(node, state)
    const callee = this.unwrap(node.expression)
    const projected = this.#recordProjection(callee, state)
    const target = projected ?? this.#callee(node.expression, state)
    if (target.kind === 'ordinary' && this.#containsAuthority(node.expression, state.environment)) {
      throw new Unknown(node.expression)
    }
    const name = ts.isIdentifier(callee) ? this.#symbol(callee) : undefined
    const initialized =
      target.kind !== 'ordinary' &&
      (projected !== undefined ||
        ts.isArrowFunction(callee) ||
        ts.isFunctionExpression(callee) ||
        (name !== undefined && state.environment.has(name)))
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
      if (args.some((value) => value.kind !== 'next' && this.#carries(value, state)))
        throw new Unknown(node)
      const borrowed = args.some((value) => value.kind === 'next')
      if (target.kind === 'next') {
        if (borrowed) throw new Unknown(node)
        const attempted = this.#rememberCall(state, node)
        return [this.#normal(attempted), this.#throw(this.#uncertain(attempted, 'forward-completion'))]
      }
      if (target.kind === 'closure' && (borrowed || this.#carries(target, state))) {
        const asynchronous = asyncFunction(target.body)
        if (asynchronous && !joined) throw new Unknown(node)
        this.#helpers.add(node)
        const entering = {
          ...state,
          environment: new Map([...target.environment, ...state.environment]),
          via: [...state.via, node],
        }
        return this.#body(target.body, args, entering, joined).flatMap((exit): Result[] => {
          const restored = { ...exit.state, environment: state.environment, via: state.via }
          if (exit.exit === 'throw') {
            if (!asynchronous) return [this.#throw(restored)]
            // A rejected async helper returns a promise. At a joined call
            // site it may be returned or awaited by the surrounding code.
            const pending = this.#uncertain(restored, 'helper-rejection')
            return [this.#normal(pending), this.#throw(pending)]
          }
          if (asynchronous && this.#carries(exit.value, exit.state)) throw new Unknown(node)
          return [this.#normal(restored, exit.exit === 'return' ? exit.value : ordinary)]
        })
      }
      if (borrowed) throw new Unknown(node)
      const abstract = this.#uncertain(state, 'opaque-evaluation')
      return [this.#normal(abstract), this.#throw(abstract)]
    })
  }

  #block(statements: readonly ts.Statement[], state: State, joined: boolean): Exit[] {
    let paths: Exit[] = [this.#normal(state)]
    for (const statement of statements) {
      paths = paths.flatMap((path) =>
        path.exit === 'continue' ? this.#statement(statement, path.state, joined) : [path],
      )
      if (paths.length > 64) throw new Unknown(statement)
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
        if ((exit === 'throw' || value.kind === 'closure') && this.#carries(value, state))
          throw new Unknown(node)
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
      const finallyBlock = node.finallyBlock
      if (this.#containsAuthority(finallyBlock, state.environment)) throw new Unknown(finallyBlock)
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

  #body(body: Callable, args: readonly Value[], state: State, joined: boolean): Exit[] {
    if (
      !body.body ||
      this.#active.has(body) ||
      this.#active.size >= 24 ||
      (!ts.isArrowFunction(body) && !esModule(body)) ||
      ('asteriskToken' in body && body.asteriskToken)
    ) {
      throw new Unknown(body)
    }
    const parameters = this.#runtimeParameters(body)
    if (args.slice(parameters.length).some((value) => value.kind === 'next')) throw new Unknown(body)
    this.#active.add(body)
    try {
      if (ts.isFunctionExpression(body) && body.name) {
        // The inner name refers to the same closure even when its outer alias is different.
        state = this.#bind(state, body.name, {
          kind: 'closure',
          body,
          environment: state.environment,
        })
      }
      for (const [index, parameter] of parameters.entries()) {
        state = this.#bind(state, parameter, args[index] ?? ordinary)
      }
      if (ts.isBlock(body.body)) return this.#block(body.body.statements, state, joined)
      return this.#expression(body.body, state, joined).map((entry) => {
        if (entry.exit === 'throw') return entry
        const { state, value } = entry
        if (value.kind === 'closure' && this.#carries(value, state)) throw new Unknown(body)
        return { exit: 'return', state, value }
      })
    } finally {
      this.#active.delete(body)
    }
  }

  analyze(callback: Callback): ContinuationAnalysis {
    if (!ts.isArrowFunction(callback)) return { verdict: 'unknown', at: callback }
    try {
      const args = callback.parameters.length > 1 ? [ordinary, next] : [ordinary]
      const initial: State = { environment: new Map(), via: [], openPremises: [] }
      const paths = this.#body(callback, args, initial, true)
      const escaped = paths.find(({ value, state }) => this.#carries(value, state))
      if (escaped || this.#possibleRepeat) {
        return this.#unknown(this.#possibleRepeat?.attempts[1].site ?? callback)
      }
      return {
        verdict: 'verified',
        upperBound: this.#used ? 1 : 0,
        helperCalls: this.#helpers.size,
      }
    } catch (error) {
      if (error instanceof Repeated) {
        return { verdict: 'refuted', witness: error.sites }
      }
      if (error instanceof Unknown) return this.#unknown(error.at)
      throw error
    }
  }

  #unknown(at: ts.Node): ContinuationAnalysis {
    const candidate = this.#possibleRepeat
    return { verdict: 'unknown', at, ...(candidate && { candidate }) }
  }

  #used = false
}

/** Analyze the exact invocation continuation through its authenticated source callback. */
export function analyzeOrderedContinuation(
  callback: Callback,
  provenance: NativeProvenance,
  unwrap: (node: ts.Expression) => ts.Expression,
): ContinuationAnalysis {
  return new AffineAnalysis(provenance, unwrap).analyze(callback)
}
