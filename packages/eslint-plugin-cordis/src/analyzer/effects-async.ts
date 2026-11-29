import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { immediateNodes, literalTruth, unwrap } from './effects-reachability.js'
import type { NativeProvenance } from './native-provenance.js'
import { PlainRecordSyntax, staticMember, valueSymbol, type PlainRecord } from './plain-record.js'

export type AsyncOwnership =
  | {
      readonly verdict: 'verified'
      readonly ownership: 'framework-child' | 'source-joined'
      readonly node: ts.CallExpression
      readonly helpers: readonly ts.CallExpression[]
    }
  | {
      readonly verdict: 'refuted'
      readonly node: ts.CallExpression
      readonly borrow: ts.Node
      readonly helpers: readonly ts.CallExpression[]
    }
  | {
      readonly verdict: 'unknown'
      readonly node: ts.CallExpression
      readonly helpers: readonly ts.CallExpression[]
    }

type Closure = Extract<Callback, ts.ArrowFunction | ts.FunctionExpression>
type Authority = 'scope' | 'withScope' | 'invocation-method' | 'facade'
type RecordField = { readonly kind: Exclude<Authority, 'facade'> | 'literal' }
type Value =
  | { readonly kind: Authority }
  | PlainRecord<RecordField>
  | { readonly kind: 'closure'; readonly callback: Closure; readonly environment: Environment }
type Environment = ReadonlyMap<ts.Symbol, Value>
type Consumption = 'joined' | 'discarded' | 'opaque'

interface Syntax {
  readonly program: ts.Program
  readonly provenance: NativeProvenance
  readonly typedWithScope: (call: ts.CallExpression) => boolean
  readonly providerScope?: boolean
}

const invocationMethods = new Set([
  'use',
  'self',
  'acquire',
  'emit',
  'dispatch',
  'withScope',
  'withPublication',
])

function closedParameterEntry(
  parameter: ts.ParameterDeclaration,
  argument: Value | undefined,
): boolean {
  if (parameter.initializer || parameter.dotDotDotToken) return false
  if (ts.isIdentifier(parameter.name)) return true
  if (argument?.kind !== 'scope' || !ts.isObjectBindingPattern(parameter.name)) return false
  return parameter.name.elements.every((part) => {
    if (part.initializer || part.dotDotDotToken || !ts.isIdentifier(part.name)) return false
    const key = part.propertyName ?? part.name
    return (
      (ts.isIdentifier(key) || ts.isStringLiteral(key)) &&
      (key.text === 'signal' || (key.text !== 'self' && invocationMethods.has(key.text)))
    )
  })
}

function within(node: ts.Node, ancestor: ts.Node): boolean {
  for (let cursor: ts.Node | undefined = node; cursor; cursor = cursor.parent) {
    if (cursor === ancestor) return true
  }
  return false
}

function isConst(list: ts.Node): boolean {
  return (
    ts.isVariableDeclarationList(list) && (list.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const
  )
}

function member(input: ts.Expression) {
  return staticMember(unwrap(input))
}

function inlineOrdinaryCallback(callback: Callback): callback is ts.FunctionExpression {
  if (!ts.isFunctionExpression(callback) || callback.asteriskToken) return false
  let expression: ts.Expression = callback
  while (ts.isExpression(expression.parent) && unwrap(expression.parent) === callback) {
    expression = expression.parent
  }
  return (
    ts.isCallExpression(expression.parent) &&
    expression.parent.arguments.some((argument) => argument === expression)
  )
}

/** Reject writes to the tracked bindings and dynamic lexical access in a bounded region. */
export function bindingsAreStable(
  region: ts.Node,
  symbols: ReadonlySet<ts.Symbol>,
  provenance: NativeProvenance,
  ordinary?: ts.FunctionExpression,
): boolean {
  const name = ordinary?.name
  const self = name && provenance.symbol(name)
  if (name && !self) return false
  function writes(node: ts.Node): boolean {
    if (ts.isIdentifier(node) && symbols.has(provenance.symbol(node)!)) return true
    if (ts.isShorthandPropertyAssignment(node)) {
      const symbol = provenance.checker.getShorthandAssignmentValueSymbol(node)
      if (symbol && symbols.has(symbol)) return true
    }
    return ts.forEachChild(node, (child) => (writes(child) ? true : undefined)) === true
  }
  let budget = 32768
  function visit(node: ts.Node): true | undefined {
    if (--budget < 0) return true
    if (ts.isTypeNode(node)) {
      return ts.isExpressionWithTypeArguments(node) ? visit(node.expression) : undefined
    }
    if (ordinary) {
      if (node.kind === ts.SyntaxKind.ThisKeyword || ts.isMetaProperty(node)) return true
      if (
        self &&
        ((ts.isIdentifier(node) && node !== name && provenance.symbol(node) === self) ||
          (ts.isShorthandPropertyAssignment(node) &&
            provenance.checker.getShorthandAssignmentValueSymbol(node) === self))
      ) {
        return true
      }
    }
    if (
      ts.isWithStatement(node) ||
      (ts.isIdentifier(node) && (node.text === 'eval' || node.text === 'arguments'))
    ) {
      return true
    }
    if (
      ts.isBinaryExpression(node) &&
      node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
      node.operatorToken.kind <= ts.SyntaxKind.LastAssignment &&
      writes(node.left)
    )
      return true
    if ((ts.isForInStatement(node) || ts.isForOfStatement(node)) && writes(node.initializer))
      return true
    if (
      (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
      (node.operator === ts.SyntaxKind.PlusPlusToken ||
        node.operator === ts.SyntaxKind.MinusMinusToken) &&
      writes(node.operand)
    )
      return true
    return ts.forEachChild(node, visit)
  }
  return !visit(region)
}

function asyncFunction(callback: Callback): boolean {
  return !!ts.getModifiers(callback)?.some((modifier) => modifier.kind === ts.SyntaxKind.AsyncKeyword)
}

class AnalysisLimit extends Error {}

class OwnershipSites {
  readonly #facts = new Map<string, AsyncOwnership>()
  readonly #active = new Set<Callback>()
  #fuel = 4096
  readonly #records: PlainRecordSyntax

  constructor(readonly syntax: Syntax) {
    this.#records = new PlainRecordSyntax(syntax.provenance)
  }

  #identifier(node: ts.Identifier, environment: Environment): Value | undefined {
    const symbol = valueSymbol(node, this.syntax.provenance)
    return symbol && environment.get(symbol)
  }

  #field(value: Value | undefined, field: string): Value | undefined {
    if (value?.kind === 'record') {
      const projected = value.fields.get(field)
      if (projected && projected.kind !== 'literal') return { kind: projected.kind }
    }
    if (
      value?.kind === 'scope' &&
      invocationMethods.has(field) &&
      (field !== 'self' || this.syntax.providerScope)
    ) {
      return { kind: field === 'withScope' ? 'withScope' : 'invocation-method' }
    }
  }

  #literalRecord(
    node: ts.ObjectLiteralExpression,
    environment: Environment,
  ): PlainRecord<RecordField> | undefined {
    const properties = this.#records.fields(node)
    if (!properties) return
    const fields = new Map<string, RecordField>()
    for (const { key, input } of properties) {
      const initializer = unwrap(input)
      if (--this.#fuel < 0) throw new AnalysisLimit()
      if (literalTruth(initializer) !== undefined) {
        fields.set(key, { kind: 'literal' })
        continue
      }
      let authority
      if (
        ts.isIdentifier(initializer) &&
        initializer.text !== 'eval' &&
        initializer.text !== 'arguments'
      ) {
        authority = this.#identifier(initializer, environment)
      } else {
        const access = staticMember(initializer)
        const receiver = access && unwrap(access.base)
        if (
          receiver &&
          ts.isIdentifier(receiver) &&
          this.#identifier(receiver, environment)?.kind === 'scope'
        ) {
          authority = this.#field({ kind: 'scope' }, access.key)
        }
      }
      if (
        !authority ||
        authority.kind === 'record' ||
        authority.kind === 'closure' ||
        authority.kind === 'facade'
      )
        return
      fields.set(key, { kind: authority.kind })
    }
    return { kind: 'record', fields }
  }

  #value(input: ts.Expression, environment: Environment): Value | undefined {
    const node = unwrap(input)
    if (ts.isIdentifier(node)) return this.#identifier(node, environment)
    if (ts.isObjectLiteralExpression(node)) return this.#literalRecord(node, environment)
    if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) {
      return { kind: 'closure', callback: node, environment }
    }
    const access = member(node)
    if (access) return this.#field(this.#value(access.base, environment), access.key)
    if (ts.isCallExpression(node) && !ts.isOptionalChain(node)) {
      const called = member(node.expression)
      if (
        called &&
        (called.key === 'use' || called.key === 'self') &&
        this.#field(this.#value(called.base, environment), called.key)?.kind === 'invocation-method'
      )
        return { kind: 'facade' }
    }
  }

  #bind(name: ts.BindingName, value: Value | undefined, environment: Map<ts.Symbol, Value>): void {
    if (ts.isIdentifier(name)) {
      const symbol = this.syntax.provenance.symbol(name)
      if (symbol && value) environment.set(symbol, value)
    } else if (ts.isObjectBindingPattern(name)) {
      for (const part of name.elements) {
        const property = part.propertyName ?? part.name
        if (
          !part.dotDotDotToken &&
          !part.initializer &&
          (ts.isIdentifier(property) || ts.isStringLiteral(property))
        ) {
          this.#bind(part.name, this.#field(value, property.text), environment)
        }
      }
    }
  }

  #global(name: string, input: ts.Expression): boolean {
    const node = unwrap(input)
    if (!ts.isIdentifier(node) || node.text !== name) return false
    const symbol = this.syntax.provenance.symbol(node)
    return (
      !!symbol?.declarations?.length &&
      symbol.declarations.every(
        (declaration) =>
          this.syntax.program.isSourceFileDefaultLibrary(declaration.getSourceFile()) ||
          this.syntax.provenance.fromPackage(declaration, '@types/node'),
      )
    )
  }

  #nativeScheduler(call: ts.CallExpression): 'promise' | 'callback' | undefined {
    const callee = unwrap(call.expression)
    if (this.#global('queueMicrotask', callee) && call.arguments.length === 1) return 'callback'
    if (
      this.#global('setTimeout', callee) &&
      call.arguments.length === 2 &&
      ts.isNumericLiteral(unwrap(call.arguments[1])) &&
      Number.isFinite(Number(unwrap(call.arguments[1]).getText()))
    ) {
      return 'callback'
    }
    const method = member(callee)
    const receiver = method && unwrap(method.base)
    if (
      !method ||
      method.key !== 'then' ||
      !receiver ||
      !ts.isCallExpression(receiver) ||
      ts.isOptionalChain(receiver) ||
      call.arguments.length !== 1 ||
      receiver.arguments.length !== 0
    )
      return
    const resolution = member(receiver.expression)
    const declaration = this.syntax.provenance.checker.getResolvedSignature(call)?.declaration
    if (
      resolution?.key === 'resolve' &&
      this.#global('Promise', resolution.base) &&
      declaration &&
      this.syntax.program.isSourceFileDefaultLibrary(declaration.getSourceFile())
    )
      return 'promise'
  }

  #capture(closure: Extract<Value, { kind: 'closure' }>, caller: Environment): ts.Node | undefined {
    const environment = new Map([...closure.environment, ...caller])
    const { callback } = closure
    let depth = 0
    const scan = (node: ts.Node): ts.Node | undefined => {
      if (--this.#fuel < 0 || depth > 128) throw new AnalysisLimit()
      if (ts.isTypeNode(node)) {
        if (ts.isExpressionWithTypeArguments(node)) return scan(node.expression)
        return
      }
      if (ts.isFunctionLike(node) || ts.isClassLike(node)) return
      if (ts.isCallExpression(node)) {
        const value = this.#value(node.expression, environment)
        if (value?.kind === 'withScope' || value?.kind === 'invocation-method') return node
        for (const input of node.arguments) {
          const argument = this.#value(input, environment)
          if (argument && argument.kind !== 'closure') return input
        }
      }
      depth++
      try {
        return ts.forEachChild(node, scan)
      } finally {
        depth--
      }
    }
    return scan(callback.body)
  }

  #closedArgument(input: ts.Expression, environment: Environment, callback: Closure): boolean {
    const node = unwrap(input)
    if (literalTruth(node) !== undefined || ts.isArrowFunction(node) || ts.isFunctionExpression(node)) {
      return true
    }
    if (!ts.isIdentifier(node)) return false
    if (this.#identifier(node, environment)) return true
    const declaration = valueSymbol(node, this.syntax.provenance)?.valueDeclaration
    if (
      !declaration ||
      declaration.getSourceFile() !== callback.getSourceFile() ||
      !ts.isVariableDeclaration(declaration) ||
      !declaration.initializer ||
      !isConst(declaration.parent) ||
      !ts.isVariableStatement(declaration.parent.parent) ||
      ts
        .getModifiers(declaration.parent.parent)
        ?.some(({ kind }) => kind === ts.SyntaxKind.DeclareKeyword) ||
      !ts.isSourceFile(declaration.parent.parent.parent)
    ) {
      return false
    }
    // Inside a later top-level variable initializer, an earlier const in the
    // same module has initialized. A hoisted function can run before that const.
    let boundary: ts.Node = callback
    while (boundary.parent && !ts.isSourceFile(boundary.parent)) boundary = boundary.parent
    return ts.isVariableStatement(boundary) && declaration.parent.parent.end <= boundary.pos
  }

  #exactDeferredCall(
    call: ts.CallExpression,
    closure: Extract<Value, { kind: 'closure' }>,
    caller: Environment,
  ): boolean {
    if (ts.isOptionalChain(call)) return false
    const environment = new Map([...closure.environment, ...caller])
    const target = this.#value(call.expression, environment)
    if (target?.kind === 'withScope') {
      if (call.arguments.length !== 1) return false
      const body = unwrap(call.arguments[0])
      return ts.isArrowFunction(body) || (ts.isFunctionExpression(body) && !body.asteriskToken)
    }
    return (
      target?.kind === 'invocation-method' &&
      call.arguments.every((argument) => this.#closedArgument(argument, environment, closure.callback))
    )
  }

  #record(fact: AsyncOwnership): void {
    const key = [...fact.helpers, fact.node].map((site) => site.pos).join('/')
    const current = this.#facts.get(key)
    if (current?.verdict === 'refuted') return
    if (current && current.verdict !== fact.verdict && fact.verdict !== 'refuted') {
      this.#facts.set(key, { verdict: 'unknown', node: fact.node, helpers: fact.helpers })
    } else this.#facts.set(key, fact)
  }

  #expr(
    input: ts.Expression,
    environment: Environment,
    consumption: Consumption,
    helpers: readonly ts.CallExpression[],
    detachedExit: boolean,
  ): void {
    if (--this.#fuel < 0) throw new AnalysisLimit()
    const node = unwrap(input)
    if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) return
    if (ts.isAwaitExpression(node) || ts.isVoidExpression(node)) {
      this.#expr(
        node.expression,
        environment,
        ts.isAwaitExpression(node) ? 'joined' : 'discarded',
        helpers,
        detachedExit,
      )
      return
    }
    if (ts.isConditionalExpression(node)) {
      const known = literalTruth(node.condition)
      this.#expr(node.condition, environment, 'opaque', helpers, false)
      if (known !== false)
        this.#expr(node.whenTrue, environment, consumption, helpers, detachedExit && known === true)
      if (known !== true)
        this.#expr(node.whenFalse, environment, consumption, helpers, detachedExit && known === false)
      return
    }
    if (ts.isCallExpression(node) && !ts.isOptionalChain(node)) {
      const target = this.#value(node.expression, environment)
      if (
        target?.kind === 'withScope' &&
        node.arguments.length === 1 &&
        !ts.isSpreadElement(node.arguments[0])
      ) {
        this.#record({ verdict: 'verified', ownership: 'framework-child', node, helpers })
      } else {
        const native = this.#nativeScheduler(node)
        const work = native && this.#value(node.arguments[0], environment)
        if (work && work.kind === 'closure') {
          const borrow = this.#capture(work, environment)
          if (borrow && native === 'promise' && consumption === 'joined') {
            this.#record({ verdict: 'verified', ownership: 'source-joined', node, helpers })
          } else if (
            borrow &&
            consumption === 'discarded' &&
            detachedExit &&
            !asyncFunction(work.callback) &&
            ts.isArrowFunction(work.callback) &&
            !ts.isBlock(work.callback.body) &&
            borrow === unwrap(work.callback.body) &&
            ts.isCallExpression(borrow) &&
            this.#exactDeferredCall(borrow, work, environment)
          ) {
            this.#record({ verdict: 'refuted', node, borrow, helpers })
          } else if (borrow) {
            this.#record({ verdict: 'unknown', node, helpers })
          }
        } else if (
          target?.kind === 'closure' &&
          !asyncFunction(target.callback) &&
          helpers.length < 12
        ) {
          const args = node.arguments.map((argument) => this.#value(argument, environment))
          if (!node.arguments.some(ts.isSpreadElement)) {
            this.#body(
              target.callback,
              args,
              new Map([...target.environment, ...environment]),
              consumption,
              [...helpers, node],
            )
          }
        }
        if (target?.kind !== 'closure' && this.syntax.typedWithScope(node)) {
          this.#record({ verdict: 'unknown', node, helpers })
        }
      }
    }
  }

  #block(
    block: ts.Block,
    incoming: Environment,
    result: Consumption,
    helpers: readonly ts.CallExpression[],
    knownSyncExit: boolean,
  ): void {
    let environment = new Map(incoming)
    let simplePrefix = knownSyncExit
    for (const [index, statement] of block.statements.entries()) {
      if (--this.#fuel < 0) throw new AnalysisLimit()
      if (ts.isVariableStatement(statement) && isConst(statement.declarationList)) {
        for (const item of statement.declarationList.declarations) {
          if (!item.initializer) continue
          this.#expr(item.initializer, environment, 'opaque', helpers, false)
          const value = this.#value(item.initializer, environment)
          if (!ts.isIdentifier(item.name) || !value || ts.isCallExpression(unwrap(item.initializer))) {
            simplePrefix = false
          }
          const next = new Map(environment)
          this.#bind(item.name, value, next)
          environment = next
        }
      } else if (ts.isReturnStatement(statement)) {
        if (statement.expression) this.#expr(statement.expression, environment, result, helpers, false)
        break
      } else if (ts.isThrowStatement(statement)) {
        this.#expr(statement.expression, environment, 'opaque', helpers, false)
        break
      } else if (ts.isExpressionStatement(statement)) {
        const tail = block.statements.slice(index + 1)
        const closes =
          tail.length === 0 ||
          (tail.length === 1 &&
            ts.isReturnStatement(tail[0]) &&
            (!tail[0].expression || literalTruth(tail[0].expression) !== undefined))
        this.#expr(statement.expression, environment, 'discarded', helpers, simplePrefix && closes)
        simplePrefix = false
      } else if (ts.isIfStatement(statement)) {
        const known = literalTruth(statement.expression)
        this.#expr(statement.expression, environment, 'opaque', helpers, false)
        if (known !== false && ts.isBlock(statement.thenStatement)) {
          this.#block(statement.thenStatement, environment, result, helpers, false)
        }
        if (known !== true && statement.elseStatement && ts.isBlock(statement.elseStatement)) {
          this.#block(statement.elseStatement, environment, result, helpers, false)
        }
        simplePrefix = false
      } else if (ts.isBlock(statement)) {
        this.#block(statement, environment, result, helpers, false)
        simplePrefix = false
      } else simplePrefix = false
    }
  }

  #unknownFrameworkSites(body: ts.ConciseBody, helpers: readonly ts.CallExpression[]): void {
    immediateNodes(body, (node) => {
      if (ts.isCallExpression(node) && this.syntax.typedWithScope(node)) {
        this.#record({ verdict: 'unknown', node, helpers })
      }
    })
  }

  #body(
    callback: Callback,
    args: readonly (Value | undefined)[],
    initial: Environment,
    result: Consumption,
    helpers: readonly ts.CallExpression[],
  ): void {
    if (!callback.body || this.#active.has(callback)) return
    const arrow = ts.isArrowFunction(callback)
    const ordinary = helpers.length === 0 && inlineOrdinaryCallback(callback) ? callback : undefined
    if (!arrow && !ordinary) {
      if (helpers.length === 0) this.#unknownFrameworkSites(callback.body, helpers)
      return
    }
    if (
      callback.parameters.some(
        ({ name, initializer, dotDotDotToken }) =>
          initializer || dotDotDotToken || (ts.isIdentifier(name) && name.text === 'this'),
      )
    ) {
      if (ordinary) this.#unknownFrameworkSites(callback.body, helpers)
      return
    }
    const environment = new Map(initial)
    for (const [index, parameter] of callback.parameters.entries()) {
      this.#bind(parameter.name, args[index], environment)
    }
    if (!bindingsAreStable(callback, new Set(environment.keys()), this.syntax.provenance, ordinary)) {
      this.#unknownFrameworkSites(callback.body, helpers)
      return
    }
    this.#active.add(callback)
    try {
      if (ts.isBlock(callback.body)) {
        this.#block(
          callback.body,
          environment,
          result,
          helpers,
          arrow &&
            helpers.length === 0 &&
            !asyncFunction(callback) &&
            callback.parameters.every((parameter, index) =>
              closedParameterEntry(parameter, args[index]),
            ),
        )
      } else this.#expr(callback.body, environment, result, helpers, false)
    } finally {
      this.#active.delete(callback)
    }
  }

  inspect(callback: Callback, parameter: ts.ParameterDeclaration): readonly AsyncOwnership[] {
    const args = callback.parameters.map((item): Value | undefined =>
      item === parameter ? { kind: 'scope' } : undefined,
    )
    try {
      this.#body(callback, args, new Map(), 'joined', [])
      return [...this.#facts.values()]
    } catch (error) {
      if (error instanceof AnalysisLimit) return []
      throw error
    }
  }
}

export function asyncOwnershipSites(
  callback: Callback,
  parameter: ts.ParameterDeclaration,
  syntax: Syntax,
): readonly AsyncOwnership[] {
  return new OwnershipSites(syntax).inspect(callback, parameter)
}
