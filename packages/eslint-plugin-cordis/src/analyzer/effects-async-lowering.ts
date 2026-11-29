import { createHash } from 'node:crypto'
import ts from 'typescript'
import { asyncOwnershipSites } from './effects-async.js'
import { unwrap } from './effects-reachability.js'
import { effectDeclarations } from './effects-source.js'
import { NativeProvenance } from './native-provenance.js'
import type { SourceOccurrence } from './report.js'

export type AsyncScopeBinding = {
  readonly kind: 'alias' | 'with-scope'
  readonly target: number
  readonly source: number
}
export interface AsyncScopeWord {
  readonly bindings: readonly AsyncScopeBinding[]
  readonly receiver: number
}
export interface AsyncScopeSourceEvidence {
  readonly profile: 'cordis-async-source-v1'
  readonly sourceSha256: string
  readonly component: SourceOccurrence
  readonly componentExport?: string
  readonly activation: SourceOccurrence
  readonly registrationCount: number
  readonly registration: {
    readonly ordinal: number
    readonly member: string
    readonly service: SourceOccurrence
    readonly at: SourceOccurrence
    readonly handler: SourceOccurrence
    readonly scopeParameter: SourceOccurrence
  }
  readonly site: SourceOccurrence
  readonly helpers: readonly SourceOccurrence[]
  readonly word: AsyncScopeWord
}
export type AsyncScopeSourceCandidate =
  | { readonly status: 'candidate'; readonly evidence: AsyncScopeSourceEvidence }
  | { readonly status: 'unknown'; readonly reason: string; readonly at?: SourceOccurrence }

class Unsupported extends Error {
  constructor(
    readonly node: ts.Node,
    reason: string,
  ) {
    super(reason)
  }
}

function at(node: ts.Node): SourceOccurrence {
  const file = node.getSourceFile()
  const offset = node.getStart(file)
  const { line, character } = file.getLineAndCharacterOfPosition(offset)
  return Object.freeze({ file: file.fileName, offset, line: line + 1, column: character + 1 })
}

function constant(list: ts.Node): boolean {
  return (
    ts.isVariableDeclarationList(list) && (list.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const
  )
}

function plainParameters(node: ts.ArrowFunction): boolean {
  return node.parameters.every(
    ({ name, initializer, dotDotDotToken }) => ts.isIdentifier(name) && !initializer && !dotDotDotToken,
  )
}

function nameOf(node: ts.PropertyName | ts.BindingName): string | undefined {
  if (ts.isIdentifier(node) || ts.isStringLiteral(node)) return node.text
}

type Authority = { readonly kind: 'scope' | 'method'; readonly slot: number }
type Closure = {
  readonly kind: 'closure'
  readonly node: ts.ArrowFunction
  readonly environment: Environment
}
type Value = Authority | Closure
type Environment = ReadonlyMap<ts.Symbol, Value>

class CallbackLowering {
  readonly bindings: AsyncScopeBinding[] = []
  readonly #active = new Set<ts.ArrowFunction>()
  #budget = 1024

  constructor(readonly provenance: NativeProvenance) {}

  #binding(kind: AsyncScopeBinding['kind'], source: number): number {
    const target = this.bindings.length + 1
    this.bindings.push(Object.freeze({ kind, target, source }))
    return target
  }

  #value(input: ts.Expression, environment: Environment): Value {
    if (--this.#budget < 0) throw new Unsupported(input, 'The async source fragment exceeds its bound.')
    const node = unwrap(input)
    if (ts.isIdentifier(node)) {
      const symbol = this.provenance.symbol(node)
      const value = symbol && environment.get(symbol)
      if (value) return value
    }
    if (ts.isArrowFunction(node)) return { kind: 'closure', node, environment: new Map(environment) }
    if (
      ts.isPropertyAccessExpression(node) &&
      !ts.isOptionalChain(node) &&
      node.name.text === 'withScope'
    ) {
      const scope = this.#value(node.expression, environment)
      if (scope.kind === 'scope')
        return { kind: 'method', slot: this.#binding('with-scope', scope.slot) }
    }
    throw new Unsupported(node, 'The source value is outside the local scope/method/closure fragment.')
  }

  #bind(name: ts.Identifier, value: Value, environment: Map<ts.Symbol, Value>): void {
    const symbol = this.provenance.symbol(name)
    if (!symbol) throw new Unsupported(name, 'The source binding has no exact compiler identity.')
    environment.set(
      symbol,
      value.kind === 'closure'
        ? value
        : {
            kind: value.kind,
            slot: this.#binding('alias', value.slot),
          },
    )
  }

  #local(declaration: ts.VariableDeclaration, environment: Map<ts.Symbol, Value>): void {
    if (!declaration.initializer) throw new Unsupported(declaration, 'Expected an initialized const.')
    const value = this.#value(declaration.initializer, environment)
    const { name } = declaration
    if (ts.isIdentifier(name)) return this.#bind(name, value, environment)
    if (ts.isObjectBindingPattern(name) && value.kind === 'scope' && name.elements.length === 1) {
      const [entry] = name.elements
      if (
        !entry.initializer &&
        !entry.dotDotDotToken &&
        ts.isIdentifier(entry.name) &&
        nameOf(entry.propertyName ?? entry.name) === 'withScope'
      ) {
        return this.#bind(
          entry.name,
          {
            kind: 'method',
            slot: this.#binding('with-scope', value.slot),
          },
          environment,
        )
      }
    }
    throw new Unsupported(name, 'Expected an exact scope or method alias.')
  }

  #terminal(
    input: ts.Expression,
    environment: Environment,
    helpers: readonly ts.CallExpression[],
  ): {
    readonly site: ts.CallExpression
    readonly helpers: readonly ts.CallExpression[]
    readonly receiver: number
  } {
    const node = unwrap(input)
    if (ts.isAwaitExpression(node) || ts.isVoidExpression(node)) {
      return this.#terminal(node.expression, environment, helpers)
    }
    if (
      !ts.isCallExpression(node) ||
      ts.isOptionalChain(node) ||
      node.arguments.some(ts.isSpreadElement)
    ) {
      throw new Unsupported(node, 'Expected one terminal, non-optional call to start owned work.')
    }
    const callee = this.#value(node.expression, environment)
    const args = node.arguments.map((argument) => this.#value(argument, environment))
    if (callee.kind === 'method' && args.length === 1 && args[0].kind === 'closure') {
      return { site: node, receiver: callee.slot, helpers }
    }
    if (
      callee.kind !== 'closure' ||
      !plainParameters(callee.node) ||
      callee.node.parameters.length !== args.length ||
      helpers.length >= 12 ||
      ts.getModifiers(callee.node)?.some((modifier) => modifier.kind === ts.SyntaxKind.AsyncKeyword)
    ) {
      throw new Unsupported(node, 'Expected a known synchronous helper or the exact withScope method.')
    }
    const frame = new Map(callee.environment)
    for (const [index, parameter] of callee.node.parameters.entries()) {
      this.#bind(parameter.name as ts.Identifier, args[index], frame)
    }
    return this.body(callee.node, frame, [...helpers, node])
  }

  body(
    callback: ts.ArrowFunction,
    environment: Map<ts.Symbol, Value>,
    helpers: readonly ts.CallExpression[] = [],
  ) {
    if (this.#active.has(callback))
      throw new Unsupported(callback, 'Recursive helper calls are opaque.')
    this.#active.add(callback)
    try {
      if (!ts.isBlock(callback.body)) return this.#terminal(callback.body, environment, helpers)
      for (const [index, statement] of callback.body.statements.entries()) {
        if (ts.isVariableStatement(statement) && constant(statement.declarationList)) {
          for (const item of statement.declarationList.declarations) this.#local(item, environment)
          continue
        }
        const remaining = callback.body.statements.slice(index + 1)
        const expression =
          ts.isReturnStatement(statement) && remaining.length === 0
            ? statement.expression
            : ts.isExpressionStatement(statement) &&
                (remaining.length === 0 ||
                  (remaining.length === 1 &&
                    ts.isReturnStatement(remaining[0]) &&
                    (!remaining[0].expression || primitive(remaining[0].expression))))
              ? statement.expression
              : undefined
        if (expression) return this.#terminal(expression, environment, helpers)
        throw new Unsupported(
          statement,
          'The callback has effects or control flow outside the sealed source fragment.',
        )
      }
      throw new Unsupported(callback, 'The callback has no owned child call.')
    } finally {
      this.#active.delete(callback)
    }
  }
}

function primitive(input: ts.Expression): boolean {
  const node = unwrap(input)
  return (
    ts.isStringLiteralLike(node) ||
    (ts.isNumericLiteral(node) && Number.isFinite(Number(node.text))) ||
    node.kind === ts.SyntaxKind.TrueKeyword ||
    node.kind === ts.SyntaxKind.FalseKeyword ||
    node.kind === ts.SyntaxKind.NullKeyword
  )
}

function directMember(input: ts.Expression, receiver: ts.Symbol, provenance: NativeProvenance) {
  const node = unwrap(input)
  if (
    ts.isPropertyAccessExpression(node) &&
    !ts.isOptionalChain(node) &&
    ts.isIdentifier(unwrap(node.expression)) &&
    provenance.symbol(unwrap(node.expression)) === receiver
  )
    return node.name.text
}

/**
 * Inspect an actual owned-child fact for one local const identifier and one
 * zero-based activation registration ordinal. A candidate records source
 * authority through a closed prefix. Matching that prefix with emitted code
 * and a successful runtime admission requires separate evidence.
 */
export function inspectAsyncSourceWitness(
  program: ts.Program,
  source: ts.SourceFile,
  { component, registration }: { readonly component: string; readonly registration: number },
): AsyncScopeSourceCandidate {
  try {
    if (
      program.getSourceFile(source.fileName) !== source ||
      !Number.isSafeInteger(registration) ||
      registration < 0
    ) {
      throw new Unsupported(
        source,
        'Expected an exact Program source and nonnegative registration ordinal.',
      )
    }
    const error = ts
      .getPreEmitDiagnostics(program)
      .find((item) => item.category === ts.DiagnosticCategory.Error)
    if (error) throw new Unsupported(source, 'The TypeScript project must compile before lowering.')
    const checker = program.getTypeChecker()
    const provenance = new NativeProvenance(checker)
    const declarations = effectDeclarations(program)
    const statement = source.statements.find(
      (node): node is ts.VariableStatement =>
        ts.isVariableStatement(node) &&
        constant(node.declarationList) &&
        node.declarationList.declarations.some(
          ({ name }) => ts.isIdentifier(name) && name.text === component,
        ),
    )
    const binding = statement?.declarationList.declarations.find(
      ({ name }) => nameOf(name) === component,
    )
    const name = binding?.name
    const factory = name && ts.isIdentifier(name) && declarations.singleton(name)
    if (!factory || factory.getSourceFile() !== source || declarations.kind(factory) !== 'component') {
      throw new Unsupported(
        name ?? source,
        'Expected an installed Cordis component at a module-local singleton.',
      )
    }
    const input = factory.arguments[1] && unwrap(factory.arguments[1])
    if (
      !input ||
      !ts.isArrowFunction(input) ||
      !plainParameters(input) ||
      input.parameters.length !== 1 ||
      !ts.isBlock(input.body)
    ) {
      throw new Unsupported(input || factory, 'Expected an inline straight-line activation.')
    }
    const proof = declarations.activation(factory)
    if (
      !proof.complete ||
      !proof.synchronous ||
      proof.effectUpperBound !== input.body.statements.length ||
      proof.effectLimit === undefined ||
      proof.effectUpperBound > proof.effectLimit
    ) {
      throw new Unsupported(
        input,
        'The activation must have a closed source proof within its effect budget.',
      )
    }
    const activationScope = checker.getSymbolAtLocation(input.parameters[0].name)
    if (!activationScope) throw new Unsupported(input, 'The activation scope could not be resolved.')
    const registrations = []
    for (const statement of input.body.statements) {
      const expression = ts.isExpressionStatement(statement) && unwrap(statement.expression)
      if (!expression || !ts.isCallExpression(expression) || ts.isOptionalChain(expression)) {
        throw new Unsupported(
          statement,
          'Expected an unconditional provision or ordinary callback registration.',
        )
      }
      if (directMember(expression.expression, activationScope, provenance) === 'provide') {
        if (expression.arguments.length !== 1 || !declarations.singleton(expression.arguments[0])) {
          throw new Unsupported(expression, 'Expected provisioning of an immutable protocol.')
        }
        continue
      }
      const method = unwrap(expression.expression)
      const use = ts.isPropertyAccessExpression(method) && unwrap(method.expression)
      const service =
        use &&
        ts.isCallExpression(use) &&
        !ts.isOptionalChain(use) &&
        directMember(use.expression, activationScope, provenance) === 'use' &&
        use.arguments.length === 1 &&
        declarations.singleton(use.arguments[0])
      const callback = expression.arguments.at(-1)
      const handler = callback && unwrap(callback)
      if (
        !service ||
        !ts.isPropertyAccessExpression(method) ||
        !handler ||
        !ts.isArrowFunction(handler) ||
        !proof.handlers.has(handler) ||
        !expression.arguments.slice(0, -1).every(primitive)
      ) {
        throw new Unsupported(
          expression,
          'Registration must use an immutable protocol and inline ordinary handler.',
        )
      }
      registrations.push({ site: expression, member: method.name.text, service, handler })
    }
    const selected = registrations[registration]
    if (!selected) throw new Unsupported(input, 'No callback is registered at this source ordinal.')
    const scope = selected.handler.parameters[1]
    if (!scope || !plainParameters(selected.handler)) {
      throw new Unsupported(
        selected.handler,
        'Expected a simple handler with its invocation scope at argument two.',
      )
    }
    const symbol = checker.getSymbolAtLocation(scope.name)
    if (!symbol) throw new Unsupported(scope, 'The invocation scope could not be resolved.')
    const lowering = new CallbackLowering(provenance)
    const lowered = lowering.body(selected.handler, new Map([[symbol, { kind: 'scope', slot: 0 }]]))
    const facts = asyncOwnershipSites(selected.handler, scope, {
      program,
      provenance,
      typedWithScope: () => false,
    })
    if (
      facts.length !== 1 ||
      !facts.some(
        (fact) =>
          fact.verdict === 'verified' &&
          fact.ownership === 'framework-child' &&
          fact.node === lowered.site &&
          fact.helpers.length === lowered.helpers.length &&
          fact.helpers.every((helper, index) => helper === lowered.helpers[index]),
      )
    ) {
      throw new Unsupported(
        lowered.site,
        'The source word does not match one actual verified owned-child fact.',
      )
    }
    const componentExport = statement?.modifiers?.some(
      ({ kind }) => kind === ts.SyntaxKind.ExportKeyword,
    )
      ? component
      : undefined
    return {
      status: 'candidate',
      evidence: Object.freeze({
        profile: 'cordis-async-source-v1',
        sourceSha256: createHash('sha256').update(source.text).digest('hex'),
        component: at(factory),
        ...(componentExport && { componentExport }),
        activation: at(input),
        registrationCount: registrations.length,
        registration: Object.freeze({
          ordinal: registration,
          member: selected.member,
          service: at(selected.service),
          at: at(selected.site),
          handler: at(selected.handler),
          scopeParameter: at(scope),
        }),
        site: at(lowered.site),
        helpers: Object.freeze(lowered.helpers.map(at)),
        word: Object.freeze({ bindings: Object.freeze(lowering.bindings), receiver: lowered.receiver }),
      }),
    }
  } catch (error) {
    if (error instanceof Unsupported)
      return { status: 'unknown', reason: error.message, at: at(error.node) }
    throw error
  }
}
