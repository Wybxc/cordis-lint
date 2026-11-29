import { createHash } from 'node:crypto'
import ts from 'typescript'
import { asyncOwnershipSites, type ResolvedAsyncValue } from './effects-async.js'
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

type OwnedFork = Extract<
  ReturnType<typeof asyncOwnershipSites>[number],
  { verdict: 'verified'; ownership: 'framework-child' }
>

function sameCalls(left: readonly ts.CallExpression[], right: readonly ts.CallExpression[]): boolean {
  return left.length === right.length && left.every((call, index) => call === right[index])
}

function enclosingArrow(node: ts.Node): ts.ArrowFunction | undefined {
  for (let ancestor = node.parent; ancestor; ancestor = ancestor.parent) {
    if (ts.isFunctionLike(ancestor)) return ts.isArrowFunction(ancestor) ? ancestor : undefined
  }
}

function terminalCall(input: ts.Expression): ts.Expression {
  let node = unwrap(input)
  while (ts.isAwaitExpression(node) || ts.isVoidExpression(node)) node = unwrap(node.expression)
  return node
}

/**
 * Check that the observed fork is the sole terminal call along a closed
 * prefix. Ownership and aliases come from the source analysis. This check
 * establishes that evaluating the checked prefix does not first run opaque
 * code, invoke a getter, or skip the claimed source call.
 */
function checkClosedFork(
  root: ts.ArrowFunction,
  fact: OwnedFork,
  values: ReadonlyMap<ts.Expression, readonly ResolvedAsyncValue[]>,
  checker: ts.TypeChecker,
): void {
  const initialized = new Set<ts.Symbol>()
  function initialize(node: ts.Identifier): void {
    const symbol = checker.getSymbolAtLocation(node)
    if (!symbol || initialized.has(symbol))
      throw new Unsupported(node, 'Expected a unique initialized local binding.')
    initialized.add(symbol)
  }

  const sites = [...fact.helpers, fact.node]
  for (const [index, site] of sites.entries()) {
    const body = enclosingArrow(site)
    if (!body || (index === 0 && body !== root) || !plainParameters(body)) {
      throw new Unsupported(site, 'Expected an exact straight-line arrow callback.')
    }
    const entered = sites.slice(0, index)
    const resolve = (input: ts.Expression) =>
      values.get(unwrap(input))?.find(({ helpers }) => sameCalls(helpers, entered))
    function checkValue(input: ts.Expression): void {
      const node = unwrap(input)
      if (primitive(node) || ts.isArrowFunction(node) || ts.isFunctionExpression(node)) return
      if (ts.isIdentifier(node)) {
        const symbol = checker.getSymbolAtLocation(node)
        if (symbol && initialized.has(symbol)) return
      } else if (resolve(node)) return
      throw new Unsupported(node, 'Evaluation before the fork needs separate value evidence.')
    }

    for (const parameter of body.parameters) initialize(parameter.name as ts.Identifier)
    let expression: ts.Expression | undefined
    if (!ts.isBlock(body.body)) {
      expression = body.body
    } else {
      for (const [position, statement] of body.body.statements.entries()) {
        if (ts.isVariableStatement(statement) && constant(statement.declarationList)) {
          for (const { name, initializer } of statement.declarationList.declarations) {
            if (!initializer) throw new Unsupported(name, 'Expected an initialized const.')
            checkValue(initializer)
            if (ts.isIdentifier(name)) {
              initialize(name)
              continue
            }
            const observed = resolve(initializer)
            if (!ts.isObjectBindingPattern(name)) {
              throw new Unsupported(name, 'Expected an exact local alias or plain record pattern.')
            }
            for (const field of name.elements) {
              const key = nameOf(field.propertyName ?? field.name)
              if (
                !key ||
                field.initializer ||
                field.dotDotDotToken ||
                !ts.isIdentifier(field.name) ||
                !(
                  (observed?.kind === 'scope' && key === 'withScope') ||
                  (observed?.kind === 'record' && observed.fields.includes(key))
                )
              ) {
                throw new Unsupported(field, 'Destructuring requires a checked own field.')
              }
              initialize(field.name)
            }
          }
          continue
        }
        const remaining = body.body.statements.slice(position + 1)
        if (ts.isReturnStatement(statement) && remaining.length === 0) {
          expression = statement.expression
        } else if (
          ts.isExpressionStatement(statement) &&
          (remaining.length === 0 ||
            (remaining.length === 1 &&
              ts.isReturnStatement(remaining[0]) &&
              (!remaining[0].expression || primitive(remaining[0].expression))))
        ) {
          expression = statement.expression
        }
        break
      }
    }
    if (
      !expression ||
      terminalCall(expression) !== site ||
      ts.isOptionalChain(site) ||
      site.arguments.some(ts.isSpreadElement)
    ) {
      throw new Unsupported(site, 'The observed call must terminate the checked source prefix.')
    }
    checkValue(site.expression)
    for (const argument of site.arguments) checkValue(argument)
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
      const registered = declarations.handlerEntry(expression, input.parameters[0])
      if (!registered || registered.callback !== handler || registered.scopeIndex !== 1) {
        throw new Unsupported(expression, 'Expected the exact registered invocation scope parameter.')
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
    const values = new Map<ts.Expression, ResolvedAsyncValue[]>()
    const facts = asyncOwnershipSites(selected.handler, scope, {
      program,
      provenance,
      typedWithScope: () => false,
      onResolvedValue(value) {
        const entries = values.get(value.node)
        if (entries) entries.push(value)
        else values.set(value.node, [value])
      },
    })
    const [fork] = facts
    if (
      facts.length !== 1 ||
      !fork ||
      fork.verdict !== 'verified' ||
      fork.ownership !== 'framework-child' ||
      fork.authority.root !== scope ||
      !fork.child
    ) {
      throw new Unsupported(
        selected.handler,
        'Expected a single verified child scope owned by this registered invocation.',
      )
    }
    checkClosedFork(selected.handler, fork, values, checker)
    const bindings = fork.authority.steps.map(({ kind }, index) =>
      Object.freeze({ kind, target: index + 1, source: index }),
    )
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
        site: at(fork.node),
        helpers: Object.freeze(fork.helpers.map(at)),
        word: Object.freeze({ bindings: Object.freeze(bindings), receiver: bindings.length }),
      }),
    }
  } catch (error) {
    if (error instanceof Unsupported)
      return { status: 'unknown', reason: error.message, at: at(error.node) }
    throw error
  }
}
