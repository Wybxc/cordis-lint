import { createHash } from 'node:crypto'
import ts from 'typescript'
import { asyncOwnershipSites, type ResolvedAsyncValue } from './effects-async.js'
import { literalTruth, unwrap } from './effects-reachability.js'
import { effectDeclarations } from './effects-source.js'
import { NativeProvenance, precedingConst } from './native-provenance.js'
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
type UnknownSource = {
  readonly status: 'unknown'
  readonly reason: string
  readonly at?: SourceOccurrence
}

export type AsyncScopeSourceCandidate =
  { readonly status: 'candidate'; readonly evidence: AsyncScopeSourceEvidence } | UnknownSource

export interface AsyncScopePathEvidence extends AsyncScopeSourceEvidence {
  readonly guards: readonly {
    readonly site: SourceOccurrence
    readonly outcome: boolean
    readonly helperDepth: number
  }[]
}

export type AsyncScopeSourcePathsCandidate =
  { readonly status: 'candidate'; readonly paths: readonly AsyncScopePathEvidence[] } | UnknownSource

export interface AsyncProviderScopePathEvidence extends Omit<
  AsyncScopePathEvidence,
  'profile' | 'registrationCount' | 'registration'
> {
  readonly profile: 'cordis-provider-async-source-v1'
  readonly provisionCount: number
  readonly provider: {
    readonly ordinal: number
    readonly member: string
    readonly service: SourceOccurrence
    readonly at: SourceOccurrence
    readonly implementation: SourceOccurrence
    readonly callback: SourceOccurrence
    readonly scopeParameter: SourceOccurrence
  }
}

export type AsyncProviderScopePathsCandidate =
  | { readonly status: 'candidate'; readonly paths: readonly AsyncProviderScopePathEvidence[] }
  | UnknownSource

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

type Guard = { readonly node: ts.Expression; readonly outcome: boolean; readonly helperDepth: number }

function within(node: ts.Node, region: ts.Node): boolean {
  for (let current: ts.Node | undefined = node; current; current = current.parent) {
    if (current === region) return true
  }
  return false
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
  conditionalAt?: ts.CallExpression,
): readonly Guard[] {
  const initialized = new Set<ts.Symbol>()
  const guards: Guard[] = []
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

    function pureGuard(input: ts.Expression, depth = 0): boolean {
      if (depth > 12) return false
      const node = unwrap(input)
      if (primitive(node)) return true
      if (ts.isIdentifier(node)) {
        const symbol = checker.getSymbolAtLocation(node)
        if (symbol && initialized.has(symbol)) return true
        const declaration = symbol?.valueDeclaration
        const prior =
          conditionalAt &&
          declaration &&
          ts.isVariableDeclaration(declaration) &&
          declaration.getSourceFile() === conditionalAt.getSourceFile() &&
          precedingConst(declaration, conditionalAt)
        return !!prior && ts.isSourceFile(prior.scope) && primitive(prior.initializer)
      }
      if (ts.isTypeOfExpression(node)) return pureGuard(node.expression, depth + 1)
      if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken)
        return pureGuard(node.operand, depth + 1)
      return (
        ts.isBinaryExpression(node) &&
        (node.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken ||
          node.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken) &&
        pureGuard(node.left, depth + 1) &&
        pureGuard(node.right, depth + 1)
      )
    }

    function branch(node: ts.Expression, outcome: boolean): void {
      if (!conditionalAt || !pureGuard(node) || guards.length >= 16) {
        throw new Unsupported(
          node,
          'The fork guard requires a closed primitive or initialized binding.',
        )
      }
      guards.push({ node, outcome, helperDepth: index })
    }

    function blockExpression(
      statements: readonly ts.Statement[],
      mustReturn = false,
    ): ts.Expression | undefined {
      for (const [position, statement] of statements.entries()) {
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
        const remaining = statements.slice(position + 1)
        if (conditionalAt && ts.isIfStatement(statement)) {
          const yes = within(site, statement.thenStatement)
          const no = statement.elseStatement && within(site, statement.elseStatement)
          branch(statement.expression, yes)
          if (yes || no) {
            const selected = yes ? statement.thenStatement : statement.elseStatement!
            if (!ts.isBlock(selected)) return
            return blockExpression(selected.statements, mustReturn || remaining.length > 0)
          }
          // An implicit false arm can continue to the next statement. The
          // other path must independently prove a terminal return.
          if (!statement.elseStatement) continue
          return
        }
        if (ts.isReturnStatement(statement) && remaining.length === 0) return statement.expression
        if (
          !mustReturn &&
          ts.isExpressionStatement(statement) &&
          (remaining.length === 0 ||
            (remaining.length === 1 &&
              ts.isReturnStatement(remaining[0]) &&
              (!remaining[0].expression || primitive(remaining[0].expression))))
        )
          return statement.expression
        return
      }
    }

    for (const parameter of body.parameters) initialize(parameter.name as ts.Identifier)
    const expression = ts.isBlock(body.body) ? blockExpression(body.body.statements) : body.body
    let terminal = expression && terminalCall(expression)
    while (conditionalAt && terminal && ts.isConditionalExpression(terminal)) {
      const yes = within(site, terminal.whenTrue)
      if (!yes && !within(site, terminal.whenFalse)) break
      branch(terminal.condition, yes)
      terminal = terminalCall(yes ? terminal.whenTrue : terminal.whenFalse)
    }
    if (terminal !== site || ts.isOptionalChain(site) || site.arguments.some(ts.isSpreadElement)) {
      throw new Unsupported(site, 'The observed call must terminate the checked source prefix.')
    }
    checkValue(site.expression)
    for (const argument of site.arguments) checkValue(argument)
  }
  return guards
}

/** Every live arm must reach one checked fork, with no hidden fallthrough. */
function checkCompletePaths(paths: readonly (readonly Guard[])[], at: ts.Node, index = 0): void {
  const first = paths[0]?.[index]
  if (!first) {
    if (paths.length !== 1) throw new Unsupported(at, 'Expected one owned fork on each path.')
    return
  }
  const byOutcome = new Map<boolean, (readonly Guard[])[]>([
    [true, []],
    [false, []],
  ])
  for (const path of paths) {
    const guard = path[index]
    if (!guard || guard.node !== first.node || guard.helperDepth !== first.helperDepth)
      throw new Unsupported(first.node, 'Source paths do not have an exact shared guard prefix.')
    byOutcome.get(guard.outcome)!.push(path)
  }
  const fixed = literalTruth(first.node)
  for (const [outcome, branch] of byOutcome) {
    if (fixed === undefined || fixed === outcome) checkCompletePaths(branch, first.node, index + 1)
    else if (branch.length)
      throw new Unsupported(first.node, 'A source path contradicts its literal guard.')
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

type SourceSelection = { readonly component: string; readonly registration: number }
type ProviderSelection = {
  readonly component: string
  readonly provision: number
  readonly member: string
}

type Provision = { readonly site: ts.CallExpression; readonly service: ts.CallExpression }
type Declarations = ReturnType<typeof effectDeclarations>

function declaredProvision(
  factory: ts.CallExpression,
  service: ts.CallExpression,
  declarations: Declarations,
): boolean {
  const metadata = factory.arguments[0] && unwrap(factory.arguments[0])
  if (!metadata || !ts.isObjectLiteralExpression(metadata)) return false
  const seen = new Set<string>()
  let found = false
  for (const property of metadata.properties) {
    const name = property.name && nameOf(property.name)
    if (!name || name === '__proto__' || seen.has(name)) return false
    seen.add(name)
    if (name !== 'provides' && name !== 'exports') continue
    if (!ts.isPropertyAssignment(property)) return false
    const list = unwrap(property.initializer)
    if (!ts.isArrayLiteralExpression(list)) return false
    if (list.elements.some(ts.isSpreadElement)) return false
    found ||= list.elements.some((reference) => declarations.singleton(reference) === service)
  }
  return found
}

function scopedProvider(
  selection: ProviderSelection,
  provision: Provision | undefined,
  factory: ts.CallExpression,
  activationScope: ts.Symbol,
  declarations: Declarations,
  proof: ReturnType<Declarations['activation']>,
  provenance: NativeProvenance,
) {
  if (!provision) throw new Unsupported(factory, 'No service is provided at this source ordinal.')
  const { site, service } = provision
  const protocol = declarations.kind(service)
  if (
    typeof protocol !== 'object' ||
    !protocol.operations.has(selection.member) ||
    !declaredProvision(factory, service, declarations)
  ) {
    throw new Unsupported(
      site,
      'Expected a declared provision of the exact operational protocol member.',
    )
  }
  const table = site.arguments[1] && unwrap(site.arguments[1])
  if (!table || !ts.isObjectLiteralExpression(table))
    throw new Unsupported(site, 'Expected an inline provider operation table.')
  const members = new Map<string, ts.Expression>()
  for (const field of table.properties) {
    const name = field.name && nameOf(field.name)
    if (!name || name === '__proto__' || members.has(name) || !ts.isPropertyAssignment(field)) {
      throw new Unsupported(field, 'Provider members must be unique own data fields.')
    }
    members.set(name, field.initializer)
  }
  const value = members.get(selection.member)
  const implementation = value && unwrap(value)
  if (
    !implementation ||
    !ts.isCallExpression(implementation) ||
    ts.isOptionalChain(implementation) ||
    implementation.arguments.length !== 1 ||
    directMember(implementation.expression, activationScope, provenance) !== 'implement'
  ) {
    throw new Unsupported(value ?? table, 'Expected a direct ctx.implement of this provision member.')
  }
  const handler = unwrap(implementation.arguments[0])
  if (!ts.isArrowFunction(handler) || proof.providers.get(handler)?.scoped !== true) {
    throw new Unsupported(handler, 'Expected the callback proven to receive the provider scope.')
  }
  return { site, service, handler, implementation }
}

function inspectCandidates(
  program: ts.Program,
  source: ts.SourceFile,
  selection: SourceSelection,
  conditional: boolean,
): AsyncScopeSourcePathsCandidate
function inspectCandidates(
  program: ts.Program,
  source: ts.SourceFile,
  selection: ProviderSelection,
  conditional: true,
): AsyncProviderScopePathsCandidate
function inspectCandidates(
  program: ts.Program,
  source: ts.SourceFile,
  selection: SourceSelection | ProviderSelection,
  conditional: boolean,
): AsyncScopeSourcePathsCandidate | AsyncProviderScopePathsCandidate {
  const { component } = selection
  const providerSelection = 'provision' in selection ? selection : undefined
  const ordinal = 'provision' in selection ? selection.provision : selection.registration
  try {
    if (
      program.getSourceFile(source.fileName) !== source ||
      !Number.isSafeInteger(ordinal) ||
      ordinal < 0
    ) {
      throw new Unsupported(
        source,
        providerSelection
          ? 'Expected an exact Program source and nonnegative provision ordinal.'
          : 'Expected an exact Program source and nonnegative registration ordinal.',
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
    const provisions: Provision[] = []
    for (const statement of input.body.statements) {
      const expression = ts.isExpressionStatement(statement) && unwrap(statement.expression)
      if (!expression || !ts.isCallExpression(expression) || ts.isOptionalChain(expression)) {
        throw new Unsupported(
          statement,
          'Expected an unconditional provision or ordinary callback registration.',
        )
      }
      if (directMember(expression.expression, activationScope, provenance) === 'provide') {
        const service = expression.arguments[0] && declarations.singleton(expression.arguments[0])
        if (
          !service ||
          (expression.arguments.length !== 1 &&
            !(providerSelection && expression.arguments.length === 2))
        ) {
          throw new Unsupported(expression, 'Expected provisioning of an immutable protocol.')
        }
        if (providerSelection && provisions.some((provision) => provision.service === service)) {
          throw new Unsupported(expression, 'A service can be provided only once by this activation.')
        }
        provisions.push({ site: expression, service })
        continue
      }
      if (providerSelection)
        throw new Unsupported(expression, 'Expected unconditional direct provisions.')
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
    const provider =
      providerSelection &&
      scopedProvider(
        providerSelection,
        provisions[ordinal],
        factory,
        activationScope,
        declarations,
        proof,
        provenance,
      )
    const registration = registrations[ordinal]
    const selected = provider ?? registration
    if (!selected) throw new Unsupported(input, 'No callback is registered at this source ordinal.')
    const scope = selected.handler.parameters[provider ? 0 : 1]
    if (!scope || !plainParameters(selected.handler)) {
      throw new Unsupported(
        selected.handler,
        provider
          ? 'Expected a simple provider callback with its scope at argument one.'
          : 'Expected a simple handler with its invocation scope at argument two.',
      )
    }
    const values = new Map<ts.Expression, ResolvedAsyncValue[]>()
    const facts = asyncOwnershipSites(selected.handler, scope, {
      program,
      provenance,
      typedFrameworkWork: () => false,
      providerScope: !!provider,
      onResolvedValue(value) {
        const entries = values.get(value.node)
        if (entries) entries.push(value)
        else values.set(value.node, [value])
      },
    })
    if (facts.length === 0 || facts.length > (conditional ? 16 : 1)) {
      throw new Unsupported(
        selected.handler,
        'Expected a bounded set of verified child scopes owned by this registered invocation.',
      )
    }
    const forks = facts.map((fact) => {
      if (
        'nativeFile' in fact ||
        'fileRelease' in fact ||
        'fileHandoff' in fact ||
        fact.verdict !== 'verified' ||
        fact.ownership !== 'framework-child' ||
        fact.authority.root !== scope ||
        !fact.child
      ) {
        throw new Unsupported(
          fact.node,
          'Expected a verified child scope owned by this registered invocation.',
        )
      }
      return {
        fact,
        guards: checkClosedFork(
          selected.handler,
          fact,
          values,
          checker,
          conditional ? factory : undefined,
        ),
      }
    })
    checkCompletePaths(
      forks.map(({ guards }) => guards),
      selected.handler,
    )
    const componentExport = statement?.modifiers?.some(
      ({ kind }) => kind === ts.SyntaxKind.ExportKeyword,
    )
      ? component
      : undefined
    const common = {
      sourceSha256: createHash('sha256').update(source.text).digest('hex'),
      component: at(factory),
      ...(componentExport && { componentExport }),
      activation: at(input),
    }
    const paths = forks.map(({ fact, guards }) => {
      const bindings = fact.authority.steps.map(({ kind }, index) =>
        Object.freeze({ kind, target: index + 1, source: index }),
      )
      return {
        site: at(fact.node),
        helpers: Object.freeze(fact.helpers.map(at)),
        word: Object.freeze({ bindings: Object.freeze(bindings), receiver: bindings.length }),
        guards: Object.freeze(
          guards.map(({ node, outcome, helperDepth }) =>
            Object.freeze({ site: at(node), outcome, helperDepth }),
          ),
        ),
      }
    })
    if (provider && providerSelection) {
      const member = Object.freeze({
        ordinal,
        member: providerSelection.member,
        service: at(provider.service),
        at: at(provider.site),
        implementation: at(provider.implementation),
        callback: at(provider.handler),
        scopeParameter: at(scope),
      })
      return {
        status: 'candidate',
        paths: Object.freeze(
          paths.map((path): AsyncProviderScopePathEvidence =>
            Object.freeze({
              profile: 'cordis-provider-async-source-v1',
              ...common,
              provisionCount: provisions.length,
              provider: member,
              ...path,
            }),
          ),
        ),
      }
    }
    if (!registration) throw new Unsupported(input, 'No callback is registered at this source ordinal.')
    const member = Object.freeze({
      ordinal,
      member: registration.member,
      service: at(registration.service),
      at: at(registration.site),
      handler: at(registration.handler),
      scopeParameter: at(scope),
    })
    return {
      status: 'candidate',
      paths: Object.freeze(
        paths.map((path): AsyncScopePathEvidence =>
          Object.freeze({
            profile: 'cordis-async-source-v1',
            ...common,
            registrationCount: registrations.length,
            registration: member,
            ...path,
          }),
        ),
      ),
    }
  } catch (error) {
    if (error instanceof Unsupported)
      return { status: 'unknown', reason: error.message, at: at(error.node) }
    throw error
  }
}

/** Inspect a straight-line source candidate. Runtime admission needs separate evidence. */
export function inspectAsyncSourceWitness(
  program: ts.Program,
  source: ts.SourceFile,
  { component, registration }: SourceSelection,
): AsyncScopeSourceCandidate {
  const candidate = inspectCandidates(program, source, { component, registration }, false)
  if (candidate.status === 'unknown') return candidate
  const { guards: _guards, ...evidence } = candidate.paths[0]
  return { status: 'candidate', evidence: Object.freeze(evidence) }
}

/** Inspect the guarded candidate for every closed path of one authenticated registration. */
export function inspectAsyncSourcePaths(
  program: ts.Program,
  source: ts.SourceFile,
  { component, registration }: SourceSelection,
): AsyncScopeSourcePathsCandidate {
  return inspectCandidates(program, source, { component, registration }, true)
}

/** Inspect a scoped provider callback conditional on its exact provision and invocation. */
export function inspectAsyncProviderSourcePaths(
  program: ts.Program,
  source: ts.SourceFile,
  { component, provision, member }: ProviderSelection,
): AsyncProviderScopePathsCandidate {
  return inspectCandidates(program, source, { component, provision, member }, true)
}
