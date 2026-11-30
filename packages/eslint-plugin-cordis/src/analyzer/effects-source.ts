import { dirname, resolve } from 'node:path'
import ts from 'typescript'
import {
  builtInNodeResources,
  installedResourceFile,
  type BuiltInNodeResource,
} from './built-in-node-resource.js'
import { activationHostConfig, asyncOwnershipSites } from './effects-async.js'
import { EffectCertificateRecorder, type EffectsCertificate } from './effects-certificate.js'
import { analyzeOrderedContinuation } from './effects-continuation.js'
import {
  proveActivation,
  type ActivationProof,
  type Callback,
  type CallbackProof,
  type ProtocolRegistration,
  type ProtocolShape,
  type ProtocolSignature,
} from './effects-fragment.js'
import { bindingsAreStable, immediateNodes, unwrap } from './effects-reachability.js'
import { inInstalledPackage } from './model-origin.js'
import { inspectManagedRelease, keepsLeaseMethods } from './managed-resource-release.js'
import { constInitializer, NativeProvenance } from './native-provenance.js'
import {
  report,
  sourceIssue,
  type AnalysisDiagnostic,
  type AnalysisLocation,
  type AnalysisReport,
  type DirectEffectObligation,
  type ModuleInitializationObligation,
  type SourceOccurrence,
  type StructuralWordReceipt,
} from './report.js'
import { ownDriver } from './resource-driver-source.js'
import { sqliteStartupHandoff } from './sqlite-handoff.js'

type Phase = DirectEffectObligation['phase']
type Check = DirectEffectObligation['check']

const managedReleaseAssumptions = [
  'standard-js-intrinsics',
  'standard-promise-intrinsics',
  'stable-own-lease-method',
] as const

interface Owner {
  readonly symbols: ReadonlySet<ts.Symbol>
  readonly scope?: ts.ParameterDeclaration
  readonly providerScope?: boolean
  readonly localScope?: boolean
  readonly publicationScope?: boolean
  readonly startupScope?: boolean
  readonly derivationScope?: boolean
}

const cache = new WeakMap<ts.Program, WeakMap<ts.SourceFile, AnalysisReport>>()
const processEffects = new Set([
  'addListener',
  'on',
  'once',
  'prependListener',
  'prependOnceListener',
  'off',
  'removeListener',
  'removeAllListeners',
  'chdir',
  'exit',
  'kill',
  'setMaxListeners',
  'setSourceMapsEnabled',
  'setUncaughtExceptionCaptureCallback',
  'umask',
])
const ambientFunctions = new Set([
  'fetch',
  'queueMicrotask',
  'setTimeout',
  'setInterval',
  'setImmediate',
  'clearTimeout',
  'clearInterval',
  'clearImmediate',
])

function range(node: ts.Node): AnalysisLocation {
  const source = node.getSourceFile()
  const start = source.getLineAndCharacterOfPosition(node.getStart(source))
  const end = source.getLineAndCharacterOfPosition(node.getEnd())
  return {
    file: source.fileName,
    line: start.line + 1,
    column: start.character + 1,
    endLine: end.line + 1,
    endColumn: end.character + 1,
  }
}

function inside(node: ts.Node | undefined, ancestor: ts.Node): boolean {
  for (let cursor = node; cursor; cursor = cursor.parent) {
    if (cursor === ancestor) return true
  }
  return false
}

function member(node: ts.Expression): { base: ts.Expression; name: string } | undefined {
  const expression = unwrap(node)
  if (ts.isPropertyAccessExpression(expression)) {
    return { base: expression.expression, name: expression.name.text }
  }
  if (ts.isElementAccessExpression(expression) && ts.isStringLiteral(expression.argumentExpression)) {
    return { base: expression.expression, name: expression.argumentExpression.text }
  }
}

function namespaceSymbol(
  expression: ts.Expression,
  provenance: NativeProvenance,
  seen = new Set<ts.Symbol>(),
): ts.Symbol | undefined {
  const value = unwrap(expression)
  if (!ts.isIdentifier(value)) return
  const symbol = provenance.checker.getSymbolAtLocation(value)
  if (!symbol || seen.has(symbol)) return
  seen.add(symbol)
  if (symbol.flags & ts.SymbolFlags.Alias) {
    const target = provenance.checker.getAliasedSymbol(symbol)
    if (target.flags & ts.SymbolFlags.Module) return target
  }
  const initial = constInitializer(symbol)
  return initial ? namespaceSymbol(initial, provenance, seen) : undefined
}

function provenSymbol(expression: ts.Expression, provenance: NativeProvenance): ts.Symbol | undefined {
  const value = unwrap(expression)
  if (ts.isIdentifier(value)) {
    const parent = value.parent
    if (!ts.isShorthandPropertyAssignment(parent) || parent.name !== value) {
      return provenance.symbol(value)
    }
    const symbol = provenance.checker.getShorthandAssignmentValueSymbol(parent)
    return symbol && symbol.flags & ts.SymbolFlags.Alias
      ? provenance.checker.getAliasedSymbol(symbol)
      : symbol
  }
  const property = member(value)
  const namespace = property && namespaceSymbol(property.base, provenance)
  if (!property || !namespace) return
  const exported = provenance.checker
    .getExportsOfModule(namespace)
    .find((symbol) => symbol.name === property.name)
  return exported && exported.flags & ts.SymbolFlags.Alias
    ? provenance.checker.getAliasedSymbol(exported)
    : exported
}

function valueSymbol(
  expression: ts.Expression,
  provenance: NativeProvenance,
  seen = new Set<ts.Symbol>(),
): ts.Symbol | undefined {
  const symbol = provenSymbol(expression, provenance)
  if (!symbol || seen.has(symbol)) return
  seen.add(symbol)
  const initial = constInitializer(symbol)
  return initial ? valueSymbol(initial, provenance, seen) : symbol
}

function protocolOrigin(node: ts.Node): boolean {
  const file = node.getSourceFile().fileName
  return /(?:^|[/\\])effects[/\\]service-protocol\.(?:d\.)?ts$/.test(file) && inInstalledPackage(file)
}

function origin(node: ts.Node): boolean {
  const file = node.getSourceFile().fileName
  return /(?:^|[/\\])effects[/\\]definitions\.(?:d\.)?ts$/.test(file) && inInstalledPackage(file)
}

function derivationOrigin(node: ts.Node): boolean {
  const file = node.getSourceFile().fileName
  return /(?:^|[/\\])effects[/\\]reactive\.(?:d\.)?ts$/.test(file) && inInstalledPackage(file)
}

function isComponentFactory(expression: ts.Expression, provenance: NativeProvenance): boolean {
  const symbol = valueSymbol(expression, provenance)
  return (
    symbol?.name === 'defineComponent' &&
    !!symbol.declarations?.some((item) => ts.isFunctionDeclaration(item) && origin(item))
  )
}

function trackedFactoryUse(node: ts.Expression): boolean {
  let value = node
  while (value.parent && ts.isExpression(value.parent) && unwrap(value.parent) === node) {
    value = value.parent
  }
  const parent = value.parent
  if (!parent) return false
  if (ts.isCallExpression(parent) && parent.expression === value) return true
  if (ts.isImportSpecifier(parent) || ts.isExportSpecifier(parent) || ts.isTypeOfExpression(parent)) {
    return true
  }
  if (ts.isVariableDeclaration(parent)) {
    if (parent.name === value) return true
    return (
      parent.initializer === value &&
      ts.isIdentifier(parent.name) &&
      ts.isVariableDeclarationList(parent.parent) &&
      (parent.parent.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const
    )
  }
  for (
    let ancestor: ts.Node | undefined = parent;
    ancestor && !ts.isStatement(ancestor);
    ancestor = ancestor.parent
  ) {
    if (ts.isTypeNode(ancestor)) return true
  }
  return false
}

function callbackOf(
  input: ts.Expression | undefined,
  provenance: NativeProvenance,
  seen = new Set<ts.Symbol>(),
  namedFunctions = true,
): Callback | undefined {
  if (!input) return
  const value = unwrap(input)
  if (ts.isArrowFunction(value) || ts.isFunctionExpression(value)) return value
  const symbol = provenSymbol(value, provenance)
  if (!symbol || seen.has(symbol)) return
  seen.add(symbol)
  const declaration = symbol.valueDeclaration
  if (
    namedFunctions &&
    declaration &&
    (ts.isFunctionDeclaration(declaration) || ts.isMethodDeclaration(declaration)) &&
    declaration.body
  ) {
    return declaration
  }
  return callbackOf(constInitializer(symbol), provenance, seen, namedFunctions)
}

interface MethodBody {
  readonly name: string
  readonly callback: Callback
  readonly reference?: ts.Expression
}

function methodsOf(
  input: ts.Expression | undefined,
  provenance: NativeProvenance,
  namedFunctions = true,
  resolveCall?: (expression: ts.Expression) => Callback | undefined,
): readonly MethodBody[] {
  const object = input && unwrap(input)
  if (!object || !ts.isObjectLiteralExpression(object)) return []
  if (
    object.properties.some(
      (item) => ts.isSpreadAssignment(item) || (item.name && ts.isComputedPropertyName(item.name)),
    )
  ) {
    return []
  }
  const methods = new Map<string, MethodBody>()
  const callable = (expression: ts.Expression) =>
    callbackOf(expression, provenance, undefined, namedFunctions) ?? resolveCall?.(expression)
  for (const item of object.properties) {
    const name = item.name
    if (!name || !(ts.isIdentifier(name) || ts.isStringLiteral(name) || ts.isNumericLiteral(name))) {
      continue
    }
    const reference = ts.isPropertyAssignment(item)
      ? item.initializer
      : ts.isShorthandPropertyAssignment(item)
        ? item.name
        : undefined
    const body = ts.isMethodDeclaration(item) ? item : reference && callable(reference)
    if (body?.body) methods.set(name.text, { name: name.text, callback: body, reference })
    else methods.delete(name.text)
  }
  return [...methods.values()]
}

function scopeSymbols(
  parameter: ts.ParameterDeclaration | undefined,
  provenance: NativeProvenance,
  includeSignal = false,
): ReadonlySet<ts.Symbol> {
  const symbols = new Set<ts.Symbol>()
  const add = (name: ts.BindingName) => {
    if (!ts.isIdentifier(name)) return
    const symbol = provenance.symbol(name)
    if (symbol) symbols.add(symbol)
  }
  if (parameter && ts.isObjectBindingPattern(parameter.name)) {
    for (const entry of parameter.name.elements) {
      const key = entry.propertyName ?? entry.name
      if (
        (ts.isIdentifier(key) || ts.isStringLiteral(key)) &&
        (includeSignal || key.text !== 'signal')
      ) {
        add(entry.name)
      }
    }
  } else if (parameter) add(parameter.name)
  return symbols
}

function hasManagedSignal(base: ts.Node, provenance: NativeProvenance): boolean {
  const type = provenance.checker.getTypeAtLocation(base)
  const property = provenance.checker.getPropertyOfType(type, 'signal')
  return !!property?.declarations?.some((node) => origin(node) || derivationOrigin(node))
}

function signalMember(
  accessed: { base: ts.Expression; name: string },
  provenance: NativeProvenance,
): boolean {
  return accessed.name === 'signal' && hasManagedSignal(accessed.base, provenance)
}

function isSignalBinding(element: ts.BindingElement): boolean {
  if (element.dotDotDotToken || element.initializer || !ts.isIdentifier(element.name)) return false
  const key = element.propertyName ?? element.name
  return (ts.isIdentifier(key) || ts.isStringLiteral(key)) && key.text === 'signal'
}

function owned(
  input: ts.Expression,
  owner: Owner,
  provenance: NativeProvenance,
  seen = new Set<ts.Symbol>(),
): boolean {
  const value = unwrap(input)
  if ((owner.providerScope || owner.localScope) && ts.isAwaitExpression(value)) {
    return owned(value.expression, owner, provenance, seen)
  }
  if (ts.isIdentifier(value)) {
    const symbol = provenance.symbol(value)
    if (!symbol || seen.has(symbol)) return false
    if (owner.symbols.has(symbol)) return true
    seen.add(symbol)
    const initial = constInitializer(symbol)
    if (initial) return owned(initial, owner, provenance, seen)
    const declaration = symbol.valueDeclaration
    if (
      declaration &&
      ts.isBindingElement(declaration) &&
      ts.isObjectBindingPattern(declaration.parent)
    ) {
      const { parent } = declaration.parent
      const name = declaration.propertyName ?? declaration.name
      if (
        parent.initializer &&
        (ts.isIdentifier(name) || ts.isStringLiteral(name)) &&
        publishedFacade(parent.initializer, owner, provenance)?.has(name.text)
      ) {
        return false
      }
      if (!owner.publicationScope && ts.isIdentifier(name) && name.text === 'signal') return false
      return (
        ts.isVariableDeclaration(parent) &&
        !!parent.initializer &&
        ts.isVariableDeclarationList(parent.parent) &&
        !!(parent.parent.flags & ts.NodeFlags.Const) &&
        owned(parent.initializer, owner, provenance, seen)
      )
    }
    return false
  }
  const accessed = member(value)
  if (accessed) {
    return (
      (owner.publicationScope || !signalMember(accessed, provenance)) &&
      !publishedFacade(accessed.base, owner, provenance)?.has(accessed.name) &&
      owned(accessed.base, owner, provenance, seen)
    )
  }
  if (ts.isCallExpression(value)) {
    if (startupRead(value, owner, provenance)) return true
    const method = officialMethod(value, provenance)
    if (
      (owner.providerScope || owner.localScope) &&
      (method === 'use' || method === 'acquire' || (owner.providerScope && method === 'self'))
    ) {
      return methodFromParameter(value.expression, method, owner.scope, provenance)
    }
    const called = member(value.expression)
    return (
      (method === 'use' || method === 'optional') &&
      owned(called?.base ?? value.expression, owner, provenance, seen)
    )
  }
  return false
}

function directNodes(callback: Callback, visit: (node: ts.Node) => void): void {
  if (callback.body) immediateNodes(callback.body, visit)
}

function constCallbackIn(
  input: ts.Expression,
  boundary: Callback,
  provenance: NativeProvenance,
): Callback | undefined {
  let expression: ts.Expression | undefined = input
  const seen = new Set<ts.Symbol>()
  while (expression && seen.size < 128) {
    const value = unwrap(expression)
    if (ts.isArrowFunction(value) || ts.isFunctionExpression(value)) return value
    const symbol = ts.isIdentifier(value) ? provenance.symbol(value) : undefined
    if (!symbol || seen.has(symbol) || !inside(symbol.valueDeclaration, boundary)) return
    seen.add(symbol)
    expression = constInitializer(symbol)
  }
}

function captures(
  callback: Callback,
  owner: Owner,
  provenance: NativeProvenance,
  localCalls?: Callback,
  allowProviderBuilder = false,
): ts.Node | undefined {
  const visited = new Set<Callback>()
  let captured: ts.Node | undefined
  function scan(closure: Callback): void {
    if (visited.has(closure) || visited.size >= 128) return
    visited.add(closure)
    if (localCalls) for (const parameter of closure.parameters) visit(parameter)
    if (closure.body) visit(closure.body)
  }
  function visit(node: ts.Node): void {
    if (captured || ts.isTypeNode(node)) return
    if (
      ts.isCallExpression(node) &&
      allowProviderBuilder &&
      implementationCall(node, owner, provenance)
    ) {
      for (const argument of node.arguments) visit(argument)
      return
    }
    if (localCalls && ts.isCallExpression(node)) {
      const target = constCallbackIn(node.expression, localCalls, provenance)
      if (target) scan(target)
    }
    if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
      const accessed = member(node)
      if (accessed && signalMember(accessed, provenance)) return
    }
    if (ts.isIdentifier(node) && owned(node, owner, provenance)) {
      const declaration = provenance.symbol(node)?.valueDeclaration
      if (node !== (declaration as ts.NamedDeclaration | undefined)?.name) {
        captured = node
        return
      }
    }
    ts.forEachChild(node, visit)
  }
  scan(callback)
  return captured
}

function nativeModule(node: ts.Node | undefined): boolean {
  return node?.getSourceFile().impliedNodeFormat === ts.ModuleKind.ESNext
}

function forwarderSymbol(expression: ts.Expression, checker: ts.TypeChecker): ts.Symbol | undefined {
  if (ts.isIdentifier(expression)) {
    return ts.isShorthandPropertyAssignment(expression.parent) && expression.parent.name === expression
      ? checker.getShorthandAssignmentValueSymbol(expression.parent)
      : checker.getSymbolAtLocation(expression)
  }
  const property = member(expression)
  const base = property && unwrap(property.base)
  if (!property || !base || !ts.isIdentifier(base)) return
  const namespace = checker.getSymbolAtLocation(base)
  const declaration = namespace?.declarations?.[0]
  if (!namespace || !declaration || !ts.isNamespaceImport(declaration) || !nativeModule(declaration))
    return
  const exports = checker.getImmediateAliasedSymbol(namespace)
  if (!exports?.declarations?.some(ts.isSourceFile) || !nativeModule(exports.declarations[0])) return
  return checker.getExportsOfModule(exports).find((symbol) => symbol.name === property.name)
}

function immutableCallback(
  input: ts.Expression,
  provenance: NativeProvenance,
  stableDeclaration?: (symbol: ts.Symbol, declaration: ts.FunctionDeclaration) => boolean,
): ts.ArrowFunction | ts.FunctionExpression | ts.FunctionDeclaration | undefined {
  const { checker } = provenance
  const seen = new Set<ts.Symbol>()
  let next: ts.Expression | undefined = input
  while (next && seen.size < 128) {
    const expression = unwrap(next)
    if (ts.isArrowFunction(expression) || ts.isFunctionExpression(expression)) return expression
    let symbol = forwarderSymbol(expression, checker)
    let imported = !ts.isIdentifier(expression)
    while (symbol && (symbol.flags & ts.SymbolFlags.Alias) !== 0) {
      const [declaration] = symbol.declarations ?? []
      if (
        !declaration ||
        seen.has(symbol) ||
        seen.size >= 128 ||
        (!ts.isImportSpecifier(declaration) && !ts.isExportSpecifier(declaration)) ||
        !nativeModule(declaration)
      )
        return
      seen.add(symbol)
      imported = true
      symbol = checker.getImmediateAliasedSymbol(symbol)
    }
    if (!symbol || seen.has(symbol) || (imported && !nativeModule(symbol.valueDeclaration))) return
    seen.add(symbol)
    const declaration = symbol.valueDeclaration
    if (
      declaration &&
      ts.isFunctionDeclaration(declaration) &&
      declaration.body &&
      stableDeclaration?.(symbol, declaration)
    )
      return declaration
    next = constInitializer(symbol)
  }
}

/** An exact synchronous identity helper returns its evaluated argument unchanged. */
function forwardedArgument(
  call: ts.CallExpression,
  provenance: NativeProvenance,
): ts.Expression | undefined {
  const [argument] = call.arguments
  if (call.arguments.length !== 1 || ts.isSpreadElement(argument) || ts.isOptionalChain(call)) return
  const callback = immutableCallback(call.expression, provenance)
  if (
    !callback?.body ||
    (ts.isFunctionExpression(callback) && callback.asteriskToken) ||
    ts.getModifiers(callback)?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword) ||
    callback.parameters.length !== 1
  )
    return
  const [parameter] = callback.parameters
  if (!ts.isIdentifier(parameter.name) || parameter.dotDotDotToken || parameter.initializer) return
  const parameterSymbol = provenance.symbol(parameter.name)
  if (!parameterSymbol) return
  let body = callback.body
  if (ts.isBlock(body)) {
    const [statement] = body.statements
    if (body.statements.length !== 1 || !ts.isReturnStatement(statement) || !statement.expression)
      return
    body = statement.expression
  }
  const returned = unwrap(body)
  if (ts.isIdentifier(returned) && provenance.symbol(returned) === parameterSymbol) return argument
}

function containsAuthority(value: ts.Expression, owner: Owner, provenance: NativeProvenance): boolean {
  const expression = unwrap(value)
  if (owned(expression, owner, provenance)) return true
  if (ts.isCallExpression(expression)) {
    const argument = forwardedArgument(expression, provenance)
    return !!argument && containsAuthority(argument, owner, provenance)
  }
  if (ts.isObjectLiteralExpression(expression)) {
    return expression.properties.some((item) => {
      if (ts.isPropertyAssignment(item)) return containsAuthority(item.initializer, owner, provenance)
      if (ts.isShorthandPropertyAssignment(item)) return owned(item.name, owner, provenance)
      if (ts.isMethodDeclaration(item)) return !!captures(item, owner, provenance)
      return false
    })
  }
  if (ts.isArrayLiteralExpression(expression)) {
    return expression.elements.some((item) => containsAuthority(item, owner, provenance))
  }
  if (ts.isConditionalExpression(expression)) {
    return (
      containsAuthority(expression.whenTrue, owner, provenance) ||
      containsAuthority(expression.whenFalse, owner, provenance)
    )
  }
  const callable = callbackOf(expression, provenance)
  return !!callable && !!captures(callable, owner, provenance)
}

function rootOf(expression: ts.Expression): ts.Expression {
  let root = unwrap(expression)
  while (ts.isPropertyAccessExpression(root) || ts.isElementAccessExpression(root)) {
    root = unwrap(root.expression)
  }
  return root
}

function globalTarget(expression: ts.Expression, provenance: NativeProvenance): boolean {
  const root = rootOf(expression)
  const global = provenance.checker.resolveName('globalThis', undefined, ts.SymbolFlags.Value, false)
  return global !== undefined && global === valueSymbol(root, provenance)
}

function writeTarget(node: ts.Node): ts.Expression | undefined {
  if (
    ts.isBinaryExpression(node) &&
    node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
    node.operatorToken.kind <= ts.SyntaxKind.LastAssignment
  )
    return node.left
  if (
    (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
    (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken)
  )
    return node.operand
  if (ts.isDeleteExpression(node)) return node.expression
}

function ambientCall(
  call: ts.CallExpression,
  phase: Phase | 'module-initialization',
  program: ts.Program,
  provenance: NativeProvenance,
): string | undefined {
  const declaration = provenance.checker.getResolvedSignature(call)?.declaration
  const called = member(call.expression)
  const nodeOrigin = provenance.fromPackage(declaration, '@types/node')
  if (called && nodeOrigin && processEffects.has(called.name) && provenance.process(called.base)) {
    return 'process.' + called.name
  }
  const symbol = valueSymbol(call.expression, provenance)
  const name = called && globalTarget(called.base, provenance) ? called.name : symbol?.name
  if (!name || !ambientFunctions.has(name) || !declaration) return
  const source = declaration.getSourceFile()
  if (!nodeOrigin && !program.isSourceFileDefaultLibrary(source)) return
  if (
    phase === 'module-initialization' ||
    phase === 'activation' ||
    phase === 'startup-scope' ||
    phase === 'derivation-scope'
  )
    return name
  // The host can deliver callback timers after the invocation has acknowledged.
  // Promise-based waits use the ordinary asynchronous ownership rules.
  if (
    (name === 'setTimeout' || name === 'setInterval' || name === 'setImmediate') &&
    !/(^|[/\\])promises\.d\.ts$/.test(source.fileName)
  ) {
    return name
  }
}

function officialMethod(
  call: ts.CallExpression,
  provenance: NativeProvenance,
  interfaceName?: string,
): string | undefined {
  const declaration = provenance.checker.getResolvedSignature(call)?.declaration
  if (
    !declaration ||
    !ts.isMethodSignature(declaration) ||
    !ts.isIdentifier(declaration.name) ||
    !ts.isInterfaceDeclaration(declaration.parent) ||
    (interfaceName !== undefined && declaration.parent.name.text !== interfaceName)
  )
    return
  const owner = declaration.parent.name.text
  if (owner === 'DerivationScope' ? !derivationOrigin(declaration) : !origin(declaration)) return
  if (
    [
      'ActivationScope',
      'StartupScope',
      'DerivationScope',
      'CallScope',
      'ProviderScope',
      'RegistryCapability',
      'EventCapability',
    ].includes(declaration.parent.name.text)
  ) {
    return declaration.name.text
  }
}

function registrationMethod(
  input: ts.Expression,
  provenance: NativeProvenance,
  seen = new Set<ts.Symbol>(),
): { base: ts.Expression; name: string } | undefined {
  const value = unwrap(input)
  const accessed = member(value)
  if (accessed) return accessed
  if (!ts.isIdentifier(value)) return
  const symbol = provenance.symbol(value)
  if (!symbol || seen.has(symbol)) return
  seen.add(symbol)
  const initializer = constInitializer(symbol)
  if (initializer) return registrationMethod(initializer, provenance, seen)
  const declaration = symbol.valueDeclaration
  if (
    !declaration ||
    !ts.isBindingElement(declaration) ||
    declaration.initializer ||
    declaration.dotDotDotToken ||
    !ts.isObjectBindingPattern(declaration.parent)
  ) {
    return
  }
  const binding = declaration.parent.parent
  if (
    ts.isVariableDeclaration(binding) &&
    ts.isVariableDeclarationList(binding.parent) &&
    (binding.parent.flags & ts.NodeFlags.Const) !== 0
  ) {
    const key = declaration.propertyName ?? declaration.name
    if (binding.initializer && (ts.isIdentifier(key) || ts.isStringLiteral(key))) {
      return { base: binding.initializer, name: key.text }
    }
  }
}

const scopeBindingStability = new WeakMap<NativeProvenance, WeakMap<ts.Identifier, boolean>>()

function stableScopeBinding(
  name: ts.BindingName,
  parameter: ts.ParameterDeclaration,
  provenance: NativeProvenance,
): boolean {
  if (!ts.isIdentifier(name)) return false
  let cache = scopeBindingStability.get(provenance)
  if (!cache) scopeBindingStability.set(provenance, (cache = new WeakMap()))
  const cached = cache.get(name)
  if (cached !== undefined) return cached
  const symbol = provenance.symbol(name)
  // A var initializer can replace a parameter without an assignment expression.
  const stable =
    symbol?.valueDeclaration === name.parent &&
    symbol.declarations?.length === 1 &&
    bindingsAreStable(parameter.parent, new Set([symbol]), provenance)
  cache.set(name, stable)
  return stable
}

function parameterMember(
  expression: ts.Expression,
  parameter: ts.ParameterDeclaration | undefined,
  provenance: NativeProvenance,
): string | undefined {
  if (!parameter) return
  const access = registrationMethod(expression, provenance)
  if (access) {
    if (
      valueSymbol(access.base, provenance)?.valueDeclaration === parameter &&
      stableScopeBinding(parameter.name, parameter, provenance)
    ) {
      return access.name
    }
    return
  }
  const declaration = valueSymbol(expression, provenance)?.valueDeclaration
  if (
    !declaration ||
    !ts.isBindingElement(declaration) ||
    declaration.parent !== parameter.name ||
    declaration.initializer ||
    declaration.dotDotDotToken
  ) {
    return
  }
  const key = declaration.propertyName ?? declaration.name
  if (
    (ts.isIdentifier(key) || ts.isStringLiteral(key)) &&
    stableScopeBinding(declaration.name, parameter, provenance)
  ) {
    return key.text
  }
}

function methodFromParameter(
  expression: ts.Expression,
  name: string,
  parameter: ts.ParameterDeclaration | undefined,
  provenance: NativeProvenance,
): boolean {
  return parameterMember(expression, parameter, provenance) === name
}

function implementationCall(
  node: ts.CallExpression,
  owner: Owner,
  provenance: NativeProvenance,
): boolean {
  const method = officialMethod(node, provenance, 'ActivationScope')
  if (method !== 'implement') return false
  return methodFromParameter(node.expression, 'implement', owner.scope, provenance)
}

function startupScopeCall(
  call: ts.CallExpression,
  owner: Owner,
  provenance: NativeProvenance,
): boolean {
  const argument = call.arguments[0]
  return (
    !!argument &&
    officialMethod(call, provenance, 'ActivationScope') === 'start' &&
    methodFromParameter(call.expression, 'start', owner.scope, provenance) &&
    (provenance.checker.getTypeAtLocation(argument).getCallSignatures().length > 0 ||
      !!callbackOf(argument, provenance, undefined, false))
  )
}

function derivationCall(call: ts.CallExpression, owner: Owner, provenance: NativeProvenance): boolean {
  return (
    officialMethod(call, provenance, 'ActivationScope') === 'derive' &&
    methodFromParameter(call.expression, 'derive', owner.scope, provenance)
  )
}

function startupRead(call: ts.CallExpression, owner: Owner, provenance: NativeProvenance): boolean {
  return (
    owner.startupScope === true &&
    officialMethod(call, provenance, 'StartupScope') === 'read' &&
    methodFromParameter(call.expression, 'read', owner.scope, provenance)
  )
}

function publishedFacade(
  input: ts.Expression,
  owner: Owner,
  provenance: NativeProvenance,
): ReadonlySet<string> | undefined {
  if (!owner.startupScope) return
  const read = knownCall(input, provenance)
  if (!read || !startupRead(read, owner, provenance)) return
  const reference = constructionReference(read.arguments[0], provenance)
  if (typeof reference === 'object') return reference.published
}

function localScopeCall(call: ts.CallExpression, owner: Owner, provenance: NativeProvenance): boolean {
  const authentic =
    officialMethod(call, provenance, 'CallScope') === 'withScope' ||
    (owner.providerScope === true && officialMethod(call, provenance, 'ProviderScope') === 'withScope')
  return authentic && methodFromParameter(call.expression, 'withScope', owner.scope, provenance)
}

function publicationScopeCall(
  call: ts.CallExpression,
  owner: Owner,
  provenance: NativeProvenance,
): boolean {
  return (
    officialMethod(call, provenance, 'CallScope') === 'withPublication' &&
    methodFromParameter(call.expression, 'withPublication', owner.scope, provenance)
  )
}

function fromActivationCapability(
  input: ts.Expression,
  owner: Owner,
  provenance: NativeProvenance,
  capabilityMatches: (declaration: ts.Declaration) => boolean,
  signatureMatches?: (signature: ts.Signature) => boolean,
): boolean {
  const { checker } = provenance
  const methodAccess = registrationMethod(input, provenance)
  if (!methodAccess) return false
  let receiver: ts.Expression | undefined = methodAccess.base
  const seen = new Set<ts.Symbol>()
  while (receiver) {
    const value = unwrap(receiver)
    if (ts.isCallExpression(value)) {
      const method = officialMethod(value, provenance)
      if (method !== 'use' && method !== 'optional') return false
      const access = member(value.expression)
      if (!owned(access?.base ?? value.expression, owner, provenance)) return false
      const signature = checker.getResolvedSignature(value)
      if (
        !signature?.declaration ||
        !ts.isInterfaceDeclaration(signature.declaration.parent) ||
        signature.declaration.parent.name.text !== 'ActivationScope'
      ) {
        return false
      }
      const result = checker.getReturnTypeOfSignature(signature)
      const candidates = result.isUnion() ? result.types : [result]
      const reference = constructionReference(value.arguments[0], provenance)
      const projected =
        typeof reference === 'object' &&
        !!reference.projection &&
        reference.registrations.has(methodAccess.name)
      return candidates.some((type) => {
        const authentic = (type.aliasSymbol ?? type.getSymbol())?.declarations?.some(capabilityMatches)
        if (!authentic && !(projected && signatureMatches)) return false
        if (!signatureMatches) return true
        const member = checker.getPropertyOfType(type, methodAccess.name)
        if (!member) return false
        const callable = checker.getTypeOfSymbolAtLocation(member, value)
        return checker.getSignaturesOfType(callable, ts.SignatureKind.Call).some(signatureMatches)
      })
    }
    if (!ts.isIdentifier(value)) return false
    const symbol = provenance.symbol(value)
    if (!symbol || seen.has(symbol)) return false
    seen.add(symbol)
    receiver = constInitializer(symbol)
  }
  return false
}

function isDomainRegistration(
  call: ts.CallExpression,
  owner: Owner,
  provenance: NativeProvenance,
): boolean {
  const declaration = provenance.checker.getResolvedSignature(call)?.declaration
  if (!declaration || !ts.isFunctionTypeNode(declaration) || !ts.isMappedTypeNode(declaration.parent))
    return false
  const alias = declaration.parent.parent
  return (
    ts.isTypeAliasDeclaration(alias) &&
    alias.name.text === 'CallbackCapabilities' &&
    origin(alias) &&
    fromActivationCapability(call.expression, owner, provenance, (declaration) => declaration === alias)
  )
}

function isEventSubscription(
  call: ts.CallExpression,
  owner: Owner,
  provenance: NativeProvenance,
): boolean {
  const capability = provenance.checker.getResolvedSignature(call)?.declaration?.parent
  return (
    !!capability &&
    ts.isInterfaceDeclaration(capability) &&
    capability.name.text === 'EventCapability' &&
    fromActivationCapability(
      call.expression,
      owner,
      provenance,
      (declaration) => declaration === capability,
    )
  )
}

function protocolRegistrationSignature(
  declaration: ts.Node | undefined,
): ProtocolSignature | undefined {
  if (!declaration || !ts.isFunctionTypeNode(declaration) || !protocolOrigin(declaration)) return
  const branch = declaration.parent
  if (!ts.isConditionalTypeNode(branch) || !ts.isTypeReferenceNode(branch.extendsType)) return
  const descriptor = branch.extendsType.typeName
  if (!ts.isIdentifier(descriptor)) return
  let parent: ts.Node = branch
  while (ts.isConditionalTypeNode(parent)) parent = parent.parent
  if (!ts.isTypeAliasDeclaration(parent) || parent.name.text !== 'RegistrationMember') return
  switch (descriptor.text) {
    case 'CallbackDescriptor':
      return 'callback'
    case 'CatalogedCallbackDescriptor':
      return 'cataloged'
    case 'MulticastDescriptor':
      return 'multicast'
    case 'DataMemberDescriptor':
      return 'data'
    case 'ExecutableDescriptor':
      return 'executable'
  }
}

function protocolHandlerScopeIndex(
  call: ts.CallExpression,
  owner: Owner,
  provenance: NativeProvenance,
): 1 | 2 | undefined {
  const signature = protocolRegistrationSignature(
    provenance.checker.getResolvedSignature(call)?.declaration,
  )
  if (!signature || signature === 'data') return
  const authentic = fromActivationCapability(
    call.expression,
    owner,
    provenance,
    (declaration) =>
      ts.isTypeAliasDeclaration(declaration) &&
      declaration.name.text === 'ActivationOf' &&
      protocolOrigin(declaration),
    (candidate) => protocolRegistrationSignature(candidate.declaration) === signature,
  )
  if (authentic) return signature === 'executable' ? 2 : 1
}

/** Argument positions come from the installed protocol and an owned activation capability. */
function registeredHandler(
  call: ts.CallExpression,
  owner: Owner,
  provenance: NativeProvenance,
): { readonly callback: Callback | undefined; readonly scopeIndex: 1 | 2 } | undefined {
  const scopeIndex =
    protocolHandlerScopeIndex(call, owner, provenance) ??
    (isDomainRegistration(call, owner, provenance) ? 1 : undefined)
  if (scopeIndex !== undefined) {
    const contribution = call.arguments.at(-1)
    const signature = protocolRegistrationSignature(
      provenance.checker.getResolvedSignature(call)?.declaration,
    )
    const callback =
      signature === 'cataloged'
        ? methodsOf(contribution, provenance).find(({ name }) => name === 'handle')?.callback
        : callbackOf(contribution, provenance)
    return { callback, scopeIndex }
  }

  const name = officialMethod(call, provenance)
  if (
    (name === 'register' || (name === 'on' && isEventSubscription(call, owner, provenance))) &&
    owned(member(call.expression)?.base ?? call.expression, owner, provenance)
  ) {
    return { callback: callbackOf(call.arguments[1], provenance), scopeIndex: 1 }
  }
}

function directFactory(
  expression: ts.Expression,
  provenance: NativeProvenance,
  from: (node: ts.Node) => boolean,
): string | undefined {
  const symbol = valueSymbol(expression, provenance)
  if (symbol?.declarations?.some((node) => ts.isFunctionDeclaration(node) && from(node))) {
    return symbol.name
  }
}

function runtimeOrigin(node: ts.Node): boolean {
  const file = node.getSourceFile().fileName
  return /(?:^|[/\\])effects[/\\]runtime\.(?:d\.)?ts$/.test(file) && inInstalledPackage(file)
}

function constAliasValue(
  input: ts.Expression,
  provenance: NativeProvenance,
): ts.Expression | undefined {
  const visited = new Set<ts.Symbol>()
  let expression: ts.Expression | undefined = input
  while (expression) {
    const value = unwrap(expression)
    const binding = provenSymbol(value, provenance)
    const initializer = constInitializer(binding)
    if (!binding || !initializer) return value
    if (visited.has(binding) || visited.size >= 128) return
    visited.add(binding)
    expression = initializer
  }
}

function knownCall(input: ts.Expression, provenance: NativeProvenance): ts.CallExpression | undefined {
  const value = constAliasValue(input, provenance)
  if (value && ts.isCallExpression(value) && !ts.isOptionalChain(value)) return value
}

function installedBuiltInResource(
  expression: ts.Expression | undefined,
  provenance: NativeProvenance,
): BuiltInNodeResource | undefined {
  const symbol = expression && valueSymbol(expression, provenance)
  const declaration = symbol?.valueDeclaration
  if (!declaration || !ts.isVariableDeclaration(declaration)) return
  return builtInNodeResources.find(
    (resource) =>
      symbol.name === resource.resource &&
      installedResourceFile(declaration.getSourceFile().fileName, resource, ['.ts', '.d.ts']),
  )
}

/** Runtime driver identity is independent of TypeScript's structural assignability. */
function builtInResourceDriver(
  expression: ts.Expression | undefined,
  provenance: NativeProvenance,
  expected?: BuiltInNodeResource,
):
  | NonNullable<
      Extract<DirectEffectObligation['evidence'], { kind: 'async-work-ownership' }>['builtInDriver']
    >
  | undefined {
  const factory = expression && knownCall(expression, provenance)
  if (!factory || factory.arguments.length < 1 || factory.arguments.some(ts.isSpreadElement)) return
  const resource = (expected ? [expected] : builtInNodeResources).find(
    (candidate) =>
      factory.arguments.length <= candidate.maximumArguments &&
      directFactory(factory.expression, provenance, (node) =>
        installedResourceFile(node.getSourceFile().fileName, candidate, ['.ts', '.d.ts']),
      ) === candidate.factory,
  )
  if (resource) return { ...resource.evidence, factory: range(factory) }
}

type WaitBinding = 'runtime' | 'scope' | 'signal'

function authenticRuntime(
  input: ts.Expression,
  provenance: NativeProvenance,
  parameters?: ReadonlyMap<ts.Symbol, WaitBinding>,
): boolean {
  const value = constAliasValue(input, provenance)
  if (!value) return false
  if (ts.isCallExpression(value)) {
    return (
      !ts.isOptionalChain(value) &&
      directFactory(value.expression, provenance, runtimeOrigin) === 'createLifecycleRuntime'
    )
  }
  const symbol = provenSymbol(value, provenance)
  return !!symbol && parameters?.get(symbol) === 'runtime'
}

function knownRuntimeCall(
  call: ts.CallExpression,
  method: string,
  provenance: NativeProvenance,
  parameters?: ReadonlyMap<ts.Symbol, WaitBinding>,
): boolean {
  if (ts.isOptionalChain(call)) return false
  const callee = member(call.expression)
  if (callee?.name !== method) return false
  const binder = provenance.checker.getResolvedSignature(call)?.declaration
  if (
    !binder ||
    !ts.isMethodSignature(binder) ||
    !ts.isIdentifier(binder.name) ||
    binder.name.text !== method ||
    !ts.isInterfaceDeclaration(binder.parent) ||
    binder.parent.name.text !== 'LifecycleRuntime' ||
    !runtimeOrigin(binder)
  ) {
    return false
  }
  return authenticRuntime(callee.base, provenance, parameters)
}

const lifecycleWaits = new Set(['dispose', 'restart', 'settle', 'drainRetired'])

interface LifecycleCall {
  readonly method: string
  readonly path: readonly ts.CallExpression[]
  readonly cancellation?: ts.CallExpression
}

class LifecycleCalls {
  readonly #named = new Map<ts.Symbol, boolean>()

  constructor(readonly provenance: NativeProvenance) {}

  callback(input: ts.Expression): Callback | undefined {
    return immutableCallback(input, this.provenance, (symbol, declaration) => {
      const cached = this.#named.get(symbol)
      if (cached !== undefined) return cached
      const stable =
        nativeModule(declaration) &&
        symbol.declarations?.length === 1 &&
        bindingsAreStable(declaration.getSourceFile(), new Set([symbol]), this.provenance)
      this.#named.set(symbol, stable)
      return stable
    })
  }

  #isScope(input: ts.Expression, parameters: ReadonlyMap<ts.Symbol, WaitBinding>): boolean {
    const receiver = constAliasValue(input, this.provenance)
    const symbol = receiver && provenSymbol(receiver, this.provenance)
    return !!symbol && parameters.get(symbol) === 'scope'
  }

  #bindScope(name: ts.BindingName, bindings: Map<ts.Symbol, WaitBinding>): void {
    if (ts.isIdentifier(name)) {
      const symbol = this.provenance.symbol(name)
      if (symbol) bindings.set(symbol, 'scope')
    } else if (ts.isObjectBindingPattern(name) && hasManagedSignal(name, this.provenance)) {
      for (const element of name.elements) {
        if (!isSignalBinding(element)) continue
        const symbol = this.provenance.symbol(element.name)
        if (symbol) bindings.set(symbol, 'signal')
      }
    }
  }

  #binding(
    input: ts.Expression,
    parameters: ReadonlyMap<ts.Symbol, WaitBinding>,
  ): WaitBinding | undefined {
    const value = constAliasValue(input, this.provenance)
    if (!value) return
    const symbol = provenSymbol(value, this.provenance)
    const known = symbol && parameters.get(symbol)
    if (known) return known
    const signal = member(value)
    if (signal && signalMember(signal, this.provenance) && this.#isScope(signal.base, parameters)) {
      return 'signal'
    }
    const entry = symbol?.valueDeclaration
    if (entry && ts.isBindingElement(entry) && isSignalBinding(entry)) {
      const pattern = entry.parent
      const declaration = pattern.parent
      if (
        ts.isObjectBindingPattern(pattern) &&
        ts.isVariableDeclaration(declaration) &&
        ts.isVariableDeclarationList(declaration.parent) &&
        (declaration.parent.flags & ts.NodeFlags.Const) !== 0 &&
        declaration.initializer &&
        this.#isScope(declaration.initializer, parameters) &&
        hasManagedSignal(declaration.initializer, this.provenance)
      ) {
        return 'signal'
      }
    }
    if (authenticRuntime(value, this.provenance)) return 'runtime'
  }

  visit(
    entry: Callback,
    invocation: ts.ParameterDeclaration | undefined,
    report: (call: LifecycleCall) => void,
  ): void {
    if ('asteriskToken' in entry && entry.asteriskToken) return
    let remaining = 8192
    const active = new Set<Callback>()
    const scan = (
      callback: Callback,
      parameters: ReadonlyMap<ts.Symbol, WaitBinding>,
      helpers: readonly ts.CallExpression[],
      cancellation?: ts.CallExpression,
    ) => {
      if (active.has(callback) || helpers.length >= 12) return
      active.add(callback)
      directNodes(callback, (node) => {
        if (--remaining < 0 || !ts.isCallExpression(node) || ts.isOptionalChain(node)) return
        const callee = member(node.expression)
        const name = callee?.name
        if (
          name &&
          (name === 'react' || lifecycleWaits.has(name)) &&
          knownRuntimeCall(node, name, this.provenance, parameters)
        ) {
          report({ method: name, path: [...helpers, node], cancellation })
          return
        }
        if (
          !cancellation &&
          callee?.name === 'addEventListener' &&
          this.#binding(callee.base, parameters) === 'signal'
        ) {
          const [event, listener] = node.arguments
          if (event && ts.isStringLiteral(event) && event.text === 'abort' && listener) {
            const body = this.callback(listener)
            if (
              body?.body &&
              !('asteriskToken' in body && body.asteriskToken) &&
              bindingsAreStable(body, new Set(parameters.keys()), this.provenance)
            ) {
              scan(body, parameters, [...helpers, node], node)
            }
          }
          return
        }
        const target = this.callback(node.expression)
        if (
          !target?.body ||
          ('asteriskToken' in target && target.asteriskToken) ||
          node.arguments.some(ts.isSpreadElement) ||
          target.parameters.some((parameter) => parameter.initializer || parameter.dotDotDotToken)
        )
          return
        const bindings = new Map(parameters)
        for (const [index, parameter] of target.parameters.entries()) {
          const argument = node.arguments[index]
          const binding = argument && this.#binding(argument, parameters)
          const { name } = parameter
          if (!ts.isIdentifier(name)) {
            if (
              binding !== 'scope' ||
              !ts.isObjectBindingPattern(name) ||
              name.elements.length !== 1 ||
              !isSignalBinding(name.elements[0])
            ) {
              return
            }
            this.#bindScope(name, bindings)
            continue
          }
          const symbol = binding && this.provenance.symbol(name)
          if (symbol) bindings.set(symbol, binding)
        }
        if (bindingsAreStable(target, new Set(bindings.keys()), this.provenance)) {
          scan(target, bindings, [...helpers, node], cancellation)
        }
      })
      active.delete(callback)
    }
    const initial = new Map<ts.Symbol, WaitBinding>()
    if (invocation) this.#bindScope(invocation.name, initial)
    if (initial.size > 0 && !bindingsAreStable(entry, new Set(initial.keys()), this.provenance)) {
      initial.clear()
    }
    scan(entry, initial, [])
  }
}
const hostRuntimeMembers = new Set([
  'bind',
  'admit',
  'lifecycleTraceIdentity',
  'takeChronologicalTrace',
])

function hostProtocolCall(call: ts.CallExpression, provenance: NativeProvenance): string | undefined {
  const runtimeMember = member(call.expression)?.name
  if (
    runtimeMember &&
    hostRuntimeMembers.has(runtimeMember) &&
    knownRuntimeCall(call, runtimeMember, provenance)
  ) {
    return 'runtime.' + runtimeMember
  }
  if (ts.isOptionalChain(call)) return
  const registration = registrationMethod(call.expression, provenance)
  const host = registration && knownCall(registration.base, provenance)
  if (!host || !knownRuntimeCall(host, 'bind', provenance)) return
  const protocol = constructionReference(host.arguments[0], provenance)
  if (
    typeof protocol === 'object' &&
    (protocol.projection
      ? protocol.projection.hostMembers.has(registration.name)
      : protocol.registrations.has(registration.name) || protocol.observations.has(registration.name))
  ) {
    return 'bound host protocol member ' + JSON.stringify(registration.name)
  }
}

function protocolShape(
  expression: ts.Expression | undefined,
  provenance: NativeProvenance,
  base?: ProtocolShape,
): ProtocolShape | undefined {
  const table = expression && unwrap(expression)
  if (!table || !ts.isObjectLiteralExpression(table)) return
  const registrations = new Map<string, ProtocolRegistration>(base?.registrations)
  const operations = new Set(base?.operations)
  const published = new Set(base?.published)
  const observations = new Set(base?.observations)
  const catalogWriters = new Set(base?.catalogWriters)
  const catalogReaders = new Set<ts.CallExpression>()
  const names = new Set([...registrations.keys(), ...operations, ...published, ...observations])
  for (const item of table.properties) {
    const initial = ts.isPropertyAssignment(item)
      ? item.initializer
      : ts.isShorthandPropertyAssignment(item) && !item.objectAssignmentInitializer
        ? item.name
        : undefined
    if (
      !initial ||
      !item.name ||
      !(ts.isIdentifier(item.name) || ts.isStringLiteral(item.name) || ts.isNumericLiteral(item.name))
    ) {
      return
    }
    const name = item.name.text
    if (name === '__proto__' || name === 'then' || !name.trim() || names.has(name)) return
    names.add(name)
    const part = member(unwrap(initial))
    if (part?.name === 'callback' || part?.name === 'entries') {
      const pair = knownCall(part.base, provenance)
      if (
        pair &&
        pair.arguments.length <= 1 &&
        directFactory(pair.expression, provenance, protocolOrigin) === 'catalogedCallback'
      ) {
        if (part.name === 'callback') {
          if (catalogWriters.has(pair)) return
          catalogWriters.add(pair)
          registrations.set(name, 'cataloged')
        } else {
          catalogReaders.add(pair)
          observations.add(name)
        }
        continue
      }
    }
    const descriptor = knownCall(initial, provenance)
    if (!descriptor) return
    const factory = directFactory(descriptor.expression, provenance, protocolOrigin)
    if (factory === 'multicast' && descriptor.arguments.length === 0) {
      registrations.set(name, 'multicast')
    } else if (factory === 'callback') {
      registrations.set(name, descriptor.arguments.length === 0 ? 'callback' : 'projected')
    } else if (factory === 'executable' && descriptor.arguments.length === 1) {
      const policy = knownCall(descriptor.arguments[0], provenance)
      if (
        !policy ||
        policy.arguments.length !== 0 ||
        directFactory(policy.expression, provenance, (node) => {
          const file = node.getSourceFile().fileName
          return /(?:^|[/\\])effects[/\\]executable\.(?:d\.)?ts$/.test(file) && inInstalledPackage(file)
        }) !== 'orderedContinuations'
      )
        return
      registrations.set(name, 'executable')
    } else if (factory === 'priorityRegister' && descriptor.arguments.length === 0) {
      registrations.set(name, 'priority')
    } else if (factory === 'multiset' && descriptor.arguments.length === 0) {
      registrations.set(name, 'multiset')
    } else if (factory === 'published' && descriptor.arguments.length === 0) {
      published.add(name)
    } else if (
      directFactory(descriptor.expression, provenance, (node) => {
        const file = node.getSourceFile().fileName
        return /(?:^|[/\\])effects[/\\]operational\.(?:d\.)?ts$/.test(file) && inInstalledPackage(file)
      }) === 'method' &&
      descriptor.arguments.length === 0
    ) {
      operations.add(name)
    } else return
  }
  if ([...catalogReaders].some((reader) => !catalogWriters.has(reader))) return
  return { registrations, operations, published, observations, catalogWriters }
}

function projectionOrigin(node: ts.Node): boolean {
  const file = node.getSourceFile().fileName
  return /(?:^|[/\\])effects[/\\]projection\.(?:d\.)?ts$/.test(file) && inInstalledPackage(file)
}

function projectionShape(specification: ts.Expression, base: ProtocolShape): ProtocolShape | undefined {
  const policy = unwrap(specification)
  if (!ts.isObjectLiteralExpression(policy) || base.projection) return
  const activate = new Set<string>()
  const invoke = new Set<string>()
  const startup = new Set<string>()
  const seen = new Set<string>()
  for (const field of policy.properties) {
    if (!ts.isPropertyAssignment(field)) return
    const name = field.name
    if (!ts.isIdentifier(name) && !ts.isStringLiteral(name)) return
    if (
      (name.text !== 'activate' && name.text !== 'invoke' && name.text !== 'startup') ||
      seen.has(name.text)
    )
      return
    seen.add(name.text)
    const list = unwrap(field.initializer)
    if (!ts.isArrayLiteralExpression(list)) return
    const phase = name.text === 'activate' ? activate : name.text === 'invoke' ? invoke : startup
    for (const entry of list.elements) {
      if (!ts.isStringLiteral(entry) || phase.has(entry.text)) return
      const exists =
        name.text === 'startup'
          ? base.published.has(entry.text)
          : base.registrations.has(entry.text) ||
            (name.text === 'invoke' &&
              (base.operations.has(entry.text) || base.observations.has(entry.text)))
      if (!exists) return
      phase.add(entry.text)
    }
  }
  return {
    registrations: new Map([...base.registrations].filter(([member]) => activate.has(member))),
    operations: new Set(),
    published: startup,
    observations: new Set([...base.observations].filter((name) => invoke.has(name))),
    catalogWriters: base.catalogWriters,
    projection: {
      invocationMembers: invoke,
      invocationRegistrations: new Map(
        [...base.registrations].filter(([member]) => invoke.has(member)),
      ),
      hostMembers: new Set(
        [...invoke].filter((member) => base.registrations.has(member) || base.observations.has(member)),
      ),
    },
  }
}

function constructionReference(
  input: ts.Expression | undefined,
  provenance: NativeProvenance,
  seen = new Set<ts.Symbol>(),
): 'registry' | 'event' | 'component' | 'operational' | ProtocolShape | undefined {
  if (!input) return
  const expression = unwrap(input)
  if (ts.isIdentifier(expression) || member(expression)) {
    const symbol = provenSymbol(expression, provenance)
    if (!symbol || seen.has(symbol) || seen.size >= 128) return
    seen.add(symbol)
    return constructionReference(constInitializer(symbol), provenance, seen)
  }
  if (!ts.isCallExpression(expression)) return
  switch (directFactory(expression.expression, provenance, origin)) {
    case 'defineRegistryService':
      return 'registry'
    case 'defineEventService':
      return 'event'
    case 'defineOperationalService':
      return 'operational'
    case 'defineComponent':
      return 'component'
    case 'withIdentity':
      return constructionReference(expression.arguments[1], provenance, seen)
  }
  if (
    expression.arguments.length === 2 &&
    directFactory(expression.expression, provenance, projectionOrigin) === 'select'
  ) {
    const base = constructionReference(expression.arguments[0], provenance, seen)
    if (typeof base === 'object') return projectionShape(expression.arguments[1], base)
  }
  const factory = directFactory(expression.expression, provenance, protocolOrigin)
  if (factory === 'defineService' || factory === 'defineProtocol') {
    return protocolShape(expression.arguments[1], provenance)
  }
  if (factory === 'extendProtocol' && expression.arguments.length === 3) {
    const base = constructionReference(expression.arguments[0], provenance, seen)
    if (typeof base === 'object') return protocolShape(expression.arguments[2], provenance, base)
  }
}

/** Follow immutable top-level references to their allocation site, rather than comparing names or types. */
function singletonReference(
  input: ts.Expression,
  provenance: NativeProvenance,
  recognizes = (call: ts.CallExpression) => constructionReference(call, provenance) !== undefined,
): ts.CallExpression | undefined {
  let value: ts.Expression | undefined = input
  const seen = new Set<ts.Symbol>()
  let anchored = false
  while (value) {
    const expression = unwrap(value)
    if (ts.isCallExpression(expression)) {
      if (!anchored || ts.isOptionalChain(expression)) return
      if (directFactory(expression.expression, provenance, origin) === 'withIdentity') {
        value = expression.arguments[1]
        continue
      }
      return recognizes(expression) ? expression : undefined
    }
    const symbol = provenSymbol(expression, provenance)
    const declaration = symbol?.valueDeclaration
    if (
      !symbol ||
      !declaration ||
      seen.has(symbol) ||
      seen.size >= 128 ||
      !ts.isVariableDeclaration(declaration) ||
      !ts.isVariableDeclarationList(declaration.parent) ||
      !ts.isVariableStatement(declaration.parent.parent) ||
      !ts.isSourceFile(declaration.parent.parent.parent) ||
      declaration.getSourceFile().isDeclarationFile ||
      !ts.isExternalModule(declaration.getSourceFile())
    )
      return
    seen.add(symbol)
    value = constInitializer(symbol)
    anchored = true
  }
}

function declaredServiceReferences(
  input: ts.Expression | undefined,
  provenance: NativeProvenance,
  fields: ReadonlySet<string>,
  identity = singletonReference,
): ReadonlySet<ts.CallExpression> | undefined {
  const table = input && unwrap(input)
  if (!table || !ts.isObjectLiteralExpression(table)) return
  const references = new Set<ts.CallExpression>()
  const seen = new Set<string>()
  for (const field of table.properties) {
    const name = field.name
    if (!name || !(ts.isIdentifier(name) || ts.isStringLiteral(name))) return
    if (!fields.has(name.text)) continue
    if (seen.has(name.text) || !ts.isPropertyAssignment(field)) return
    seen.add(name.text)
    const values = unwrap(field.initializer)
    if (!ts.isArrayLiteralExpression(values)) return
    for (const value of values.elements) {
      const candidate = unwrap(value)
      const reference =
        ts.isCallExpression(candidate) &&
        !ts.isOptionalChain(candidate) &&
        directFactory(candidate.expression, provenance, origin) === 'local'
          ? candidate.arguments[0]
          : candidate
      const exact = reference && identity(reference, provenance)
      if (!exact) return
      references.add(exact)
    }
  }
  return references
}

function derivationSource(input: ts.Expression | undefined) {
  const object = input && unwrap(input)
  if (!object || !ts.isObjectLiteralExpression(object)) return
  const fields = new Map<string, ts.Expression>()
  for (const item of object.properties) {
    if (!ts.isPropertyAssignment(item) && !ts.isShorthandPropertyAssignment(item)) return
    if (!ts.isIdentifier(item.name) && !ts.isStringLiteral(item.name)) return
    const name = item.name.text
    if (fields.has(name)) return
    fields.set(name, ts.isPropertyAssignment(item) ? item.initializer : item.name)
  }
  const service = fields.get('service')
  const member = fields.get('member')
  const name = member && unwrap(member)
  if (service && name && ts.isStringLiteralLike(name)) return { service, name: name.text }
}

function occurrence(node: ts.Node): SourceOccurrence {
  const source = node.getSourceFile()
  const offset = node.getStart(source)
  const point = source.getLineAndCharacterOfPosition(offset)
  return Object.freeze({
    file: source.fileName,
    offset,
    line: point.line + 1,
    column: point.character + 1,
  })
}

function structuralReceipt(call: ts.CallExpression, proof: ActivationProof): StructuralWordReceipt {
  const component = occurrence(call)
  const scope = 'normally-returning-activation'
  const word = proof.structural
  if (word?.kind === 'word') {
    const steps = word.steps.map(({ op, identity, site }) =>
      Object.freeze({ op, target: occurrence(identity), at: occurrence(site) }),
    )
    return Object.freeze({ component, scope, status: 'exact', steps: Object.freeze(steps) })
  }
  const obstruction = word?.kind === 'unknown' ? word : proof.obstruction
  return Object.freeze({
    component,
    scope,
    status: 'unknown',
    at: occurrence(obstruction?.node ?? call),
    reason: obstruction?.reason ?? 'The activation has no inspectable closed structural body.',
  })
}

function explicitAsync(callback: Callback): boolean {
  return ts.getModifiers(callback)?.some((part) => part.kind === ts.SyntaxKind.AsyncKeyword) ?? false
}

type ActivationReturnWitness = Extract<
  DirectEffectObligation['evidence'],
  { kind: 'direct-effect-witness' }
>

function plainParameters(callback: Callback): boolean {
  return callback.parameters.every(({ name, initializer }) => ts.isIdentifier(name) && !initializer)
}

function activationReturnWitness(
  callback: Callback,
  program: ts.Program,
): { node: ts.Expression; evidence: ActivationReturnWitness } | undefined {
  if (!callback.body || !plainParameters(callback)) return
  const statement = ts.isBlock(callback.body) ? callback.body.statements[0] : undefined
  const returned = ts.isBlock(callback.body)
    ? statement && ts.isReturnStatement(statement) && statement.expression
    : callback.body
  if (!returned) return

  const call = unwrap(returned)
  if (!ts.isCallExpression(call) || ts.isOptionalChain(call) || call.arguments.length !== 0) return
  const target = unwrap(call.expression)
  const evidence = {
    kind: 'direct-effect-witness',
    property: 'activation-return',
    sites: [range(returned)],
  } as const
  if (
    (ts.isArrowFunction(target) || ts.isFunctionExpression(target)) &&
    !target.asteriskToken &&
    explicitAsync(target) &&
    plainParameters(target) &&
    target.body &&
    ts.isBlock(target.body) &&
    target.body.statements.length === 0
  ) {
    return { node: returned, evidence }
  }
  if (
    !ts.isPropertyAccessExpression(target) ||
    ts.isOptionalChain(target) ||
    !ts.isIdentifier(target.expression) ||
    target.expression.text !== 'Promise' ||
    target.name.text !== 'resolve'
  )
    return

  const library = dirname(resolve(ts.getDefaultLibFilePath(program.getCompilerOptions())))
  const checker = program.getTypeChecker()
  const declarations = [target.expression, target.name].map((name) =>
    checker.getSymbolAtLocation(name)?.valueDeclaration?.getSourceFile(),
  )
  if (
    declarations.every(
      (file) =>
        file && program.isSourceFileDefaultLibrary(file) && dirname(resolve(file.fileName)) === library,
    )
  ) {
    return { node: returned, evidence: { ...evidence, assumption: 'standard-promise-intrinsics' } }
  }
}

function activationProof(
  call: ts.CallExpression,
  provenance: NativeProvenance,
  certificate?: EffectCertificateRecorder,
) {
  return proveActivation(
    call.arguments[0],
    call.arguments[1],
    {
      provenance,
      unwrap,
      reference: (expression) => constructionReference(expression, provenance),
      singleton: (expression) => singletonReference(expression, provenance),
      protocolRegistration: (operation) =>
        protocolRegistrationSignature(provenance.checker.getResolvedSignature(operation)?.declaration),
      method: (operation) => officialMethod(operation, provenance),
    },
    certificate,
  )
}

/** Collect guarded lexical words from the existing source analysis on its finite supported subset. */
export function inspectEffectsCertificates(
  program: ts.Program,
  source: ts.SourceFile,
): readonly EffectsCertificate[] {
  const results: EffectsCertificate[] = []
  if (program.getSourceFile(source.fileName) !== source) return Object.freeze(results)
  const provenance = new NativeProvenance(program.getTypeChecker())
  function visit(node: ts.Node): void {
    if (ts.isCallExpression(node) && isComponentFactory(node.expression, provenance)) {
      const activation = callbackOf(node.arguments[1], provenance)
      const recorder = new EffectCertificateRecorder()
      const proof = activationProof(node, provenance, recorder)
      if (
        activation &&
        proof.complete &&
        proof.effectUpperBound !== undefined &&
        proof.effectLimit !== undefined &&
        proof.effectUpperBound <= proof.effectLimit
      ) {
        const candidate = recorder.finish('activation', node, activation)
        if (candidate) results.push(candidate)
        for (const handler of proof.orderedHandlers.keys()) {
          const handlerRecorder = new EffectCertificateRecorder()
          const result = analyzeOrderedContinuation(handler, provenance, unwrap, handlerRecorder)
          if (result.verdict !== 'verified' || result.upperBound !== 0) continue
          const word = handlerRecorder.finish('ordered-continuation', node, handler)
          if (word) results.push(word)
        }
      }
    }
    ts.forEachChild(node, visit)
  }
  visit(source)
  return Object.freeze(results)
}

export function effectDeclarations(program: ts.Program) {
  const provenance = new NativeProvenance(program.getTypeChecker())
  return {
    singleton: (input: ts.Expression) => singletonReference(input, provenance),
    kind: (call: ts.CallExpression) => constructionReference(call, provenance),
    realm: (input: ts.Expression) =>
      singletonReference(
        input,
        provenance,
        (call) =>
          directFactory(call.expression, provenance, (node) => {
            const file = node.getSourceFile().fileName
            return /(?:^|[/\\])effects[/\\]realm\.(?:d\.)?ts$/.test(file) && inInstalledPackage(file)
          }) === 'defineRealm',
      ),
    projection: (call: ts.CallExpression) => {
      const shape = constructionReference(call, provenance)
      if (typeof shape !== 'object' || !shape.projection) return
      const base = call.arguments[0] && singletonReference(call.arguments[0], provenance)
      return {
        base,
        activate: [...shape.registrations.keys()],
        invoke: [...shape.projection.invocationMembers],
        startup: [...shape.published],
      }
    },
    local: (call: ts.CallExpression) =>
      !ts.isOptionalChain(call) && directFactory(call.expression, provenance, origin) === 'local',
    invocationReferences: (component: ts.CallExpression) => ({
      dependencies: declaredServiceReferences(
        component.arguments[0],
        provenance,
        new Set(['requires', 'optional']),
      ),
      provisions: declaredServiceReferences(
        component.arguments[0],
        provenance,
        new Set(['provides', 'exports']),
      ),
    }),
    activation: (call: ts.CallExpression) => activationProof(call, provenance),
    handlerEntry: (call: ts.CallExpression, scope: ts.ParameterDeclaration) =>
      registeredHandler(call, { scope, symbols: scopeSymbols(scope, provenance) }, provenance),
    componentBody: (call: ts.CallExpression) =>
      !ts.isOptionalChain(call) && isComponentFactory(call.expression, provenance)
        ? callbackOf(call.arguments[1], provenance, undefined, false)
        : undefined,
    runtimeMethod: (call: ts.CallExpression, name: string) => knownRuntimeCall(call, name, provenance),
    runtimeMethodOnArgument: (
      call: ts.CallExpression,
      name: string,
      parameter: ts.ParameterDeclaration,
      actual: ts.Expression,
    ) => {
      const symbol = ts.isIdentifier(parameter.name) && provenance.symbol(parameter.name)
      if (
        symbol &&
        authenticRuntime(actual, provenance) &&
        knownRuntimeCall(call, name, provenance, new Map([[symbol, 'runtime']]))
      )
        return knownCall(actual, provenance)
    },
    fromScope: (call: ts.CallExpression, scope: ts.ParameterDeclaration, phase: string) => {
      if (ts.isOptionalChain(call)) return
      const name =
        officialMethod(call, provenance, phase) ??
        (phase === 'ProviderScope' ? officialMethod(call, provenance, 'CallScope') : undefined)
      if (name && methodFromParameter(call.expression, name, scope, provenance)) return name
    },
    parameterMember: (expression: ts.Expression, parameter: ts.ParameterDeclaration) =>
      parameterMember(expression, parameter, provenance),
    callback: (expression: ts.Expression | undefined) =>
      callbackOf(expression, provenance, undefined, false),
    methods: (expression: ts.Expression | undefined) => methodsOf(expression, provenance, false),
    providerMethods: (expression: ts.Expression | undefined, scope: ts.ParameterDeclaration) => {
      const owner = { scope, symbols: scopeSymbols(scope, provenance) }
      return methodsOf(expression, provenance, false, (input) => {
        const wrapper = knownCall(input, provenance)
        if (wrapper && implementationCall(wrapper, owner, provenance)) {
          return callbackOf(wrapper.arguments[0], provenance, undefined, false)
        }
      })
    },
    protocolRegistration: (call: ts.CallExpression) =>
      protocolRegistrationSignature(provenance.checker.getResolvedSignature(call)?.declaration),
    valueCall: (expression: ts.Expression) => knownCall(expression, provenance),
    member,
  }
}

function topLevelEffect(statement: ts.Statement): ts.CallExpression | undefined {
  let step = statement
  // A native activation effect latches a failure even when the surrounding
  // JavaScript catches it. Argument evaluation must reach the effect first.
  if (ts.isTryStatement(step)) {
    if (step.tryBlock.statements.length !== 1) return
    step = step.tryBlock.statements[0]
  }
  const expression = ts.isExpressionStatement(step)
    ? step.expression
    : ts.isVariableStatement(step) && step.declarationList.declarations.length === 1
      ? step.declarationList.declarations[0].initializer
      : undefined
  const node = expression && unwrap(expression)
  if (
    node &&
    ts.isCallExpression(node) &&
    !ts.isOptionalChain(node) &&
    !node.arguments.some(ts.isSpreadElement)
  )
    return node
}

function stagedRollbackObligations(
  metadata: ts.Expression | undefined,
  activation: Callback,
  provenance: NativeProvenance,
  effectLimit: number | undefined,
): readonly DirectEffectObligation[] {
  const body = activation.body
  const [scope] = activation.parameters
  if (
    !body ||
    !ts.isBlock(body) ||
    body.statements.length > 64 ||
    !scope ||
    explicitAsync(activation) ||
    ('asteriskToken' in activation && activation.asteriskToken)
  )
    return []
  const granted = declaredServiceReferences(
    metadata,
    provenance,
    new Set(['requires', 'optional', 'provides', 'exports']),
    knownCall,
  )
  if (!granted?.size) return []
  const owner = { scope, symbols: scopeSymbols(scope, provenance) }
  const staged: ts.CallExpression[] = []
  const obligations: DirectEffectObligation[] = []
  for (const statement of body.statements) {
    if (ts.isReturnStatement(statement) || ts.isThrowStatement(statement)) break
    const node = topLevelEffect(statement)
    if (!node) continue
    if (registeredHandler(node, owner, provenance)?.callback) {
      const access = registrationMethod(node.expression, provenance)
      const use = access && knownCall(access.base, provenance)
      const method = use && officialMethod(use, provenance, 'ActivationScope')
      const reference = use?.arguments[0]
      const service = reference && knownCall(reference, provenance)
      if (
        use &&
        (method === 'use' || method === 'optional') &&
        methodFromParameter(use.expression, method, scope, provenance) &&
        reference &&
        service &&
        granted.has(service) &&
        constructionReference(reference, provenance)
      )
        staged.push(node)
      continue
    }
    if (
      !staged.length ||
      (effectLimit !== undefined && staged.length >= effectLimit) ||
      node.arguments.length !== 1 ||
      officialMethod(node, provenance, 'ActivationScope') !== 'acquire' ||
      !methodFromParameter(node.expression, 'acquire', scope, provenance)
    )
      continue
    const literal = unwrap(node.arguments[0])
    if (!ts.isObjectLiteralExpression(literal) || literal.properties.length !== 2) continue
    const methods = methodsOf(literal, provenance, false)
    const driver = methods.find(({ name }) => name === 'acquire')?.callback
    if (
      !driver?.body ||
      explicitAsync(driver) ||
      ('asteriskToken' in driver && driver.asteriskToken) ||
      !methods.some(({ name }) => name === 'release')
    )
      continue
    for (const registration of staged) {
      obligations.push({
        kind: 'direct-effects',
        phase: 'activation',
        check: 'staged-rollback',
        verdict: 'verified',
        conditionalOn: 'activation-driver-failure',
        evidence: {
          kind: 'managed-staged-rollback',
          activation: range(activation),
          registration: range(registration),
          acquisition: range(node),
          driver: range(driver),
          driverBody: range(driver.body),
          premises: ['registration-admitted', 'acquisition-driver-threw', 'failed-episode-cleaned'],
        },
        ...range(registration),
      })
    }
  }
  return obligations
}

function inspectComponent(
  call: ts.CallExpression,
  program: ts.Program,
  provenance: NativeProvenance,
  diagnostics: AnalysisDiagnostic[],
  obligations: DirectEffectObligation[],
): StructuralWordReceipt {
  const activation = callbackOf(call.arguments[1], provenance)
  const activationConfig = activationHostConfig(activation, provenance)
  const proof = activationProof(call, provenance)
  const firstObligation = obligations.length
  const lifecycle = new LifecycleCalls(provenance)
  const tested = new Map<
    Callback,
    Set<Phase | 'scoped-operation' | 'provider-local-scope' | 'continuation-handler' | 'timer-handler'>
  >()
  let localCall: ts.CallExpression | undefined
  let publicationCall: ts.CallExpression | undefined
  let scopedStartup: ts.CallExpression | undefined
  let scopedDerivation: ts.CallExpression | undefined
  let continuationObstruction: ts.Node | undefined

  const declaredServices = declaredServiceReferences(
    call.arguments[0],
    provenance,
    new Set(['requires', 'optional']),
  )
  function checkDerivation(node: ts.CallExpression): void {
    const declaredOutputs = declaredServiceReferences(
      call.arguments[0],
      provenance,
      new Set(['provides', 'exports']),
    )
    const input = node.arguments[0] && unwrap(node.arguments[0])
    const grouped = input && ts.isArrayLiteralExpression(input)
    const entries =
      grouped && !input.elements.some(ts.isSpreadElement)
        ? input.elements
        : [grouped ? undefined : input]
    const inputs = entries.map((entry) => {
      const source = derivationSource(entry)
      const identity = source && singletonReference(source.service, provenance)
      const shape = source && constructionReference(source.service, provenance)
      if (!declaredServices || !source || !identity || !shape) return 'unknown'
      const member =
        typeof shape === 'object'
          ? (shape.projection?.invocationRegistrations ?? shape.registrations).get(source.name)
          : undefined
      return declaredServices.has(identity) && member === 'priority' ? 'verified' : 'refuted'
    })
    const badInput = inputs.indexOf('refuted')
    const output = node.arguments[1]
    const identity = output && singletonReference(output, provenance)
    const shape = output && constructionReference(output, provenance)
    const outputVerdict =
      !declaredOutputs || !identity || !shape
        ? 'unknown'
        : declaredOutputs.has(identity) &&
            typeof shape === 'object' &&
            !shape.projection &&
            shape.operations.size > 0 &&
            shape.registrations.size === 0 &&
            shape.observations.size === 0 &&
            shape.published.size === 0
          ? 'verified'
          : 'refuted'
    const verdict =
      !inputs.length || badInput >= 0 || outputVerdict === 'refuted'
        ? 'refuted'
        : inputs.includes('unknown') || outputVerdict === 'unknown'
          ? 'unknown'
          : 'verified'
    const location = range((grouped && entries[badInput]) || node)
    obligations.push({
      kind: 'direct-effects',
      phase: 'derivation-scope',
      check: 'derivation-authority',
      verdict,
      evidence:
        verdict === 'verified'
          ? { kind: 'static-effect-proof', fragment: 'declared-derivation-observation' }
          : { kind: 'direct-effect-source', runtimeGate: 'derivation-observation' },
      ...location,
    })
    if (verdict === 'verified') return
    diagnostics.push(
      sourceIssue(
        verdict === 'refuted'
          ? {
              code: 'EFFECTS_DERIVATION_AUTHORITY',
              path: [],
              message:
                grouped && badInput >= 0
                  ? `Derivation input ${badInput + 1} needs its exact declared dependency and a readable priority member.`
                  : grouped && !inputs.length
                    ? 'A derivation needs at least one input.'
                    : 'A derivation needs exact declared dependencies with readable priority members and a declared operational output.',
            }
          : {
              code: 'EFFECTS_INCOMPLETE',
              path: [],
              message:
                'Could not establish all exact inputs, member rights and the output of the derivation.',
            },
        verdict === 'refuted' ? 'refusal' : 'unknown',
        location,
      ),
    )
  }
  function checkStartupRead(node: ts.CallExpression, owner: Owner): void {
    const target = node.arguments[0]
    const identity = target && singletonReference(target, provenance)
    const reference = target && constructionReference(target, provenance)
    const authentic = startupRead(node, owner, provenance)
    const hasMember = typeof reference === 'object' && reference.published.size > 0
    const grant = declaredServices && identity ? declaredServices.has(identity) : undefined
    const verdict =
      !authentic || grant === undefined || !reference
        ? 'unknown'
        : hasMember && grant
          ? 'verified'
          : 'refuted'
    const location = range(node)
    obligations.push({
      kind: 'direct-effects',
      phase: 'startup-scope',
      check: 'startup-read-authority',
      verdict,
      evidence:
        verdict === 'verified'
          ? { kind: 'static-effect-proof', fragment: 'declared-startup-observation' }
          : { kind: 'direct-effect-source', runtimeGate: 'startup-observation' },
      ...location,
    })
    if (verdict === 'verified') return
    diagnostics.push(
      sourceIssue(
        verdict === 'refuted'
          ? {
              code: 'EFFECTS_STARTUP_AUTHORITY',
              path: [],
              message: hasMember
                ? 'Startup reads require the same service or projection reference declared by the component.'
                : 'This service capability has no published startup members.',
            }
          : {
              code: 'EFFECTS_INCOMPLETE',
              path: [],
              message:
                'Could not establish exact startup scope, dependency identity and observation rights.',
            },
        verdict === 'refuted' ? 'refusal' : 'unknown',
        location,
      ),
    )
  }
  function check(
    phase: Phase,
    target: ts.Node,
    issues: ReadonlySet<Check>,
    callbackProof?: CallbackProof,
    deferredScope = false,
    lifecycleWitness?: DirectEffectObligation['evidence'],
    hostBorrows: readonly Extract<DirectEffectObligation['evidence'], { kind: 'host-contract' }>[] = [],
    returnedPromise?: ActivationReturnWitness,
  ): void {
    const tests: readonly Check[] =
      phase === 'activation'
        ? ['synchronous-activation', 'scope-lifetime', 'managed-effects', 'bounded-effects']
        : ['scope-lifetime', 'managed-effects', 'bounded-effects']
    const complete =
      phase === 'activation'
        ? proof.complete
        : phase !== 'local-scope' &&
          phase !== 'startup-scope' &&
          phase !== 'derivation-scope' &&
          phase !== 'publication-scope' &&
          !deferredScope &&
          callbackProof?.complete === true
    for (const obligation of tests) {
      let verified = complete
      if (phase === 'activation' && obligation === 'synchronous-activation')
        verified = proof.synchronous
      if (phase === 'activation' && obligation === 'scope-lifetime') {
        verified =
          complete &&
          proof.startup.length === 0 &&
          proof.orderedHandlers.size === 0 &&
          [
            ...proof.handlers.values(),
            ...proof.timerHandlers.values(),
            ...proof.providers.values(),
          ].every((deferred) => deferred.complete)
      }
      if (phase === 'activation' && obligation === 'managed-effects' && proof.startup.length !== 0) {
        verified = false
      }
      if (phase === 'activation' && obligation === 'bounded-effects') {
        verified =
          complete &&
          proof.effectLimit !== undefined &&
          proof.effectUpperBound !== undefined &&
          proof.effectUpperBound <= proof.effectLimit
      }
      if (obligation === 'scope-lifetime' && hostBorrows.length) verified = false
      const verdict = issues.has(obligation) ? 'refuted' : verified ? 'verified' : 'unknown'
      const runtimeGate =
        obligation === 'synchronous-activation'
          ? 'synchronous-activation'
          : obligation === 'scope-lifetime'
            ? 'revoked-capability'
            : obligation === 'bounded-effects' && phase === 'activation'
              ? 'activation-effect-limit'
              : obligation === 'bounded-effects' && phase === 'derivation-scope'
                ? 'derivation-lease-limit'
                : undefined
      const evidence: DirectEffectObligation['evidence'] =
        verdict === 'verified'
          ? {
              kind: 'static-effect-proof',
              fragment:
                obligation === 'synchronous-activation' ? 'return-convention' : 'closed-callback',
              ...(obligation === 'bounded-effects'
                ? phase === 'activation'
                  ? { effectUpperBound: proof.effectUpperBound, effectLimit: proof.effectLimit }
                  : { effectUpperBound: 0 }
                : {}),
            }
          : obligation === 'scope-lifetime' && verdict === 'unknown' && hostBorrows.length === 1
            ? hostBorrows[0]
            : obligation === 'synchronous-activation' && returnedPromise
              ? returnedPromise
              : obligation === 'managed-effects' && lifecycleWitness
                ? lifecycleWitness
                : {
                    kind: 'direct-effect-source',
                    ...(runtimeGate && { runtimeGate }),
                    ...(obligation === 'bounded-effects' &&
                      phase === 'activation' && {
                        effectUpperBound: proof.effectUpperBound,
                        effectLimit: proof.effectLimit,
                      }),
                  }
      obligations.push({
        kind: 'direct-effects',
        phase,
        check: obligation,
        verdict,
        evidence,
        ...range(target),
      })
    }
  }

  function scopeIssue(node: ts.Node, message: string): void {
    diagnostics.push(
      sourceIssue({ code: 'EFFECTS_SCOPE_ESCAPE', path: [], message }, 'refusal', range(node)),
    )
  }

  function inspect(
    callback: Callback,
    phase: Phase,
    scopeIndex?: number,
    outer?: Owner,
    providerScope = false,
    continuationIndex?: number,
  ): void {
    const timer = phase === 'handler' && scopeIndex === 0
    const audit = timer
      ? 'timer-handler'
      : continuationIndex !== undefined
        ? 'continuation-handler'
        : providerScope
          ? phase === 'local-scope'
            ? 'provider-local-scope'
            : 'scoped-operation'
          : phase
    let phases = tested.get(callback)
    if (!phases) tested.set(callback, (phases = new Set()))
    if (phases.has(audit)) return
    phases.add(audit)
    const parameter = scopeIndex === undefined ? undefined : callback.parameters[scopeIndex]
    const continuation =
      continuationIndex === undefined ? undefined : callback.parameters[continuationIndex]
    const owner = {
      symbols: new Set([
        ...scopeSymbols(parameter, provenance, phase === 'publication-scope'),
        ...scopeSymbols(continuation, provenance),
      ]),
      scope: parameter,
      providerScope,
      localScope: phase === 'local-scope',
      publicationScope: phase === 'publication-scope',
      startupScope: phase === 'startup-scope',
      derivationScope: phase === 'derivation-scope',
    }
    const issues = new Set<Check>()
    const reject = (kind: Check, node: ts.Node, code: string, message: string) => {
      issues.add(kind)
      diagnostics.push(sourceIssue({ code, path: [], message }, 'refusal', range(node)))
    }
    const synchronous = (node: ts.Node) => {
      if (issues.has('synchronous-activation')) return
      reject(
        'synchronous-activation',
        node,
        'EFFECTS_ASYNC_ACTIVATION',
        'Activation must complete synchronously. Register asynchronous business work as a handler.',
      )
    }
    const invalidConvention =
      phase === 'activation' &&
      (explicitAsync(callback) || ('asteriskToken' in callback && !!callback.asteriskToken))
    const returnedPromise =
      phase === 'activation' && !invalidConvention
        ? activationReturnWitness(callback, program)
        : undefined
    if (invalidConvention) synchronous(callback)
    else if (returnedPromise) synchronous(returnedPromise.node)
    if (outer) {
      const deferred =
        phase === 'operation'
          ? proof.providers.get(callback)
          : timer
            ? proof.timerHandlers.get(callback)
            : continuationIndex !== undefined
              ? proof.orderedHandlers.get(callback)
              : undefined
      const sources = deferred ? { symbols: new Set([...outer.symbols, ...deferred.authority]) } : outer
      const retained = captures(
        callback,
        sources,
        provenance,
        phase === 'operation' ? activation : undefined,
      )
      if (retained) {
        issues.add('scope-lifetime')
        const authority = outer.startupScope ? 'startup' : 'activation'
        const message =
          phase === 'startup-scope'
            ? 'This startup computation captures activation authority, which closes before startup runs.'
            : phase === 'derivation-scope'
              ? 'This derivation captures activation authority, which closes before preparation.'
              : phase === 'operation'
                ? `This operation captures ${authority} authority, which closes before the operation runs.`
                : 'This handler captures activation authority, which closes before dispatch. Use its invocation scope.'
        scopeIssue(retained, message)
      }
    }
    const startupCaptures = new Set<ts.Node>()
    function inspectImplementation(call: ts.CallExpression, sources: Owner): void {
      if (!implementationCall(call, sources, provenance)) return
      const body = callbackOf(call.arguments[0], provenance, undefined, false)
      if (body) inspect(body, 'operation', 0, sources, true)
    }
    let lifecycleWitness: DirectEffectObligation['evidence'] | undefined
    const reportedCalls = new Map<ts.CallExpression, Set<ts.CallExpression>>()
    const checkedReleases = new Set<Callback>()
    const checkedDriverBodies = new Set<Callback>()
    function inspectLifecycleCalls(
      body: Callback,
      driver?: { site: ts.CallExpression; release: boolean },
      invocation?: ts.ParameterDeclaration,
    ): void {
      lifecycle.visit(body, invocation, ({ method, path, cancellation }) => {
        const reaction = method === 'react'
        if (!reaction && driver && !driver.release) return
        const location = path.find((site) => site.getSourceFile() === call.getSourceFile())
        const anchor = location ?? driver?.site ?? call
        const sink = path[path.length - 1]
        const recorded = reportedCalls.get(anchor) ?? new Set()
        if (recorded.has(sink)) return
        recorded.add(sink)
        reportedCalls.set(anchor, recorded)
        lifecycleWitness ??= {
          kind: 'direct-effect-witness',
          property: reaction ? 'host-reaction' : 'host-lifecycle-wait',
          sites: (driver ? [driver.site, ...path] : path).map(range),
        }
        const context = reaction
          ? 'Attach reactions from outside managed callbacks.'
          : driver?.release
            ? 'A managed release cannot wait for lifecycle work.'
            : cancellation
              ? 'An invocation cancellation listener cannot wait for lifecycle work.'
              : 'Wait from the caller outside the managed callback.'
        const helper =
          path.length > (cancellation ? 2 : 1)
            ? reaction
              ? ' This call reaches the attachment through a known helper.'
              : ' This call reaches the wait through a known helper.'
            : ''
        reject(
          'managed-effects',
          anchor,
          'EFFECTS_AMBIENT',
          `runtime.${method} belongs at the host boundary. ${context}${helper}`,
        )
      })
    }
    function inspectDriverCalls(
      callback: Callback,
      site: ts.CallExpression,
      release: boolean,
      reference?: ts.Expression,
    ): void {
      const checked = release ? checkedReleases : checkedDriverBodies
      if (checked.has(callback) || (reference && lifecycle.callback(reference) !== callback)) return
      checked.add(callback)
      inspectLifecycleCalls(callback, { site, release })
    }
    function startupCapture(driver: Callback, sources: Owner, projection: boolean): void {
      if (projection) {
        directNodes(driver, (node) => {
          if (ts.isCallExpression(node)) inspectImplementation(node, sources)
        })
      }
      const retained = captures(driver, sources, provenance, callback, projection)
      if (!retained || startupCaptures.has(retained)) return
      startupCaptures.add(retained)
      issues.add('scope-lifetime')
      scopeIssue(
        retained,
        'A startup driver captures activation authority, which closes before the driver runs.',
      )
    }
    function returns(expression: ts.Expression): void {
      if (containsAuthority(expression, owner, provenance)) {
        issues.add('scope-lifetime')
        scopeIssue(
          expression,
          'The return value carries effect authority beyond the callback lifetime.',
        )
      }
    }
    if (callback.body && !ts.isBlock(callback.body)) returns(callback.body)
    const invocation = phase === 'handler' || phase === 'local-scope' || providerScope
    inspectLifecycleCalls(callback, undefined, invocation ? parameter : undefined)

    directNodes(callback, (node) => {
      if (phase === 'activation' && ts.isAwaitExpression(node)) synchronous(node)
      if (ts.isReturnStatement(node) && node.expression) returns(node.expression)
      const written = writeTarget(node)
      if (
        (phase === 'activation' || phase === 'startup-scope' || phase === 'derivation-scope') &&
        written &&
        globalTarget(written, provenance)
      ) {
        reject(
          'managed-effects',
          written,
          'EFFECTS_AMBIENT',
          'Writing to globalThis is an ambient host effect.',
        )
      }
      if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
        const root = rootOf(node.left)
        const target = provenance.symbol(root)?.valueDeclaration
        const external = globalTarget(node.left, provenance) || (target && !inside(target, callback))
        if (external && containsAuthority(node.right, owner, provenance)) {
          issues.add('scope-lifetime')
          scopeIssue(node, 'Effect authority is assigned to storage outside this callback.')
        }
      }
      if (!ts.isCallExpression(node)) return
      if (phase === 'startup-scope' && officialMethod(node, provenance, 'StartupScope') === 'read') {
        checkStartupRead(node, owner)
      }
      if (phase === 'activation' || phase === 'startup-scope') inspectImplementation(node, owner)
      if (phase === 'activation' && startupScopeCall(node, owner, provenance)) {
        scopedStartup ??= node
        const body = callbackOf(node.arguments[0], provenance, undefined, false)
        if (body) inspect(body, 'startup-scope', 0, owner)
        else check('startup-scope', node, new Set())
      } else if (phase === 'activation' && derivationCall(node, owner, provenance)) {
        scopedDerivation ??= node
        checkDerivation(node)
        const body = callbackOf(node.arguments[2], provenance, undefined, false)
        if (body) inspect(body, 'derivation-scope', 1, owner)
        else check('derivation-scope', node, new Set())
      } else if (
        phase !== 'activation' &&
        phase !== 'startup-scope' &&
        phase !== 'derivation-scope' &&
        localScopeCall(node, owner, provenance)
      ) {
        localCall ??= node
        const child = callbackOf(node.arguments[0], provenance, undefined, false)
        if (child) inspect(child, 'local-scope', 0, undefined, owner.providerScope)
        else check('local-scope', node, new Set())
      } else if (
        (phase === 'handler' || phase === 'operation' || phase === 'local-scope') &&
        publicationScopeCall(node, owner, provenance)
      ) {
        publicationCall ??= node
        const body = callbackOf(node.arguments[1], provenance, undefined, false)
        if (body) inspect(body, 'publication-scope', 0)
        else check('publication-scope', node, new Set())
      }
      const host = hostProtocolCall(node, provenance)
      if (host) {
        const scope =
          phase === 'startup-scope'
            ? 'startup scope'
            : phase === 'derivation-scope'
              ? 'derivation scope'
              : phase === 'activation'
                ? 'activation scope'
                : 'invocation scope'
        reject(
          'managed-effects',
          node,
          'EFFECTS_AMBIENT',
          `${host} belongs at the host boundary. Use the ${scope} in this callback.`,
        )
      }
      const ambient = ambientCall(node, phase, program, provenance)
      if (ambient)
        reject(
          'managed-effects',
          node,
          'EFFECTS_AMBIENT',
          `Calling ${ambient} directly is an ambient host effect.`,
        )
      if (phase === 'activation') {
        const handler = registeredHandler(node, owner, provenance)
        if (handler) {
          const { callback, scopeIndex } = handler
          if (callback)
            inspect(callback, 'handler', scopeIndex, owner, false, scopeIndex === 2 ? 1 : undefined)
          return
        }
      }
      const name = officialMethod(node, provenance)
      const accessed = member(node.expression)
      if (!name || !owned(accessed?.base ?? node.expression, owner, provenance)) return
      if (phase === 'activation' && (name === 'timeout' || name === 'interval')) {
        const handler = callbackOf(node.arguments[1], provenance)
        if (handler) inspect(handler, 'handler', 0, owner)
      }
      if ((phase === 'activation' || phase === 'startup-scope') && name === 'provide') {
        const reference = node.arguments[0] && constructionReference(node.arguments[0], provenance)
        if (typeof reference === 'object' || reference === 'operational') {
          // A named binding may be reassigned before a mixed provider captures it.
          const methods = methodsOf(node.arguments[1], provenance, reference === 'operational')
          if (typeof reference === 'object') {
            const known = new Set(methods.map(({ name }) => name))
            if ([...reference.operations].some((name) => !known.has(name))) return
          }
          for (const method of methods) {
            if (typeof reference === 'object' && reference.operations.has(method.name)) {
              inspect(method.callback, 'operation', undefined, owner)
            } else if (reference === 'operational') {
              inspect(method.callback, 'handler', undefined, owner)
            }
          }
        }
      }
      if (phase === 'activation' && (name === 'start' || name === 'provideAsync')) {
        for (const method of methodsOf(node.arguments[name === 'start' ? 0 : 1], provenance)) {
          if (
            method.name === 'acquire' ||
            method.name === 'release' ||
            (name === 'provideAsync' && method.name === 'operations')
          ) {
            // Named declarations can be reassigned in JavaScript. The closed fragment
            // supplies the release declaration only after checking its lexical uses.
            if (method.name !== 'release' || !ts.isFunctionDeclaration(method.callback)) {
              startupCapture(method.callback, owner, method.name === 'operations')
            }
            inspectDriverCalls(method.callback, node, method.name === 'release', method.reference)
          }
        }
      }
      if (name === 'acquire') {
        const scopeInterface =
          phase === 'derivation-scope'
            ? 'DerivationScope'
            : phase === 'startup-scope'
              ? 'StartupScope'
              : invocation
                ? 'CallScope'
                : undefined
        if (
          scopeInterface &&
          officialMethod(node, provenance, scopeInterface) === 'acquire' &&
          methodFromParameter(node.expression, 'acquire', parameter, provenance) &&
          !ts.isOptionalChain(node)
        ) {
          const argument = scopeInterface === 'CallScope' ? 1 : 0
          const driver =
            node.arguments.length === argument + 1 &&
            ownDriver(
              node.arguments[argument],
              activation?.body && ts.isBlock(activation.body) ? activation.body : undefined,
              callback.body && ts.isBlock(callback.body) ? callback.body : undefined,
              provenance,
            )
          if (driver) {
            const completion = keepsLeaseMethods(node, callback, provenance)
              ? inspectManagedRelease(driver, provenance)
              : { disposition: 'unresolved' as const, boundary: node }
            const { disposition } = completion
            const verdict =
              disposition === 'joined' ? 'verified' : disposition === 'detached' ? 'refuted' : 'unknown'
            obligations.push({
              ...range(driver.release),
              kind: 'direct-effects',
              phase,
              check: 'resource-release-completion',
              verdict,
              ...(verdict !== 'unknown' && { conditionalOn: 'managed-release-admitted' }),
              evidence: {
                kind: 'resource-release-completion',
                disposition,
                scopeCall: range(node),
                acquireEntry: range(driver.acquire),
                releaseEntry: range(driver.release),
                boundary: range(completion.boundary),
                ...(completion.disposition !== 'unresolved' && {
                  site: range(completion.site),
                  operation: range(completion.operation),
                  factory: range(completion.factory),
                  assumptions:
                    disposition === 'detached'
                      ? [...managedReleaseAssumptions, 'release-site-reached']
                      : managedReleaseAssumptions,
                }),
              },
            })
            if (completion.disposition === 'detached') {
              diagnostics.push(
                sourceIssue(
                  {
                    code: 'EFFECTS_RESOURCE_RELEASE_COMPLETION',
                    path: [],
                    message:
                      'When this release site is reached, the driver discards the acquired lease method’s Promise. Await it or return it so retirement waits for settlement.',
                  },
                  'refusal',
                  range(completion.site),
                ),
              )
            }
          }
        }
        if (
          phase === 'startup-scope' &&
          activation &&
          parameter &&
          officialMethod(node, provenance, 'StartupScope') === 'acquire' &&
          methodFromParameter(node.expression, 'acquire', parameter, provenance)
        ) {
          const driver =
            node.arguments.length === 1 && builtInResourceDriver(node.arguments[0], provenance)
          if (driver) {
            const site = range(node)
            obligations.push({
              ...site,
              kind: 'direct-effects',
              phase,
              check: 'async-work-ownership',
              verdict: 'verified',
              conditionalOn: 'admitted-startup-resource',
              evidence: {
                kind: 'async-work-ownership',
                ownership: 'framework-resource',
                admission: 'conditional-on-success',
                site,
                helpers: [],
                builtInDriver: driver,
              },
            })
          }
          const handoff = sqliteStartupHandoff(node, activation, callback, provenance)
          if (handoff) {
            const { disposition } = handoff
            const location = range(
              disposition === 'abandoned-before-transfer' ? handoff.boundary : node,
            )
            const verdict =
              disposition === 'protected-transfer'
                ? 'verified'
                : disposition === 'abandoned-before-transfer'
                  ? 'refuted'
                  : 'unknown'
            obligations.push({
              ...location,
              kind: 'direct-effects',
              phase,
              check: 'native-resource-handoff',
              verdict,
              ...(verdict !== 'unknown' && { conditionalOn: 'native-resource-opened' }),
              evidence: {
                kind: 'native-resource-handoff',
                contract: 'node-sqlite-database-sync',
                assumptions: [
                  'standard-node-sqlite-intrinsics',
                  'standard-js-intrinsics',
                  'non-thenable-fresh-lease-record',
                ],
                acquisition: range(handoff.acquisition),
                acquireEntry: range(handoff.acquireEntry),
                releaseEntry: range(handoff.releaseEntry),
                scopeCall: range(node),
                boundary: range(handoff.boundary),
                ...(handoff.disposition === 'protected-transfer'
                  ? {
                      disposition: handoff.disposition,
                      lease: range(handoff.lease),
                      compensation: range(handoff.compensation),
                      transfer: range(handoff.transfer),
                      release: range(handoff.release),
                    }
                  : { disposition: handoff.disposition }),
              },
            })
            if (verdict === 'refuted') {
              diagnostics.push(
                sourceIssue(
                  {
                    code: 'EFFECTS_NATIVE_RESOURCE_HANDOFF',
                    path: [],
                    message:
                      'After a successful SQLite allocation, this path throws before releasing or transferring the acquired connection.',
                  },
                  'refusal',
                  location,
                ),
              )
            }
          }
        }
        const index =
          phase === 'activation' || phase === 'startup-scope' || phase === 'derivation-scope' ? 0 : 1
        for (const method of methodsOf(node.arguments[index], provenance)) {
          if (method.name !== 'acquire' && method.name !== 'release') continue
          inspectDriverCalls(method.callback, node, method.name === 'release', method.reference)
          if (method.name !== 'release') continue
          const captured = captures(method.callback, owner, provenance)
          if (captured) {
            issues.add('scope-lifetime')
            scopeIssue(captured, 'Resource cleanup runs after this effect scope has closed.')
          }
        }
      }
    })
    if (phase === 'activation') {
      for (const driver of proof.startup) {
        inspectDriverCalls(driver.node, driver.site, driver.release)
        startupCapture(
          driver.node,
          { ...owner, symbols: new Set([...owner.symbols, ...driver.authority]) },
          driver.projection,
        )
      }
    }
    const hostBorrows: Extract<DirectEffectObligation['evidence'], { kind: 'host-contract' }>[] = []
    if (
      phase === 'handler' ||
      phase === 'local-scope' ||
      (phase === 'operation' && providerScope && (parameter || activationConfig))
    ) {
      const typedFrameworkWork = (call: ts.CallExpression) => {
        const method = officialMethod(call, provenance, 'CallScope')
        return (
          method === 'withScope' ||
          method === 'withPublication' ||
          method === 'acquire' ||
          officialMethod(call, provenance, 'ProviderScope') === 'withScope'
        )
      }
      for (const fact of asyncOwnershipSites(callback, parameter, {
        program,
        provenance,
        typedFrameworkWork,
        providerScope,
        activationConfig,
        nativeFiles: true,
      })) {
        const location = range(fact.helpers[0] ?? fact.node)
        if ('fileHandoff' in fact) {
          const source = fact.fileHandoff
          obligations.push({
            kind: 'direct-effects',
            phase,
            check: 'native-file-handoff',
            verdict: fact.verdict,
            ...(fact.verdict !== 'unknown' && { conditionalOn: 'native-file-opened' }),
            evidence: {
              kind: 'native-file-handoff',
              acquisition: range(source.acquisition),
              acquireCall: range(source.acquireCall),
              releaseCall: range(source.releaseCall),
              factory: range(source.factory),
              scopeCall: range(fact.node),
              assumptions: ['standard-node-file-intrinsics', 'standard-js-intrinsics'],
              ...(source.disposition === 'protected-transfer'
                ? {
                    disposition: source.disposition,
                    protectedSetup: range(source.protectedSetup),
                    compensation: range(source.compensation),
                    transfer: range(source.transfer),
                    release: range(source.release),
                    releaseEntry: range(source.releaseEntry),
                  }
                : source.disposition === 'abandoned-before-transfer'
                  ? {
                      disposition: source.disposition,
                      boundary: range(source.boundary),
                      thrown: range(source.boundary.expression),
                    }
                  : { disposition: source.disposition, boundary: range(source.boundary) }),
            },
            ...range(fact.node),
          })
          if (source.disposition === 'abandoned-before-transfer') {
            diagnostics.push(
              sourceIssue(
                {
                  code: 'EFFECTS_NATIVE_FILE_HANDOFF',
                  path: [],
                  message:
                    'This driver throws after opening a FileHandle and before it can transfer ownership or close the handle.',
                },
                'refusal',
                range(fact.node),
              ),
            )
          }
          continue
        }
        if ('fileRelease' in fact) {
          const release = fact.fileRelease
          obligations.push({
            kind: 'direct-effects',
            phase,
            check: 'native-file-release',
            verdict: fact.verdict,
            ...(fact.verdict !== 'unknown' && {
              conditionalOn:
                fact.ownership === 'managed-driver' ? 'managed-file-admitted' : 'native-file-opened',
            }),
            evidence: {
              kind: 'native-file-release',
              ownership: fact.ownership,
              disposition: release.disposition,
              acquisition: range(fact.node),
              boundary: range(release.boundary),
              helpers: fact.helpers.map(range),
              ...('close' in release && { close: range(release.close) }),
              ...('otherAcquisition' in release && {
                otherAcquisition: range(release.otherAcquisition),
              }),
              assumption: 'standard-node-file-intrinsics',
              ...(release.disposition === 'joined-close' && { physicalClose: 'if-close-fulfills' }),
              ...(release.promiseIntrinsic && { promiseAssumption: 'standard-promise-intrinsics' }),
            },
            ...location,
          })
          if (fact.verdict === 'refuted') {
            diagnostics.push(
              sourceIssue(
                {
                  code: 'EFFECTS_NATIVE_FILE_RELEASE',
                  path: [],
                  message:
                    'This release path reaches completion without joining close on the acquired FileHandle.',
                },
                'refusal',
                range('close' in release ? release.close : release.boundary),
              ),
            )
          }
          continue
        }
        if ('nativeFile' in fact) {
          obligations.push({
            kind: 'direct-effects',
            phase,
            check: 'async-work-ownership',
            verdict: fact.verdict,
            ...(fact.verdict !== 'unknown' && { conditionalOn: 'native-file-start' }),
            evidence: {
              kind: 'native-file-work',
              operation: 'node:fs/promises.open',
              completion: fact.nativeFile.completion,
              site: range(fact.node),
              boundary: range(fact.nativeFile.at),
              helpers: fact.helpers.map(range),
              assumption: 'standard-node-file-intrinsics',
              ...(fact.nativeFile.promiseIntrinsic && {
                promiseAssumption: 'standard-promise-intrinsics',
              }),
            },
            ...location,
          })
          if (fact.verdict === 'refuted') {
            diagnostics.push(
              sourceIssue(
                {
                  code: 'EFFECTS_DETACHED_FILE_WORK',
                  path: [],
                  message:
                    'The invocation completion does not join this native file task. Wait for the work or acquire it through a managed resource driver.',
                },
                'refusal',
                location,
              ),
            )
          }
          continue
        }
        const host: Extract<DirectEffectObligation['evidence'], { kind: 'host-contract' }> | undefined =
          fact.verdict === 'unknown' && fact.host
            ? {
                kind: 'host-contract',
                site: range(fact.node),
                configurationPath: fact.host.configurationPath,
                completion: fact.host.completion,
                contracts: fact.host.borrowed.length
                  ? ['host-completion', 'borrow-no-retention']
                  : ['host-completion'],
                borrowed: fact.host.borrowed.map(range),
              }
            : undefined
        if (host?.borrowed.length) {
          hostBorrows.push({ ...host, contracts: ['borrow-no-retention'] })
        }
        const requestedResource =
          fact.verdict === 'verified' && fact.ownership === 'framework-resource'
            ? installedBuiltInResource(fact.node.arguments[0], provenance)
            : undefined
        const requestedDriver = requestedResource && fact.node.arguments[1]
        const driver =
          requestedResource && builtInResourceDriver(requestedDriver, provenance, requestedResource)
        if (requestedResource && requestedDriver && !driver) {
          const location = range(requestedDriver)
          obligations.push({
            ...location,
            kind: 'direct-effects',
            phase,
            check: 'resource-driver-contract',
            verdict: 'unknown',
            evidence: {
              kind: 'unproved-resource-driver',
              contract: requestedResource.evidence.kind,
              driver: location,
            },
          })
          diagnostics.push(
            sourceIssue(
              {
                code: 'EFFECTS_RESOURCE_DRIVER_CONTRACT',
                path: [],
                message:
                  'The driver for ' +
                  requestedResource.resource +
                  ' lacks the installed ' +
                  requestedResource.factory +
                  ' contract.',
              },
              'unknown',
              location,
            ),
          )
        }
        obligations.push({
          kind: 'direct-effects',
          phase,
          check: 'async-work-ownership',
          verdict: fact.verdict,
          ...(fact.verdict === 'verified' &&
            (fact.ownership === 'framework-publication' || fact.ownership === 'framework-resource') && {
              conditionalOn: 'admitted-invocation',
            }),
          evidence:
            fact.verdict === 'verified'
              ? {
                  kind: 'async-work-ownership',
                  ownership: fact.ownership,
                  admission: 'conditional-on-success',
                  site: range(fact.node),
                  helpers: fact.helpers.map(range),
                  ...(driver && { builtInDriver: driver }),
                  ...(fact.ownership === 'source-joined' && {
                    assumption: 'standard-scheduler-intrinsics',
                  }),
                  ...(fact.ownership === 'source-joined' &&
                    fact.promiseJoinBoundary && {
                      promiseAssumption: 'standard-promise-intrinsics',
                      boundary: range(fact.promiseJoinBoundary),
                    }),
                }
              : fact.verdict === 'refuted'
                ? {
                    kind: 'direct-effect-witness',
                    property: 'detached-invocation-authority',
                    sites: [range(fact.node), range(fact.borrow)],
                    assumption: 'standard-scheduler-intrinsics',
                  }
                : (host ?? { kind: 'direct-effect-source', runtimeGate: 'invocation-work-ownership' }),
          ...location,
        })
        if (fact.verdict === 'verified' && fact.ownership === 'framework-child') {
          localCall ??= fact.node
          if (fact.child) inspect(fact.child, 'local-scope', 0, undefined, providerScope)
        } else if (fact.verdict === 'verified' && fact.ownership === 'framework-publication') {
          publicationCall ??= fact.node
          if (fact.child) inspect(fact.child, 'publication-scope', 0)
          else if (fact.helpers.length || !publicationScopeCall(fact.node, owner, provenance))
            check('publication-scope', fact.node, new Set())
        }
        if (fact.verdict === 'refuted') {
          diagnostics.push(
            sourceIssue(
              {
                code: 'EFFECTS_DETACHED_INVOCATION',
                path: [],
                message:
                  'This raw scheduler retains an invocation capability after the synchronous handler closes. Join the work or use scope.withScope.',
              },
              'refusal',
              location,
            ),
          )
        }
      }
    }
    const callbackProof = (
      timer ? proof.timerHandlers : phase === 'operation' ? proof.providers : proof.handlers
    ).get(callback)
    check(
      phase,
      callback,
      issues,
      callbackProof,
      providerScope || continuationIndex !== undefined,
      lifecycleWitness,
      hostBorrows,
      returnedPromise?.evidence,
    )
    if (continuationIndex !== undefined) {
      const result = analyzeOrderedContinuation(callback, provenance, unwrap)
      let evidence: DirectEffectObligation['evidence']
      if (result.verdict === 'refuted') {
        const sites = Object.freeze(result.witness.map((node) => Object.freeze(range(node))))
        const finalCall = sites.at(-1)
        const location =
          finalCall?.file === callback.getSourceFile().fileName ? finalCall : range(callback)
        diagnostics.push(
          sourceIssue(
            {
              code: 'EFFECTS_CONTINUATION_REUSE',
              path: [],
              message: result.promiseIntrinsic
                ? 'Under standard Promise intrinsics, this invocation path attempts to use the same continuation twice.'
                : 'If this handler is invoked, this path attempts to use the same continuation twice.',
            },
            'refusal',
            location,
          ),
        )
        evidence = {
          kind: 'direct-effect-witness',
          property: 'one-shot-continuation',
          sites,
          ...(result.promiseIntrinsic && { assumption: 'standard-promise-intrinsics' }),
        }
      } else if (result.verdict === 'verified') {
        evidence = {
          kind: 'static-effect-proof',
          fragment: result.helperCalls
            ? 'compositional-affine-continuation'
            : 'call-local-continuation',
          continuationUpperBound: result.upperBound,
          ...(result.helperCalls && { helperCalls: result.helperCalls }),
          ...(result.promiseIntrinsic && { assumption: 'standard-promise-intrinsics' }),
        }
      } else {
        continuationObstruction ??= result.at
        const candidate = result.candidate
        const attemptRange = ({ site, via }: NonNullable<typeof candidate>['attempts'][number]) =>
          Object.freeze({
            site: Object.freeze(range(site)),
            via: Object.freeze(via.map((call) => Object.freeze(range(call)))),
          })
        evidence = {
          kind: 'direct-effect-source',
          runtimeGate: 'one-shot-continuation',
          unknownReason: result.reason,
          ...(candidate && {
            continuationCandidate: Object.freeze({
              attempts: Object.freeze([
                attemptRange(candidate.attempts[0]),
                attemptRange(candidate.attempts[1]),
              ] as const),
              openPremises: Object.freeze([...candidate.openPremises]),
            }),
          }),
        }
      }
      obligations.push({
        kind: 'direct-effects',
        phase,
        check: 'ordered-continuation',
        conditionalOn: 'admitted-invocation',
        verdict: result.verdict,
        evidence,
        ...range(callback),
      })
    }
  }

  if (activation) {
    inspect(activation, 'activation', 0)
    if (callbackOf(call.arguments[1], provenance, undefined, false) === activation) {
      obligations.push(
        ...stagedRollbackObligations(call.arguments[0], activation, provenance, proof.effectLimit),
      )
    }
    const owner = { symbols: scopeSymbols(activation.parameters[0], provenance) }
    for (const handler of proof.handlers.keys()) inspect(handler, 'handler', 1, owner)
    for (const handler of proof.timerHandlers.keys()) inspect(handler, 'handler', 0, owner)
    for (const handler of proof.orderedHandlers.keys()) inspect(handler, 'handler', 2, owner, false, 1)
    for (const [method, provider] of proof.providers) {
      inspect(method, 'operation', provider.scoped ? 0 : undefined, owner, provider.scoped)
    }
  } else check('activation', call, new Set())
  if (obligations.slice(firstObligation).some(({ verdict }) => verdict === 'unknown')) {
    const incomplete =
      proof.obstruction ??
      [...proof.handlers.values(), ...proof.timerHandlers.values(), ...proof.providers.values()].find(
        (deferred) => !deferred.complete,
      )?.obstruction
    const driver = proof.startup[0]
    const ordered = proof.orderedHandlers.values().next().value
    diagnostics.push(
      sourceIssue(
        {
          code: 'EFFECTS_INCOMPLETE',
          path: [],
          message:
            (publicationCall &&
              'Publication scope work requires separate evidence. The runtime checks the selected binding and revokes its operation facade.') ??
            (localCall &&
              'Local scope body work requires separate evidence, including detached promises.') ??
            (scopedDerivation &&
              'Derivation termination, release contracts and detached work require independent evidence.') ??
            (scopedStartup &&
              'Startup scope termination, release contracts and detached work require independent evidence.') ??
            incomplete?.reason ??
            (driver
              ? 'Managed startup driver termination and host effects require independent evidence.'
              : ordered
                ? 'Ordered handler and continuation behavior require separate effect evidence.'
                : activation
                  ? 'Some direct effect obligations need evidence beyond the closed callback fragment.'
                  : 'The activation callback could not be resolved for direct effect auditing.'),
        },
        'unknown',
        range(
          localCall ??
            scopedStartup ??
            incomplete?.node ??
            driver?.node ??
            continuationObstruction ??
            ordered?.node ??
            activation ??
            call,
        ),
      ),
    )
  }
  return structuralReceipt(call, proof)
}

function moduleInitializationSites(
  program: ts.Program,
  source: ts.SourceFile,
  provenance: NativeProvenance,
): ReadonlyMap<ts.Node, string> {
  const sites = new Map<ts.Node, string>()
  const helpers = new LifecycleCalls(provenance)
  const active = new Set<Callback>()
  const scanned = new Set<Callback>()
  const projectSource = (node: ts.Node | undefined): boolean => {
    const file = node?.getSourceFile()
    return !!file && !file.isDeclarationFile && !program.isSourceFileFromExternalLibrary(file)
  }

  function targetsProject(call: ts.CallExpression | ts.NewExpression): boolean {
    const target = constAliasValue(call.expression, provenance)
    const declaration = target && provenSymbol(target, provenance)?.valueDeclaration
    const signature = provenance.checker.getResolvedSignature(call)?.declaration
    // A declaration-only package or host method remains outside this source audit.
    return (
      (target !== undefined && ts.isClassExpression(target) && projectSource(target)) ||
      projectSource(declaration) ||
      projectSource(signature)
    )
  }

  function calledHelper(call: ts.CallExpression): void {
    const callback = helpers.callback(call.expression)
    if (!callback?.body || !projectSource(callback)) {
      if (targetsProject(call)) sites.set(call, 'an unresolved project helper call')
      return
    }
    // Calling a generator creates an iterator and leaves its body dormant.
    if ('asteriskToken' in callback && callback.asteriskToken) return
    if (active.has(callback)) {
      sites.set(call, 'a recursive project helper call')
      return
    }
    if (scanned.has(callback)) return
    if (active.size >= 12 || scanned.size >= 128) {
      sites.set(call, 'a project helper call beyond the module analysis limit')
      return
    }
    scanned.add(callback)
    active.add(callback)
    for (const parameter of callback.parameters) {
      if (parameter.initializer) immediateNodes(parameter.initializer, visit)
    }
    immediateNodes(callback.body, visit)
    active.delete(callback)
  }

  function visit(node: ts.Node): void {
    const written = writeTarget(node)
    if (written && globalTarget(written, provenance)) sites.set(written, 'globalThis write')
    if (ts.isDecorator(node)) sites.set(node, 'a class decorator application')
    if (ts.isNewExpression(node) && targetsProject(node)) {
      sites.set(node, 'an unresolved project constructor call')
    }
    if (ts.isCallExpression(node)) {
      const ambient = ambientCall(node, 'module-initialization', program, provenance)
      if (ambient) sites.set(node, ambient)
      else calledHelper(node)
    }
  }

  immediateNodes(source, visit)
  return sites
}

/** Audit direct execution callbacks without running the application or generating lifecycle IR. */
export function analyzeEffectsSource(program: ts.Program, source: ts.SourceFile): AnalysisReport {
  if (program.getSourceFile(source.fileName) !== source) {
    return report(
      0,
      [
        sourceIssue(
          {
            code: 'NO_ANALYSIS_SOURCE',
            path: [],
            message: 'The source must belong to the same TypeScript program.',
          },
          'unknown',
          { file: source.fileName },
        ),
      ],
      [],
      0,
      'effects',
    )
  }
  let reports = cache.get(program)
  if (!reports) cache.set(program, (reports = new WeakMap()))
  const cached = reports.get(source)
  if (cached) return cached
  const provenance = new NativeProvenance(program.getTypeChecker())
  const diagnostics: AnalysisDiagnostic[] = []
  const obligations: DirectEffectObligation[] = []
  const structuralWords: StructuralWordReceipt[] = []
  let components = 0
  function visit(node: ts.Node): void {
    if (ts.isCallExpression(node) && isComponentFactory(node.expression, provenance)) {
      components++
      structuralWords.push(inspectComponent(node, program, provenance, diagnostics, obligations))
    }
    if (
      (ts.isIdentifier(node) ||
        ts.isPropertyAccessExpression(node) ||
        ts.isElementAccessExpression(node)) &&
      !(ts.isPropertyAccessExpression(node.parent) && node.parent.name === node) &&
      !trackedFactoryUse(node) &&
      isComponentFactory(node, provenance)
    ) {
      const location = range(node)
      diagnostics.push(
        sourceIssue(
          {
            code: 'EFFECTS_INCOMPLETE',
            path: [],
            message:
              'The component constructor is used as a first-class value outside a tracked immutable alias.',
          },
          'unknown',
          location,
        ),
      )
      obligations.push({
        kind: 'direct-effects',
        phase: 'activation',
        check: 'managed-effects',
        verdict: 'unknown',
        evidence: { kind: 'direct-effect-source' },
        ...location,
      })
    }
    ts.forEachChild(node, visit)
  }
  visit(source)
  const moduleInitialization: ModuleInitializationObligation[] = []
  for (const [node, operation] of moduleInitializationSites(program, source, provenance)) {
    const location = range(node)
    diagnostics.push(
      sourceIssue(
        {
          code: 'EFFECTS_MODULE_INITIALIZATION',
          path: [],
          message:
            'Module initialization contains ' +
            operation +
            '. This effect needs separate ownership evidence outside the audited callbacks.',
        },
        'unknown',
        location,
      ),
    )
    moduleInitialization.push({
      kind: 'module-initialization',
      verdict: 'unknown',
      evidence: { kind: 'module-initialization-effect', operation },
      ...location,
    })
  }
  const result = report(
    components,
    diagnostics,
    [...obligations, ...moduleInitialization],
    1,
    'effects',
    structuralWords,
  )
  reports.set(source, result)
  return result
}
