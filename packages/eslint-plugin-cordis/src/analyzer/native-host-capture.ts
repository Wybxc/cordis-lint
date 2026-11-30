import ts from 'typescript'
import { effectDeclarations } from './effects-source.js'
import { bindingsAreStable, unwrap } from './effects-reachability.js'
import {
  immutableDeclaration,
  namedValueBinding,
  nativeEsm,
  staticMember,
  valueSymbol,
} from './lifecycle-value-flow.js'
import { inspectNativeHostForwarding } from './native-host-forwarding.js'
import { nativeRange, NativeProvenance, precedingConst } from './native-provenance.js'

type SourceFunction = ts.FunctionDeclaration & { readonly body: ts.Block }

function hasBody(node: ts.FunctionDeclaration): node is SourceFunction {
  return node.body !== undefined
}

function namedHelper(
  program: ts.Program,
  input: ts.Expression,
  provenance: NativeProvenance,
  stability: Map<ts.Symbol, boolean>,
): SourceFunction | undefined {
  const reference = unwrap(input)
  if (!ts.isIdentifier(reference) || !nativeEsm(reference)) return
  const symbol = namedValueBinding(reference, provenance.checker, new Set(), 32)
  const declaration = symbol?.valueDeclaration
  if (
    !symbol ||
    symbol.declarations?.length !== 1 ||
    !declaration ||
    !ts.isFunctionDeclaration(declaration) ||
    !hasBody(declaration) ||
    declaration.asteriskToken ||
    ts.getModifiers(declaration)?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword) ||
    declaration.parameters.length !== 1 ||
    !nativeEsm(declaration) ||
    declaration.getSourceFile().isDeclarationFile ||
    program.isSourceFileFromExternalLibrary(declaration.getSourceFile())
  )
    return
  const [parameter] = declaration.parameters
  if (!ts.isIdentifier(parameter.name) || parameter.dotDotDotToken || parameter.initializer) return
  let stable = stability.get(symbol)
  if (stable === undefined) {
    stable = bindingsAreStable(declaration.getSourceFile(), new Set([symbol]), provenance)
    stability.set(symbol, stable)
  }
  if (stable) return declaration
}

function precedingValue(input: ts.Expression, provenance: NativeProvenance) {
  let expression = unwrap(input)
  const seen = new Set<ts.Symbol>()
  while (ts.isIdentifier(expression)) {
    const symbol = valueSymbol(expression, provenance)
    if (
      !symbol ||
      seen.has(symbol) ||
      seen.size >= 32 ||
      !immutableDeclaration(symbol.valueDeclaration)
    )
      return
    const declaration = precedingConst(symbol.valueDeclaration, expression)
    if (!declaration) return
    seen.add(symbol)
    expression = unwrap(declaration.initializer)
  }
  return expression
}

function singleCall(input: ts.Expression | undefined): ts.CallExpression | undefined {
  return input &&
    ts.isCallExpression(input) &&
    !ts.isOptionalChain(input) &&
    input.arguments.length === 1 &&
    !ts.isSpreadElement(input.arguments[0])
    ? input
    : undefined
}

function originOf(
  factory: SourceFunction,
  provenance: NativeProvenance,
  actual: ts.Expression,
  runtimeMethod: ReturnType<typeof effectDeclarations>['runtimeMethodOnArgument'],
) {
  const { statements } = factory.body
  const [selection, guard, result] = statements
  if (
    statements.length !== 3 ||
    !ts.isVariableStatement(selection) ||
    selection.declarationList.declarations.length !== 1 ||
    !ts.isIfStatement(guard) ||
    guard.elseStatement ||
    !ts.isReturnStatement(result) ||
    !result.expression
  )
    return
  const [declaration] = selection.declarationList.declarations
  if (
    !immutableDeclaration(declaration) ||
    !ts.isIdentifier(declaration.name) ||
    !declaration.initializer
  )
    return
  const capture = unwrap(declaration.initializer)
  if (!ts.isCallExpression(capture) || capture.arguments.some(ts.isSpreadElement)) return
  const runtime = runtimeMethod(capture, 'captureCallback', factory.parameters[0], actual)
  if (!runtime) return
  const selected = provenance.symbol(declaration.name)
  if (!selected) return
  const field = (input: ts.Expression, key: string) => {
    const member = staticMember(unwrap(input))
    const base = member && unwrap(member.base)
    return (
      member?.key === key && base && ts.isIdentifier(base) && valueSymbol(base, provenance) === selected
    )
  }
  const early =
    ts.isBlock(guard.thenStatement) && guard.thenStatement.statements.length === 1
      ? guard.thenStatement.statements[0]
      : guard.thenStatement
  const test = unwrap(guard.expression)
  if (
    !ts.isThrowStatement(early) ||
    !ts.isBinaryExpression(test) ||
    test.operatorToken.kind !== ts.SyntaxKind.ExclamationEqualsEqualsToken ||
    !ts.isStringLiteralLike(test.right) ||
    test.right.text !== 'value' ||
    !field(test.left, 'kind') ||
    !field(result.expression, 'value') ||
    !bindingsAreStable(factory.body, new Set([selected]), provenance)
  )
    return
  return { capture, runtime, guard, value: result.expression }
}

/** Bind an authored adapter instance to a successful installed callback capture. */
export function inspectCapturedHostForwardings(program: ts.Program, source: ts.SourceFile) {
  const provenance = new NativeProvenance(program.getTypeChecker())
  const declarations = effectDeclarations(program)
  const stability = new Map<ts.Symbol, boolean>()
  const at = (node: ts.Node) => nativeRange(node.getSourceFile(), node)

  function inspect(adapterCall: ts.CallExpression) {
    const instance = singleCall(adapterCall)
    const captureCall = instance && singleCall(precedingValue(instance.arguments[0], provenance))
    const runtimeValue = captureCall && precedingValue(captureCall.arguments[0], provenance)
    if (!captureCall || !runtimeValue || !ts.isCallExpression(runtimeValue)) return
    const captureFactory = namedHelper(program, captureCall.expression, provenance, stability)
    if (!captureFactory) return
    const origin = originOf(
      captureFactory,
      provenance,
      runtimeValue,
      declarations.runtimeMethodOnArgument,
    )
    if (!origin) return
    const adapter = namedHelper(program, adapterCall.expression, provenance, stability)
    if (!adapter || adapter.body.statements.length !== 1) return
    const [result] = adapter.body.statements
    if (!ts.isReturnStatement(result) || !result.expression) return
    const handler = unwrap(result.expression)
    const [binding] = adapter.parameters
    if (
      !ts.isIdentifier(binding.name) ||
      (!ts.isArrowFunction(handler) && !ts.isFunctionExpression(handler))
    )
      return
    return {
      source: {
        runtime: at(origin.runtime),
        captureCall: at(captureCall),
        captureFactory: at(captureFactory),
        capture: at(origin.capture),
        successGuard: at(origin.guard),
        selectedValue: at(origin.value),
        adapterCall: at(adapterCall),
        adapter: at(adapter),
      },
      forwarding: inspectNativeHostForwarding(program, handler, binding.name),
      captureOperation: origin.capture,
      captureCall,
      captureFactory,
      adapterCall,
      adapter,
    }
  }

  const results: NonNullable<ReturnType<typeof inspect>>[] = []
  if (
    program.getSourceFile(source.fileName) !== source ||
    source.isDeclarationFile ||
    !nativeEsm(source)
  )
    return results
  function visit(node: ts.Node): void {
    if (ts.isCallExpression(node)) {
      const found = inspect(node)
      if (found) results.push(found)
    }
    ts.forEachChild(node, visit)
  }
  visit(source)
  return results
}
