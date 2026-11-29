import ts from 'typescript'
import { bindingsAreStable, unwrap } from './effects-reachability.js'
import { immutableDeclaration, runtimeClassBase } from './lifecycle-value-flow.js'
import { precedingConst, type NativeProvenance } from './native-provenance.js'

function esm(node: ts.Node): boolean {
  const source = node.getSourceFile()
  return ts.isExternalModule(source) && source.impliedNodeFormat === ts.ModuleKind.ESNext
}

function sourceFunction(
  input: ts.Expression,
  program: ts.Program,
  provenance: NativeProvenance,
): ts.FunctionDeclaration | undefined {
  let reference = unwrap(input)
  const seen = new Set<ts.Symbol>()
  const checker = provenance.checker
  while (ts.isIdentifier(reference) && seen.size < 32) {
    let symbol = checker.getSymbolAtLocation(reference)
    while (symbol && (symbol.flags & ts.SymbolFlags.Alias) !== 0) {
      if (seen.has(symbol) || seen.size >= 32 || symbol.declarations?.length !== 1) return
      const [site] = symbol.declarations
      if (
        !esm(site) ||
        (ts.isImportSpecifier(site)
          ? site.isTypeOnly || site.parent.parent.isTypeOnly
          : !ts.isExportSpecifier(site) || site.isTypeOnly || site.parent.parent.isTypeOnly)
      )
        return
      seen.add(symbol)
      symbol = checker.getImmediateAliasedSymbol(symbol)
    }
    if (!symbol || seen.has(symbol) || symbol.declarations?.length !== 1) return
    seen.add(symbol)
    const declaration = symbol.valueDeclaration
    if (!declaration) return
    const source = declaration.getSourceFile()
    if (
      source.isDeclarationFile ||
      program.isSourceFileFromExternalLibrary(source) ||
      !esm(reference) ||
      !esm(declaration)
    )
      return
    if (ts.isFunctionDeclaration(declaration)) {
      if (bindingsAreStable(source, new Set([symbol]), provenance)) return declaration
      return
    }
    if (!immutableDeclaration(declaration)) return
    const origin = precedingConst(declaration, reference)
    if (!origin) return
    reference = unwrap(origin.initializer)
  }
}

/**
 * An inspectable wrapper calls its sole argument and awaits that result before
 * leaving it. A catch or finally may change the wrapper's result, but cannot
 * reach or retain the callback through its defining parameter.
 */
export function joinsCallback(
  input: ts.Expression,
  program: ts.Program,
  provenance: NativeProvenance,
): boolean {
  const wrapper = sourceFunction(input, program, provenance)
  if (
    !wrapper?.body ||
    wrapper.asteriskToken ||
    wrapper.parameters.length !== 1 ||
    !ts.getModifiers(wrapper)?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword)
  )
    return false
  const [parameter] = wrapper.parameters
  if (!ts.isIdentifier(parameter.name) || parameter.initializer || parameter.dotDotDotToken)
    return false
  const binding = provenance.symbol(parameter.name)
  if (
    !binding ||
    binding.declarations?.length !== 1 ||
    !bindingsAreStable(wrapper, new Set([binding]), provenance)
  )
    return false
  if (wrapper.body.statements.length !== 1) return false
  const [first] = wrapper.body.statements
  const result = ts.isTryStatement(first)
    ? first.tryBlock.statements.length === 1 && first.tryBlock.statements[0]
    : first
  if (!result || !ts.isReturnStatement(result) || !result.expression) return false
  const awaited = unwrap(result.expression)
  if (!ts.isAwaitExpression(awaited)) return false
  const call = unwrap(awaited.expression)
  if (!ts.isCallExpression(call) || ts.isOptionalChain(call) || call.arguments.length !== 0)
    return false
  const callee = unwrap(call.expression)
  if (!ts.isIdentifier(callee) || provenance.symbol(callee) !== binding) return false
  const pending: ts.Node[] = [wrapper.body]
  while (pending.length) {
    const node = pending.pop()!
    const base = runtimeClassBase(node)
    if (base) {
      pending.push(base)
      continue
    }
    if (ts.isTypeNode(node)) continue
    if (
      node !== callee &&
      (ts.isIdentifier(node)
        ? provenance.symbol(node) === binding
        : ts.isShorthandPropertyAssignment(node) &&
          provenance.checker.getShorthandAssignmentValueSymbol(node) === binding)
    )
      return false
    ts.forEachChild(node, (child) => {
      pending.push(child)
    })
  }
  return true
}
