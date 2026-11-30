import ts from 'typescript'
import { bindingsAreStable, unwrap } from './effects-reachability.js'
import {
  immutableDeclaration,
  namedValueBinding,
  nativeEsm,
  runtimeClassBase,
  valueSymbol,
} from './lifecycle-value-flow.js'
import { precedingConst, type NativeProvenance } from './native-provenance.js'
import { PlainRecordSyntax } from './plain-record.js'
import { summarizeSourceJoin } from './source-join.js'

function esm(node: ts.Node): boolean {
  const source = node.getSourceFile()
  return ts.isExternalModule(source) && nativeEsm(node)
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
    const symbol = namedValueBinding(reference, checker, seen, 32)
    if (!symbol || symbol.declarations?.length !== 1) return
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
  if (!wrapper?.body || wrapper.parameters.length !== 1) return false
  const summary = summarizeSourceJoin(wrapper, new PlainRecordSyntax(provenance))
  if (summary?.kind !== 'callback') return false
  const pending: ts.Node[] = [wrapper.body]
  while (pending.length) {
    const node = pending.pop()!
    const base = runtimeClassBase(node)
    if (base) {
      pending.push(base)
      continue
    }
    if (ts.isTypeNode(node)) continue
    if (ts.isIdentifier(node)) {
      const symbol = valueSymbol(node, provenance)
      const declaresAlias =
        symbol?.valueDeclaration === node.parent && 'name' in node.parent && node.parent.name === node
      if (symbol && summary.aliases.has(symbol) && !declaresAlias && !summary.reads.has(node))
        return false
    }
    ts.forEachChild(node, (child) => {
      pending.push(child)
    })
  }
  return true
}
