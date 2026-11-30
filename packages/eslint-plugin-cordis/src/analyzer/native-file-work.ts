import ts from 'typescript'
import { nativeEsm } from './lifecycle-value-flow.js'
import type { NativeProvenance } from './native-provenance.js'

/** Authenticate the value import. Its behavior assumes the standard Node builtin. */
export function nativeFileOpen(reference: ts.Identifier, provenance: NativeProvenance): boolean {
  if (!nativeEsm(reference)) return false
  const binding = provenance.checker.getSymbolAtLocation(reference)
  const declaration = binding?.declarations?.[0]
  if (binding?.declarations?.length !== 1 || !declaration || !ts.isImportSpecifier(declaration)) {
    return false
  }
  const clause = declaration.parent.parent
  const specifier = clause.parent.moduleSpecifier
  if (
    declaration.isTypeOnly ||
    clause.isTypeOnly ||
    (declaration.propertyName ?? declaration.name).text !== 'open' ||
    !ts.isStringLiteral(specifier) ||
    specifier.text !== 'node:fs/promises'
  ) {
    return false
  }
  return provenance.fromPackage(provenance.symbol(reference)?.declarations?.[0], '@types/node')
}
