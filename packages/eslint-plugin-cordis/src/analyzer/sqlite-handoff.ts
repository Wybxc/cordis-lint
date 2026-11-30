import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { unwrap } from './effects-reachability.js'
import type { NativeProvenance } from './native-provenance.js'
import { inspectRecordResourceHandoff, type NativeResourceContract } from './resource-handoff-source.js'

function sqliteDeclaration(declaration: ts.Node | undefined, provenance: NativeProvenance): boolean {
  const owner = declaration?.parent
  const module = owner?.parent.parent
  return (
    !!owner &&
    ts.isClassDeclaration(owner) &&
    owner.name?.text === 'DatabaseSync' &&
    !!module &&
    ts.isModuleDeclaration(module) &&
    ts.isStringLiteral(module.name) &&
    module.name.text === 'node:sqlite' &&
    provenance.fromPackage(declaration, '@types/node')
  )
}

function sqliteContract(provenance: NativeProvenance): NativeResourceContract<ts.NewExpression> {
  return {
    inverse: 'synchronous',
    allocate(input) {
      if (!ts.isNewExpression(input) || input.arguments?.some(ts.isSpreadElement)) return
      const name = unwrap(input.expression)
      const local = ts.isIdentifier(name) && provenance.checker.getSymbolAtLocation(name)
      const specifier = local && local.declarations?.[0]
      if (!specifier || !ts.isImportSpecifier(specifier) || specifier.isTypeOnly) return
      const imported = specifier.parent.parent
      const module = imported.parent.moduleSpecifier
      if (
        !imported.isTypeOnly &&
        ts.isStringLiteral(module) &&
        module.text === 'node:sqlite' &&
        sqliteDeclaration(provenance.checker.getResolvedSignature(input)?.declaration, provenance)
      )
        return input
    },
    isClose(call) {
      return sqliteDeclaration(provenance.checker.getResolvedSignature(call)?.declaration, provenance)
    },
    isBorrow(call, member) {
      return (
        member === 'exec' &&
        sqliteDeclaration(provenance.checker.getResolvedSignature(call)?.declaration, provenance)
      )
    },
  }
}

export function sqliteStartupHandoff(
  call: ts.CallExpression,
  activation: Callback,
  startup: Callback,
  provenance: NativeProvenance,
) {
  return inspectRecordResourceHandoff(call, activation, startup, sqliteContract(provenance), provenance)
}
