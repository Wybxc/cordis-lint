import ts from 'typescript'
import { literalTruth, unwrap } from './effects-reachability.js'
import type { Callback } from './effects-fragment.js'
import { nativeEsm, staticMember, valueSymbol } from './lifecycle-value-flow.js'
import type { NativeProvenance } from './native-provenance.js'
import { simpleBindings } from './plain-record.js'
import { finiteCompletion } from './structured-control.js'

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

/** An ordinary async helper awaits this exact formal before other body work. */
export function firstAwaitedFormal(
  callback: Callback,
  provenance: NativeProvenance,
): number | undefined {
  if (
    !callback.body ||
    !ts.getModifiers(callback)?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword) ||
    ('asteriskToken' in callback && callback.asteriskToken) ||
    callback.parameters.some(
      ({ name, initializer, dotDotDotToken }) =>
        !ts.isIdentifier(name) || name.text === 'this' || initializer || dotDotDotToken,
    )
  ) {
    return
  }
  let input: ts.Expression | undefined
  if (!ts.isBlock(callback.body)) input = callback.body
  else {
    const first = callback.body.statements[0]
    if (first && (ts.isReturnStatement(first) || ts.isExpressionStatement(first))) {
      input = first.expression
    } else if (
      first &&
      ts.isVariableStatement(first) &&
      (first.declarationList.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const &&
      first.declarationList.declarations.length === 1 &&
      ts.isIdentifier(first.declarationList.declarations[0].name)
    ) {
      input = first.declarationList.declarations[0].initializer
    }
  }
  const awaited = input && unwrap(input)
  if (!awaited || !ts.isAwaitExpression(awaited)) return
  const name = unwrap(awaited.expression)
  if (!ts.isIdentifier(name)) return
  const symbol = valueSymbol(name, provenance)
  const index = callback.parameters.findIndex((item) => item === symbol?.valueDeclaration)
  if (index !== -1) return index
}

export type FileCompletionValue = 'job' | 'literal' | FileCompletionRecord
interface FileCompletionRecord extends ReadonlyMap<string, FileCompletionValue> {}

export type LocalCompletion = {
  readonly kind: 'awaited' | 'returned' | 'discarded'
  readonly at: ts.Node
  readonly promiseIntrinsic?: true
}

/**
 * Follow an initialized promise through straight-line local const aliases and
 * prechecked own records. Unsupported evaluation may transfer or prevent a join.
 */
export function localFileWorkCompletion(
  declaration: ts.VariableDeclaration,
  initial: FileCompletionValue,
  tail: readonly ts.Statement[],
  provenance: NativeProvenance,
  awaitedFormal: (call: ts.CallExpression, positionIsJob: (input: ts.Expression) => boolean) => boolean,
  standardResolve: (call: ts.CallExpression) => boolean,
): LocalCompletion | undefined {
  if (!ts.isIdentifier(declaration.name) || tail.length > 64) return
  const root = valueSymbol(declaration.name, provenance)
  if (!root || root.valueDeclaration !== declaration) return
  const bindings = new Map([[root, initial]])

  const read = (input: ts.Expression, depth = 0): FileCompletionValue | undefined => {
    if (depth > 16) return
    const node = unwrap(input)
    if (literalTruth(node) !== undefined) return 'literal'
    if (ts.isIdentifier(node)) {
      const symbol = valueSymbol(node, provenance)
      return symbol && bindings.get(symbol)
    }
    const access = staticMember(node)
    if (access) {
      const source = read(access.base, depth + 1)
      if (typeof source === 'object') return source.get(access.key)
    }
  }
  const isJob = (input: ts.Expression) => read(input) === 'job'
  const bind = (name: ts.BindingName, value: FileCompletionValue): boolean => {
    if (ts.isIdentifier(name)) {
      const symbol = valueSymbol(name, provenance)
      if (!symbol || bindings.has(symbol)) return false
      bindings.set(symbol, value)
      return true
    }
    if (typeof value !== 'object') return false
    const projections = simpleBindings(name)
    return !!projections?.every(({ key, name }) => {
      const field = value.get(key)
      return field !== undefined && bind(name, field)
    })
  }
  const forwards = (input: ts.Expression): boolean => {
    const call = unwrap(input)
    return (
      ts.isCallExpression(call) &&
      !ts.isOptionalChain(call) &&
      !call.arguments.some(ts.isSpreadElement) &&
      awaitedFormal(call, isJob)
    )
  }
  const awaited = (node: ts.Expression) =>
    ts.isAwaitExpression(node) && (isJob(node.expression) || forwards(node.expression))

  let remaining = 64
  function scan(statements: readonly ts.Statement[]): LocalCompletion | undefined {
    for (const [index, statement] of statements.entries()) {
      if (--remaining < 0) return
      if (
        ts.isTryStatement(statement) &&
        !statement.catchClause &&
        statement.finallyBlock &&
        finiteCompletion(statement.tryBlock, (input) => read(input) === 'literal')
      ) {
        const completion = scan(statement.finallyBlock.statements)
        // Only an actual await inside the finally body establishes a join here.
        // A returned Promise or an open completion still needs external evidence.
        return completion?.kind === 'awaited' ? completion : undefined
      }
      if (ts.isReturnStatement(statement)) {
        const value = statement.expression && unwrap(statement.expression)
        if (value && (isJob(value) || forwards(value))) return { kind: 'returned', at: statement }
        if (value && awaited(value)) return { kind: 'awaited', at: value }
        if (!value || read(value) === 'literal') return { kind: 'discarded', at: statement }
        if (
          ts.isCallExpression(value) &&
          value.arguments.length === 1 &&
          read(value.arguments[0]) === 'literal' &&
          standardResolve(value)
        ) {
          return { kind: 'discarded', at: statement, promiseIntrinsic: true }
        }
        return
      }
      if (ts.isExpressionStatement(statement)) {
        const value = unwrap(statement.expression)
        if (awaited(value)) return { kind: 'awaited', at: value }
        const next = statements[index + 1]
        if (
          ts.isVoidExpression(value) &&
          forwards(value.expression) &&
          next &&
          ts.isReturnStatement(next) &&
          (!next.expression || read(next.expression) === 'literal')
        ) {
          return { kind: 'discarded', at: value }
        }
        return
      }
      if (
        !ts.isVariableStatement(statement) ||
        (statement.declarationList.flags & ts.NodeFlags.BlockScoped) !== ts.NodeFlags.Const
      ) {
        return
      }
      for (const binding of statement.declarationList.declarations) {
        if (!binding.initializer) return
        const value = unwrap(binding.initializer)
        if (awaited(value)) return { kind: 'awaited', at: value }
        const resolved = read(value)
        if (!resolved || !bind(binding.name, resolved)) return
      }
    }
    return { kind: 'discarded', at: statements.at(-1) ?? declaration }
  }
  return scan(tail)
}
