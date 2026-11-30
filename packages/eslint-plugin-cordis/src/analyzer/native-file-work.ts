import ts from 'typescript'
import { unwrap } from './effects-reachability.js'
import { nativeEsm, valueSymbol } from './lifecycle-value-flow.js'
import type { NativeProvenance } from './native-provenance.js'
import {
  localValueReader,
  bindLocalValues,
  type LocalValue,
  type PlainRecordSyntax,
} from './plain-record.js'
import { finiteCompletion } from './structured-control.js'
import {
  joinsPromise,
  nativePromiseSettlement,
  settlesAfter,
  type NativePromiseOperation,
  type PromiseSettlement,
} from './promise-settlement.js'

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

type CompletionLeaf = 'literal' | PromiseSettlement<ts.CallExpression>
export type FileCompletionValue = LocalValue<CompletionLeaf>

export type JoinsFileWork = (
  call: ts.CallExpression,
  follows: (input: ts.Expression) => boolean,
) => boolean

export type IdentifyNativePromise = (call: ts.CallExpression) => NativePromiseOperation | undefined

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
  origin: ts.CallExpression,
  initial: FileCompletionValue,
  tail: readonly ts.Statement[],
  records: PlainRecordSyntax,
  joinsWork: JoinsFileWork,
  identifyPromise: IdentifyNativePromise,
): LocalCompletion | undefined {
  if (!ts.isIdentifier(declaration.name) || tail.length > 64) return
  const { provenance } = records
  const root = valueSymbol(declaration.name, provenance)
  if (!root || root.valueDeclaration !== declaration) return
  const bindings = new Map([[root, initial]])

  let valueFuel = 2048
  let promiseIntrinsic = false
  const asRecord = (value: FileCompletionValue) =>
    typeof value === 'object' && value.kind === 'record' ? value : undefined
  function operand(value: FileCompletionValue | undefined): CompletionLeaf | undefined {
    if (value === 'literal' || value?.kind === 'promise') return value
  }
  function followsValue(value: FileCompletionValue | undefined): boolean {
    return typeof value === 'object' && value.kind === 'promise' && joinsPromise(value, origin)
  }
  const read = localValueReader<CompletionLeaf>(records, bindings, {
    literal: 'literal',
    asRecord,
    enter: () => --valueFuel >= 0,
    interpret(node, readOperand) {
      if (
        !ts.isCallExpression(node) ||
        ts.isOptionalChain(node) ||
        node.arguments.some(ts.isSpreadElement)
      )
        return
      const operation = identifyPromise(node)
      if (operation) {
        const settled = nativePromiseSettlement(operation, node, (input) => operand(readOperand(input)))
        if (settled) promiseIntrinsic = true
        return settled
      }
      if (joinsWork(node, (input) => followsValue(readOperand(input)))) {
        return settlesAfter(origin, true)
      }
    },
  })
  const follows = (input: ts.Expression) => followsValue(read(input))
  const awaited = (node: ts.Expression) => ts.isAwaitExpression(node) && follows(node.expression)
  const completed = (kind: LocalCompletion['kind'], at: ts.Node): LocalCompletion => ({
    kind,
    at,
    ...(promiseIntrinsic && { promiseIntrinsic: true }),
  })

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
        if (value && follows(value)) return completed('returned', statement)
        if (value && awaited(value)) return completed('awaited', value)
        if (!value || read(value) === 'literal') return completed('discarded', statement)
        if (
          ts.isCallExpression(value) &&
          value.arguments.length === 1 &&
          read(value.arguments[0]) === 'literal' &&
          identifyPromise(value)?.kind === 'resolve'
        ) {
          return { kind: 'discarded', at: statement, promiseIntrinsic: true }
        }
        return
      }
      if (ts.isExpressionStatement(statement)) {
        const value = unwrap(statement.expression)
        if (awaited(value)) return completed('awaited', value)
        const next = statements[index + 1]
        if (
          ts.isVoidExpression(value) &&
          follows(value.expression) &&
          next &&
          ts.isReturnStatement(next) &&
          (!next.expression || read(next.expression) === 'literal')
        ) {
          return completed('discarded', value)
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
        if (awaited(value)) return completed('awaited', value)
        const resolved = read(value)
        if (!resolved || !bindLocalValues(bindings, binding.name, resolved, asRecord, provenance))
          return
      }
    }
    return completed('discarded', statements.at(-1) ?? declaration)
  }
  return scan(tail)
}
