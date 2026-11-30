import ts from 'typescript'
import { unwrap } from './effects-reachability.js'
import { valueSymbol } from './lifecycle-value-flow.js'
import {
  localValueReader,
  bindLocalValues,
  type LocalValue,
  type PlainRecordSyntax,
} from './plain-record.js'
import { checkedCompletionPrefix, type PrefixEvaluation, type PrefixUse } from './structured-control.js'
import {
  joinsPromise,
  nativePromiseSettlement,
  settlesAfter,
  type NativePromiseOperation,
  type PromiseSettlement,
} from './promise-settlement.js'

type CompletionLeaf = 'literal' | PromiseSettlement<ts.CallExpression>
export type LocalPromiseValue = LocalValue<CompletionLeaf>

export type JoinsLocalWork = (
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
export function localPromiseCompletion(
  declaration: ts.VariableDeclaration,
  origin: ts.CallExpression,
  initial: LocalPromiseValue,
  tail: readonly ts.Statement[],
  records: PlainRecordSyntax,
  joinsWork: JoinsLocalWork,
  identifyPromise: IdentifyNativePromise,
): LocalCompletion | undefined {
  if (!ts.isIdentifier(declaration.name) || tail.length > 64) return
  const { provenance } = records
  const root = valueSymbol(declaration.name, provenance)
  if (!root || root.valueDeclaration !== declaration) return
  const bindings = new Map([[root, initial]])

  let valueFuel = 2048
  let promiseIntrinsic = false
  const asRecord = (value: LocalPromiseValue) =>
    typeof value === 'object' && value.kind === 'record' ? value : undefined
  function operand(value: LocalPromiseValue | undefined): CompletionLeaf | undefined {
    if (value === 'literal' || value?.kind === 'promise') return value
  }
  function followsValue(value: LocalPromiseValue | undefined): boolean {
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
  const completed = (kind: LocalCompletion['kind'], at: ts.Node): LocalCompletion => ({
    kind,
    at,
    ...(promiseIntrinsic && { promiseIntrinsic: true }),
  })
  let discardedAt: ts.Expression | undefined
  const completion = checkedCompletionPrefix<LocalCompletion, true>(tail, declaration, {
    evaluate: inspect,
    bind(binding, input) {
      const value = read(input)
      return !!value && bindLocalValues(bindings, binding.name, value, asRecord, provenance)
    },
  })

  if (completion.exit === 'observed') return completion.evidence
  if (completion.exit === 'return' && completion.saved) return completed('returned', completion.at)
  if (completion.exit === 'return' || completion.exit === 'continue')
    return completed('discarded', discardedAt ?? completion.at)

  function inspect(
    input: ts.Expression,
    use: PrefixUse,
  ): PrefixEvaluation<LocalCompletion, true> | undefined {
    if (ts.isAwaitExpression(input)) {
      if (followsValue(read(input.expression)))
        return { kind: 'observed', evidence: completed('awaited', input) }
      return
    }
    if (ts.isVoidExpression(input)) {
      const value = read(input.expression)
      if (followsValue(value)) {
        discardedAt = input
        return { kind: 'normal' }
      }
      if (value === 'literal') return { kind: 'normal' }
      return
    }
    const value = read(input)
    if (value === 'literal') return { kind: 'normal' }
    if (use !== 'return') return
    if (followsValue(value)) return { kind: 'normal', saved: true }
    if (
      ts.isCallExpression(input) &&
      !ts.isOptionalChain(input) &&
      input.arguments.length === 1 &&
      read(input.arguments[0]) === 'literal' &&
      identifyPromise(input)?.kind === 'resolve'
    ) {
      promiseIntrinsic = true
      return { kind: 'normal' }
    }
  }
}
