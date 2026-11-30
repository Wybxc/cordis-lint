import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { bindingsAreStable, unwrap } from './effects-reachability.js'
import { valueSymbol } from './lifecycle-value-flow.js'
import {
  bindLocalValues,
  localValueReader,
  type LocalValue,
  type PlainRecordSyntax,
} from './plain-record.js'
import {
  checkedCompletionPrefix,
  isAsyncFunction,
  type PrefixEvaluation,
  type PrefixUse,
} from './structured-control.js'

type EntryLeaf = number | 'literal'
type EntryValue = LocalValue<EntryLeaf>

type SourceJoin =
  | { readonly kind: 'await' | 'adopt' | 'forward'; readonly formal: number }
  | {
      readonly kind: 'callback'
      readonly formal: number
      readonly reads: ReadonlySet<ts.Identifier>
      readonly aliases: ReadonlySet<ts.Symbol>
    }

/** A checked call waits for, adopts, or returns the exact input. */
export function summarizeSourceJoin(
  callback: Callback,
  records: PlainRecordSyntax,
): SourceJoin | undefined {
  const body = callback.body
  if (!body || ('asteriskToken' in callback && callback.asteriskToken)) return
  const asynchronous = isAsyncFunction(callback)

  const { provenance } = records
  const values = new Map<ts.Symbol, EntryValue>()
  for (const [position, parameter] of callback.parameters.entries()) {
    const { name, initializer, dotDotDotToken } = parameter
    if (!ts.isIdentifier(name) || name.text === 'this' || initializer || dotDotDotToken) return
    const symbol = valueSymbol(name, provenance)
    if (!symbol || symbol.valueDeclaration !== parameter || values.has(symbol)) return
    values.set(symbol, position)
  }
  if (values.size === 0) return

  const asRecord = (value: EntryValue) => (typeof value === 'object' ? value : undefined)
  const reads = new Set<ts.Identifier>()
  let fuel = 512
  const read = localValueReader<EntryLeaf>(records, values, {
    literal: 'literal',
    asRecord,
    enter: () => --fuel >= 0,
    onRead: (node) => reads.add(node),
  })
  const completion = checkedCompletionPrefix<SourceJoin, SourceJoin>(
    ts.isBlock(body) ? body.statements : body,
    body,
    { evaluate: inspect, bind },
  )
  if (completion.exit === 'observed') return completion.evidence
  if (completion.exit === 'return') return completion.saved

  function bind(declaration: ts.VariableDeclaration, initializer: ts.Expression): boolean {
    const value = read(initializer)
    return value !== undefined && bindLocalValues(values, declaration.name, value, asRecord, provenance)
  }

  function inspect(
    expression: ts.Expression,
    use: PrefixUse,
  ): PrefixEvaluation<SourceJoin, SourceJoin> | undefined {
    if (ts.isAwaitExpression(expression)) {
      if (!asynchronous) return
      const operand = unwrap(expression.expression)
      const value = read(operand)
      if (typeof value === 'number')
        return { kind: 'observed', evidence: { kind: 'await', formal: value } }
      if (
        use === 'return' &&
        ts.isCallExpression(operand) &&
        !ts.isOptionalChain(operand) &&
        operand.arguments.length === 0 &&
        ts.isIdentifier(unwrap(operand.expression))
      ) {
        const formal = read(operand.expression)
        if (typeof formal === 'number') {
          const includes = (value: EntryValue): boolean =>
            value === formal || (typeof value === 'object' && [...value.fields.values()].some(includes))
          const aliases = new Set(
            [...values].filter(([, value]) => includes(value)).map(([name]) => name),
          )
          if (bindingsAreStable(body!, aliases, provenance)) {
            return { kind: 'observed', evidence: { kind: 'callback', formal, aliases, reads } }
          }
        }
      }
      return
    }
    const value = read(ts.isVoidExpression(expression) ? expression.expression : expression)
    if (value === 'literal') return { kind: 'normal' }
    if (use === 'return' && !ts.isVoidExpression(expression) && typeof value === 'number') {
      return {
        kind: 'normal',
        saved: { kind: asynchronous ? 'adopt' : 'forward', formal: value },
      }
    }
  }
}
