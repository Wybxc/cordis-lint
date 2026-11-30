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
  finiteCompletion,
  isAsyncFunction,
  preservesPendingReturn,
  simpleCatchBinding,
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
  function inspect(
    input: ts.Expression,
    returned: boolean,
    returnSurvives: boolean,
  ): SourceJoin | undefined {
    const expression = unwrap(input)
    if (ts.isAwaitExpression(expression)) {
      if (!asynchronous) return
      const operand = unwrap(expression.expression)
      const value = read(operand)
      if (typeof value === 'number') return { kind: 'await', formal: value }
      if (
        returned &&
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
            return { kind: 'callback', formal, aliases, reads }
          }
        }
      }
    } else if (returned && returnSurvives) {
      const value = read(expression)
      if (typeof value === 'number') return { kind: asynchronous ? 'adopt' : 'forward', formal: value }
    }
  }

  function scan(block: ts.Block, returnSurvives: boolean, depth = 0): SourceJoin | undefined {
    if (depth > 16) return
    for (const statement of block.statements) {
      if (--fuel < 0) return
      if (ts.isReturnStatement(statement)) {
        return statement.expression && inspect(statement.expression, true, returnSurvives)
      }
      if (ts.isExpressionStatement(statement))
        return inspect(statement.expression, false, returnSurvives)
      if (ts.isTryStatement(statement)) {
        const { tryBlock, catchClause, finallyBlock } = statement
        const inert = (input: ts.Expression) => read(input) === 'literal'
        const preserved = returnSurvives && preservesPendingReturn(finallyBlock, inert)
        const selected =
          catchClause &&
          simpleCatchBinding(catchClause) !== null &&
          finiteCompletion(tryBlock, inert) === 'throw'
            ? catchClause.block
            : tryBlock
        return scan(selected, preserved, depth + 1)
      }
      if (
        !ts.isVariableStatement(statement) ||
        (statement.declarationList.flags & ts.NodeFlags.BlockScoped) !== ts.NodeFlags.Const
      )
        return
      for (const declaration of statement.declarationList.declarations) {
        if (!declaration.initializer) return
        const initializer = unwrap(declaration.initializer)
        if (ts.isAwaitExpression(initializer)) return inspect(initializer, false, returnSurvives)
        const value = read(initializer)
        if (
          value === undefined ||
          !bindLocalValues(values, declaration.name, value, asRecord, provenance)
        )
          return
      }
    }
  }

  return ts.isBlock(body) ? scan(body, true) : inspect(body, true, true)
}
