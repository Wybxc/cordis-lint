import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { unwrap } from './effects-reachability.js'
import { valueSymbol } from './lifecycle-value-flow.js'
import {
  bindLocalValues,
  localValueReader,
  type LocalValue,
  type PlainRecordSyntax,
} from './plain-record.js'
import { checkedCompletionPrefix, isAsyncFunction } from './structured-control.js'

type Carrier = 'literal' | 'pending' | 'resource' | 'pending-without-resource'
type Value = LocalValue<Carrier>
type FindHelper = (call: ts.CallExpression) => Callback | undefined

type Delivered = { readonly kind: 'delivered'; readonly binding: ts.VariableDeclaration }
type Delivery = Delivered | { readonly kind: 'lost' | 'unresolved'; readonly at: ts.Node }
type CarrierCompletion = {
  readonly path: ReturnType<typeof checkedCompletionPrefix<Delivered, Carrier>>
  readonly joined: boolean
  readonly touched: boolean
}

/** Follow the result of one authenticated allocation, conditional on fulfillment.
 * The host contract supplies a native promise and a non-thenable resource. */
export function localResourceDelivery(
  declaration: ts.VariableDeclaration,
  tail: readonly ts.Statement[],
  records: PlainRecordSyntax,
  findHelper: FindHelper,
): Delivery | undefined {
  if (tail.length > 64) return
  let fuel = 2048
  const completion = inspect(declaration, 'pending', tail, true, new Set(tail), 0, () => --fuel >= 0)
  if (completion?.path.exit === 'observed') return completion.path.evidence
  if (!completion?.touched) return
  const { path, joined } = completion
  if (
    joined &&
    (path.exit === 'continue' ||
      path.exit === 'throw' ||
      (path.exit === 'return' && (path.saved === undefined || path.saved === 'literal')))
  ) {
    return { kind: 'lost', at: path.at }
  }
  return { kind: 'unresolved', at: path.at }

  function inspect(
    binding: ts.ParameterDeclaration | ts.VariableDeclaration,
    seed: Carrier,
    body: ts.Expression | readonly ts.Statement[],
    asynchronous: boolean,
    destinations: ReadonlySet<ts.Statement> | undefined,
    depth: number,
    tick: () => boolean,
  ): CarrierCompletion | undefined {
    if (!ts.isIdentifier(binding.name) || !tick()) return
    const { provenance } = records
    const root = valueSymbol(binding.name, provenance)
    if (!root || root.valueDeclaration !== binding) return

    const values = new Map<ts.Symbol, Value>([[root, seed]])
    const asRecord = (value: Value) => (typeof value === 'object' ? value : undefined)
    let joined = false
    let touched = false
    const read = localValueReader<Carrier>(records, values, {
      literal: 'literal',
      asRecord,
      enter: tick,
      interpret(node, operand) {
        if (ts.isAwaitExpression(node)) {
          if (!asynchronous) return
          const value = operand(node.expression)
          if (value === 'pending') {
            joined = touched = true
            return 'resource'
          }
          if (value === 'pending-without-resource') {
            joined = touched = true
            return 'literal'
          }
          return
        }
        if (!ts.isCallExpression(node) || node.arguments.length !== 1) return
        const value = operand(node.arguments[0])
        if (value !== 'pending' && value !== 'resource') return
        touched = true
        if (depth >= 8 || ts.isOptionalChain(node) || ts.isSpreadElement(node.arguments[0])) return
        const helper = findHelper(node)
        const formal = helper?.parameters[0]
        if (
          !helper?.body ||
          helper.parameters.length !== 1 ||
          !formal ||
          formal.initializer ||
          formal.dotDotDotToken ||
          ('asteriskToken' in helper && helper.asteriskToken)
        )
          return
        const async = isAsyncFunction(helper)
        const nested = inspect(
          formal,
          value,
          ts.isBlock(helper.body) ? helper.body.statements : helper.body,
          async,
          undefined,
          depth + 1,
          tick,
        )
        if (nested?.path.exit !== 'return' && nested?.path.exit !== 'continue') return
        const result = nested.path.exit === 'return' ? (nested.path.saved ?? 'literal') : 'literal'
        if (!async) {
          joined ||= nested.joined
          return result
        }
        if (result === 'resource' || result === 'pending') return 'pending'
        if (result === 'pending-without-resource' || nested.joined) return 'pending-without-resource'
      },
    })
    const path = checkedCompletionPrefix<Delivered, Carrier>(body, binding, {
      evaluate(input, use) {
        const discard = ts.isVoidExpression(input)
        const value = read(discard ? unwrap(input.expression) : input)
        if (value === undefined || typeof value === 'object') return
        if (use === 'throw' && !discard && value !== 'literal') return
        if (use === 'return') return { kind: 'normal', saved: discard ? 'literal' : value }
        return { kind: 'normal' }
      },
      bind(declaration, input) {
        const value = read(input)
        return (
          value !== undefined && bindLocalValues(values, declaration.name, value, asRecord, provenance)
        )
      },
      bindAwait(declaration, input) {
        const value = read(input)
        if (
          value === 'resource' &&
          ts.isIdentifier(declaration.name) &&
          ts.isVariableDeclarationList(declaration.parent) &&
          declaration.parent.declarations.length === 1 &&
          ts.isVariableStatement(declaration.parent.parent) &&
          destinations?.has(declaration.parent.parent)
        ) {
          return { evidence: { kind: 'delivered', binding: declaration } }
        }
        return (
          value !== undefined && bindLocalValues(values, declaration.name, value, asRecord, provenance)
        )
      },
    })
    return { path, joined, touched }
  }
}
