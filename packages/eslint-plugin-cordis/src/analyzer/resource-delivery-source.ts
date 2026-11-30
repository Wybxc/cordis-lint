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
import { checkedCompletionPrefix, isAsyncFunction, type PrefixThrow } from './structured-control.js'

type Immediate = 'literal' | 'resource'
type Pending = {
  readonly kind: 'pending'
  readonly outcome: Immediate | PrefixThrow
  readonly joinsAllocation: boolean
}
type Carrier = Immediate | Pending
type Value = LocalValue<Carrier>
type FindHelper = (call: ts.CallExpression) => Callback | undefined

function isPending(value: Value | undefined): value is Pending {
  return typeof value === 'object' && value.kind === 'pending'
}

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
  const pending: Pending = { kind: 'pending', outcome: 'resource', joinsAllocation: true }
  const completion = inspect(declaration, pending, tail, true, new Set(tail), 0, () => --fuel >= 0)
  if (completion?.path.exit === 'observed') return completion.path.evidence
  if (!completion?.touched) return
  const { path, joined } = completion
  if (path.exit === 'return' && isPending(path.saved) && typeof path.saved.outcome === 'object') {
    // Adoption observes the rejection after the caller's own protected body has exited.
    if (joined || path.saved.joinsAllocation) return { kind: 'lost', at: path.at }
  }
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
    const asRecord = (value: Value) =>
      typeof value === 'object' && value.kind === 'record' ? value : undefined
    let joined = false
    let touched = false
    let raised: PrefixThrow | undefined

    function mentionsCarrier(node: ts.Node, depth = 0): true | undefined {
      if (!tick() || depth > 32 || ts.isTypeNode(node)) return
      if (ts.isIdentifier(node)) {
        const symbol = valueSymbol(node, provenance)
        const value = symbol && values.get(symbol)
        if (value === 'resource' || isPending(value)) return true
      }
      return ts.forEachChild(node, (child) => mentionsCarrier(child, depth + 1))
    }

    const read = localValueReader<Carrier>(records, values, {
      literal: 'literal',
      asRecord,
      enter: tick,
      interpret(node, operand) {
        if (ts.isAwaitExpression(node)) {
          if (!asynchronous) return
          const value = operand(node.expression)
          if (!isPending(value)) return
          touched = true
          joined ||= value.joinsAllocation
          if (typeof value.outcome === 'string') return value.outcome
          raised = value.outcome
          return
        }
        if (!ts.isCallExpression(node) || node.arguments.length !== 1) return
        const [argument] = node.arguments
        // Optional, dynamic and opaque callees can skip or interrupt argument evaluation.
        const canEnter = depth < 8 && !ts.isOptionalChain(node) && !ts.isSpreadElement(argument)
        const helper = canEnter ? findHelper(node) : undefined
        const formal = helper?.parameters[0]
        if (
          !helper?.body ||
          helper.parameters.length !== 1 ||
          !formal ||
          formal.initializer ||
          formal.dotDotDotToken ||
          ('asteriskToken' in helper && helper.asteriskToken)
        ) {
          touched ||= mentionsCarrier(argument) === true
          return
        }
        const value = operand(argument)
        if (!isPending(value) && value !== 'resource') return
        touched = true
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
        if (!nested || nested.path.exit === 'open' || nested.path.exit === 'observed') return
        if (nested.path.exit === 'throw') {
          const rejection: PrefixThrow = { kind: 'throw', origin: nested.path.origin }
          if (async) return { kind: 'pending', outcome: rejection, joinsAllocation: nested.joined }
          joined ||= nested.joined
          raised = rejection
          return
        }
        const result = nested.path.exit === 'return' ? (nested.path.saved ?? 'literal') : 'literal'
        if (!async) {
          joined ||= nested.joined
          return result
        }
        return isPending(result)
          ? { ...result, joinsAllocation: result.joinsAllocation || nested.joined }
          : { kind: 'pending', outcome: result, joinsAllocation: nested.joined }
      },
    })

    // Abrupt evaluation cannot be written into an own field or installed as a binding.
    function evaluateValue(
      input: ts.Expression,
    ): PrefixThrow | { readonly kind: 'value'; readonly value: Value } | undefined {
      raised = undefined
      const value = read(input)
      return raised ?? (value === undefined ? undefined : { kind: 'value', value })
    }

    function bindValue(declaration: ts.VariableDeclaration, input: ts.Expression) {
      const result = evaluateValue(input)
      if (!result) return false
      if (result.kind === 'throw') return result
      const { value } = result
      if (
        ts.isAwaitExpression(input) &&
        value === 'resource' &&
        ts.isIdentifier(declaration.name) &&
        ts.isVariableDeclarationList(declaration.parent) &&
        declaration.parent.declarations.length === 1 &&
        ts.isVariableStatement(declaration.parent.parent) &&
        destinations?.has(declaration.parent.parent)
      ) {
        return {
          kind: 'observed' as const,
          evidence: { kind: 'delivered' as const, binding: declaration },
        }
      }
      return bindLocalValues(values, declaration.name, value, asRecord, provenance)
    }

    const path = checkedCompletionPrefix<Delivered, Carrier>(body, binding, {
      evaluate(input, use) {
        const discard = ts.isVoidExpression(input)
        const result = evaluateValue(discard ? unwrap(input.expression) : input)
        if (result?.kind !== 'value') return result
        const { value } = result
        if (typeof value === 'object' && value.kind === 'record') return
        if (use === 'throw' && !discard && value !== 'literal') return
        if (use === 'return') return { kind: 'normal', saved: discard ? 'literal' : value }
        return { kind: 'normal' }
      },
      bind: bindValue,
      bindAwait: bindValue,
    })
    return { path, joined, touched }
  }
}
