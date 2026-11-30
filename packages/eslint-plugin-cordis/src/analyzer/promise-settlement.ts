import ts from 'typescript'
import { unwrap } from './effects-reachability.js'

type Facts<Origin> = ReadonlySet<Origin>
type Outcome<Origin> = Facts<Origin> | undefined

/** Possible outcomes at settlement. The promise may still be pending. */
export interface Settlement<Payload> {
  readonly fulfilled: Payload | undefined
  readonly rejected: Payload | undefined
}

export type SettlementCase<Payload> = {
  readonly kind: 'fulfilled' | 'rejected'
  readonly value: Payload
}

export function settlementCases<Payload>({
  fulfilled,
  rejected,
}: Settlement<Payload>): SettlementCase<Payload>[] {
  const cases: SettlementCase<Payload>[] = []
  if (fulfilled !== undefined) cases.push({ kind: 'fulfilled', value: fulfilled })
  if (rejected !== undefined) cases.push({ kind: 'rejected', value: rejected })
  return cases
}

/** Facts hold for each specified outcome. An absent outcome is impossible in this model. */
export interface PromiseSettlement<Origin> extends Settlement<Facts<Origin>> {
  readonly kind: 'promise'
  readonly native: boolean
}

export function settlesAfter<Origin>(origin: Origin, native: boolean): PromiseSettlement<Origin> {
  const facts = new Set([origin])
  return { kind: 'promise', native, fulfilled: facts, rejected: facts }
}

export function joinsPromise<Origin>(promise: PromiseSettlement<Origin>, origin: Origin): boolean {
  const cases = settlementCases(promise)
  return cases.length > 0 && cases.every(({ value }) => value.has(origin))
}

export type NativePromiseOperation =
  | { readonly kind: 'then'; readonly receiver: ts.Expression }
  | { readonly kind: 'resolve' | 'reject' | 'all' | 'allSettled' }

function intersect<Origin>(outcomes: readonly Outcome<Origin>[]): Outcome<Origin> {
  let common: Set<Origin> | undefined
  for (const outcome of outcomes) {
    if (!outcome) continue
    if (!common) common = new Set(outcome)
    else for (const origin of common) if (!outcome.has(origin)) common.delete(origin)
  }
  return common
}

function fulfilledTogether<Origin>(outcomes: readonly Outcome<Origin>[]): Outcome<Origin> {
  const combined = new Set<Origin>()
  for (const outcome of outcomes) {
    if (!outcome) return
    for (const origin of outcome) combined.add(origin)
  }
  return combined
}

/** Evaluate authenticated Promise methods on inert, exact operands under the standard intrinsics. */
export function nativePromiseSettlement<Origin>(
  operation: NativePromiseOperation,
  call: ts.CallExpression,
  read: (input: ts.Expression) => PromiseSettlement<Origin> | 'literal' | undefined,
): PromiseSettlement<Origin> | undefined {
  const result = (
    fulfilled: Outcome<Origin>,
    rejected: Outcome<Origin>,
  ): PromiseSettlement<Origin> => ({ kind: 'promise', native: true, fulfilled, rejected })

  if (operation.kind === 'then') {
    const receiver = read(operation.receiver)
    if (!receiver || receiver === 'literal' || !receiver.native || call.arguments.length > 2) return
    for (const input of call.arguments) {
      const handler = unwrap(input)
      if (!ts.isArrowFunction(handler) && !ts.isFunctionExpression(handler)) return
    }
    return result(
      intersect([receiver.fulfilled, call.arguments[1] ? receiver.rejected : undefined]),
      intersect([receiver.rejected, call.arguments[0] ? receiver.fulfilled : undefined]),
    )
  }

  if (operation.kind === 'resolve' || operation.kind === 'reject') {
    if (call.arguments.length > 1 || (call.arguments[0] && read(call.arguments[0]) !== 'literal'))
      return
    return operation.kind === 'resolve' ? result(new Set(), undefined) : result(undefined, new Set())
  }

  if (call.arguments.length !== 1) return
  const array = unwrap(call.arguments[0])
  if (!ts.isArrayLiteralExpression(array)) return
  const inputs: PromiseSettlement<Origin>[] = []
  for (const element of array.elements) {
    if (ts.isOmittedExpression(element) || ts.isSpreadElement(element)) return
    const input = read(element)
    if (input === 'literal') inputs.push(result(new Set(), undefined))
    else if (input?.native) inputs.push(input)
    else return
  }
  if (operation.kind === 'allSettled') {
    return result(
      fulfilledTogether(inputs.map(({ fulfilled, rejected }) => intersect([fulfilled, rejected]))),
      undefined,
    )
  }
  return result(
    fulfilledTogether(inputs.map(({ fulfilled }) => fulfilled)),
    intersect(inputs.map(({ rejected }) => rejected)),
  )
}
