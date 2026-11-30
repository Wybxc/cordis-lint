import ts from 'typescript'
import { unwrap } from './effects-reachability.js'

type Facts<Origin> = ReadonlySet<Origin>
type Outcome<Origin> = Facts<Origin> | undefined

/** Facts hold for each specified outcome. An absent outcome is impossible in this model. */
export interface PromiseSettlement<Origin> {
  readonly kind: 'promise'
  readonly native: boolean
  readonly fulfilled: Outcome<Origin>
  readonly rejected: Outcome<Origin>
}

export function settlesAfter<Origin>(origin: Origin, native: boolean): PromiseSettlement<Origin> {
  const facts = new Set([origin])
  return { kind: 'promise', native, fulfilled: facts, rejected: facts }
}

export function joinsPromise<Origin>(promise: PromiseSettlement<Origin>, origin: Origin): boolean {
  return (
    (promise.fulfilled !== undefined || promise.rejected !== undefined) &&
    (promise.fulfilled?.has(origin) ?? true) &&
    (promise.rejected?.has(origin) ?? true)
  )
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
