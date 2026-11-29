import type { ServiceAccess } from './projection.js'
import { types } from 'node:util'
import type { CallScope, EffectService } from './definitions.js'
import type { InvocationScope } from './invocation.js'
import type { RegistryEntry, Selection } from './registry.js'

declare const orderedAuthority: unique symbol
export interface OrderedContinuations {
  readonly [orderedAuthority]: true
}

const ordered = Object.freeze(Object.create(null)) as OrderedContinuations

export function orderedContinuations(): OrderedContinuations {
  return ordered
}

export function isOrderedContinuations(value: unknown): boolean {
  return value === ordered
}

export interface ExecutableOrder {
  readonly key: string
  readonly priority?: number
}

export type Continuation<Input, Output> = (...args: [] | [Input]) => Promise<Selection<Output>>

export type ExecutableHandler<
  Input,
  Output,
  Available extends ServiceAccess = EffectService,
  Resources extends EffectService = EffectService,
> = (
  input: Input,
  next: Continuation<Input, Output>,
  scope: CallScope<Available, Resources>,
) => Selection<Output> | PromiseLike<Selection<Output>>

export function executableOrder(input: unknown): { key: string; priority?: number } {
  if (!input || typeof input !== 'object' || types.isProxy(input)) {
    throw new TypeError('Expected an executable order key.')
  }
  const prototype: unknown = Object.getPrototypeOf(input)
  const key = Object.getOwnPropertyDescriptor(input, 'key')
  const priority = Object.getOwnPropertyDescriptor(input, 'priority')
  if (
    (prototype !== null && prototype !== Object.prototype) ||
    Reflect.ownKeys(input).some((name) => name !== 'key' && name !== 'priority') ||
    !key?.enumerable ||
    !Object.hasOwn(key, 'value') ||
    typeof key.value !== 'string' ||
    !key.value ||
    (priority &&
      (!priority.enumerable ||
        !Object.hasOwn(priority, 'value') ||
        (priority.value !== undefined &&
          (typeof priority.value !== 'number' ||
            !Number.isSafeInteger(priority.value) ||
            priority.value < 0))))
  )
    throw new TypeError('Expected a nonempty executable order key and natural priority.')
  return { key: key.value, priority: priority?.value }
}

export function orderExecutables<Owner, Handler>(
  entries: readonly RegistryEntry<Owner, Handler>[],
): Selection<readonly RegistryEntry<Owner, Handler>[]> {
  if (!entries.length) return { kind: 'absent' }
  if (entries.some(({ orderKey }) => orderKey === undefined)) {
    throw new TypeError('An executable registration lacks its order key.')
  }
  const vector = [...entries].sort(
    (a, b) =>
      b.priority - a.priority || (a.orderKey! < b.orderKey! ? -1 : a.orderKey! > b.orderKey! ? 1 : 0),
  )
  for (let i = 1; i < vector.length; i++) {
    const left = vector[i - 1]
    const right = vector[i]
    if (left.priority === right.priority && left.orderKey === right.orderKey)
      return { kind: 'conflict' }
  }
  return { kind: 'value', value: vector }
}

export function continueOnce<Input, Output>(
  owner: InvocationScope,
  input: Input,
  enter: (input: Input, signal: AbortSignal) => Promise<Selection<Output>>,
  observe?: (kind: 'ordered-next' | 'ordered-next-refused', work: number) => void,
): Continuation<Input, Output> {
  let usedWork: number | undefined
  return (...args) => {
    if (!owner.ownsExecution()) throw new TypeError('Continuation is outside its owning invocation.')
    if (usedWork !== undefined) {
      observe?.('ordered-next-refused', usedWork)
      throw new TypeError('Continuation has already been used.')
    }
    // Reserve on the actual invocation before queuing the next scope.
    return owner.trackContinuation(
      () => Promise.resolve().then(() => enter(args.length ? args[0] : input, owner.signal)),
      (work) => {
        usedWork = work
        observe?.('ordered-next', work)
      },
    )
  }
}

export function executableResult(input: unknown): Selection<unknown> {
  if (input && typeof input === 'object' && !types.isProxy(input)) {
    const tag = Object.getOwnPropertyDescriptor(input, 'kind')
    if (tag?.value === 'absent' || tag?.value === 'conflict') return { kind: tag.value }
    const value = Object.getOwnPropertyDescriptor(input, 'value')
    if (tag?.value === 'value' && value && Object.hasOwn(value, 'value')) {
      return { kind: 'value', value: value.value }
    }
  }
  throw new TypeError('An executable body must return a dispatch result.')
}
