import type { JsonValue } from '../model/program.js'
import { ContributionStore } from './contributions.js'
import {
  priorityInput,
  priorityLeaders,
  type ImmutableData,
  type PriorityContribution,
  type RankedData,
} from './data-catalog.js'
import { priorityOf, type ActivationResourceDriver } from './definitions.js'
import { canonicalJson, normalizeJson } from './json-data.js'
import { isIdentityKey, type IdentityKey } from './key-space.js'

export interface LayeredValueTarget<Value> {
  /** All adapters for the same physical target must use this identity. */
  readonly key: IdentityKey
  read(): Value
  write(value: ImmutableData<Value>): void
}

declare const leaseIdentity: unique symbol

export interface LayeredValueLease {
  readonly [leaseIdentity]: true
}

export type LayeredValueInspection<Value> =
  | { readonly kind: 'idle' }
  | { readonly kind: 'value'; readonly base: Value; readonly value: Value }
  | { readonly kind: 'conflict'; readonly base: Value; readonly values: readonly Value[] }
  | { readonly kind: 'drifted'; readonly expected: Value; readonly actual: Value }
  | { readonly kind: 'failed'; readonly error: unknown }

export interface LayeredValue<Value> {
  layer(input: PriorityContribution<Value>): ActivationResourceDriver<LayeredValueLease>
  /** Last managed observation, intended for host diagnostics. */
  inspect(): LayeredValueInspection<ImmutableData<Value>>
}

type Blocked = Extract<LayeredValueInspection<JsonValue>, { kind: 'drifted' | 'failed' }>
type ValueState = Exclude<LayeredValueInspection<JsonValue>, Blocked>

interface Epoch {
  readonly base: JsonValue
  expected: JsonValue
  size: number
}

const idle = Object.freeze({ kind: 'idle' } as const)
const activeOwners = new WeakMap<IdentityKey, object>()

/** Adapts a synchronous single-writer host setting to independently owned layers. */
export function createLayeredValue<Value>(target: LayeredValueTarget<Value>): LayeredValue<Value> {
  const { key, read, write } = target
  if (!isIdentityKey(key) || typeof read !== 'function' || typeof write !== 'function') {
    throw new TypeError('Expected a layered target with an identity key, reader and writer.')
  }
  const owner = Object.freeze({})
  const contributions = new ContributionStore<RankedData>()
  let epoch: Epoch | undefined
  let observation: ValueState = idle
  let blocked: Blocked | undefined
  let busy = false

  function exclusively<Result>(work: () => Result): Result {
    if (busy) throw new Error('Reentrant layered target mutation.')
    busy = true
    try {
      return work()
    } finally {
      busy = false
    }
  }

  function failed(operation: string, cause: unknown): never {
    const error = new Error(`Layered target ${operation} failed.`, { cause })
    blocked = Object.freeze({ kind: 'failed', error })
    throw error
  }

  function checkBlocked(): void {
    if (blocked?.kind === 'failed') throw blocked.error
    if (blocked?.kind === 'drifted') throw new Error('Layered target changed outside its owner.')
  }

  function readPhysical(): JsonValue {
    try {
      return normalizeJson(read.call(target))
    } catch (error) {
      return failed('read', error)
    }
  }

  function checkPhysical(expected: JsonValue): void {
    const actual = readPhysical()
    if (canonicalJson(actual) !== canonicalJson(expected)) {
      blocked = Object.freeze({ kind: 'drifted', expected, actual })
      checkBlocked()
    }
  }

  function openEpoch(): Epoch {
    if (activeOwners.has(key)) throw new Error('Layered target already has an active owner.')
    // Reserve even during the first read so an adapter cannot start a second owner.
    activeOwners.set(key, owner)
    try {
      const base = readPhysical()
      return { base, expected: base, size: 0 }
    } catch (error) {
      activeOwners.delete(key)
      throw error
    }
  }

  function retireIfEmpty(current: Epoch): void {
    if (current.size > 0) return
    epoch = undefined
    observation = idle
    activeOwners.delete(key)
  }

  function materialize(current: Epoch): void {
    const leaders = priorityLeaders(contributions.entries(key))
    let next: ValueState = idle
    let effective = current.base
    if (leaders.size === 1) {
      effective = leaders.values().next().value!
      next = Object.freeze({ kind: 'value', base: current.base, value: effective })
    } else if (leaders.size > 1) {
      const values = [...leaders.keys()].sort().map((code) => leaders.get(code)!)
      next = Object.freeze({ kind: 'conflict', base: current.base, values: Object.freeze(values) })
    }

    if (canonicalJson(current.expected) !== canonicalJson(effective)) {
      try {
        const result: unknown = write.call(target, effective as ImmutableData<Value>)
        if (result !== undefined) throw new TypeError('Expected a synchronous void writer.')
      } catch (error) {
        // A throwing adapter may have touched the host. Quarantine without guessing a rollback.
        failed('write', error)
      }
      checkPhysical(effective)
      current.expected = effective
    }
    observation = next
  }

  function layer(input: PriorityContribution<Value>): ActivationResourceDriver<LayeredValueLease> {
    const { value: data, priority } = priorityInput(input)
    const value = normalizeJson(data)
    const entry = { value, code: canonicalJson(value), priority: priorityOf(priority) }
    const leases = new WeakMap<LayeredValueLease, () => void>()

    return Object.freeze({
      acquire(signal: AbortSignal): LayeredValueLease {
        return exclusively(() => {
          signal.throwIfAborted()
          checkBlocked()
          const current = epoch ?? (epoch = openEpoch())
          try {
            if (current.size > 0) checkPhysical(current.expected)
            const withdraw = contributions.add(key, entry)
            current.size++
            try {
              materialize(current)
            } catch (error) {
              withdraw()
              current.size--
              throw error
            }
            const lease = Object.freeze(Object.create(null)) as LayeredValueLease
            leases.set(lease, withdraw)
            return lease
          } finally {
            retireIfEmpty(current)
          }
        })
      },
      release(lease: LayeredValueLease): void {
        exclusively(() => {
          const withdraw = leases.get(lease)
          const current = epoch
          if (!withdraw || !current) throw new TypeError('Expected a live lease from this layer.')
          leases.delete(lease)
          withdraw()
          current.size--
          try {
            checkBlocked()
            checkPhysical(current.expected)
            materialize(current)
          } finally {
            retireIfEmpty(current)
          }
        })
      },
    })
  }

  return Object.freeze({
    layer,
    inspect: () => (blocked ?? observation) as LayeredValueInspection<ImmutableData<Value>>,
  })
}
