import { types } from 'node:util'
import type { JsonValue } from '../model/program.js'
import { ContributionStore } from './contributions.js'
import { priorityOf } from './definitions.js'
import { canonicalJson, normalizeJson } from './json-data.js'
import type { RegistryKey } from './key-space.js'
import type { Selection } from './registry.js'

type Scalar = string | number | boolean | null

export type ImmutableData<Value> = [JsonValue] extends [Value]
  ? JsonValue
  : Value extends Scalar
    ? Value
    : Value extends (...args: never[]) => unknown
      ? never
      : Value extends object
        ? { readonly [Key in keyof Value]: ImmutableData<Value[Key]> }
        : never

export interface PriorityContribution<Value> {
  readonly value: ImmutableData<Value>
  readonly priority?: number
}

export type PriorityObservation<Value> = Selection<ImmutableData<Value>>

export interface MultisetEntry<Value> {
  readonly value: Value
  readonly count: number
}

export type MultisetObservation<Value> = Selection<readonly MultisetEntry<ImmutableData<Value>>[]>

export interface RankedData {
  readonly priority: number
  readonly value: JsonValue
  readonly code: string
}

interface Entry<Owner> extends RankedData {
  readonly token: number
  readonly owner: Owner
}

const absent = Object.freeze({ kind: 'absent' } as const)
const conflict = Object.freeze({ kind: 'conflict' } as const)

/** Keeps independently owned contributions within one provider generation. */
export class DataCatalog<Owner> {
  readonly #contributions = new ContributionStore<Entry<Owner>>()

  #nextToken = 0

  add(
    key: RegistryKey,
    owner: Owner,
    data: unknown,
    priority?: number,
    token?: number,
    observeContribution?: (canonical: string, priority: number, value: string) => void,
  ): () => void {
    const rank = priorityOf(priority)
    const value = normalizeJson(data)
    const entry: Entry<Owner> = {
      token: token ?? this.#nextToken++,
      owner,
      priority: rank,
      value,
      code: canonicalJson(value),
    }
    return this.#contributions.add(
      key,
      entry,
      observeContribution && ((position) => observeContribution(position, entry.priority, entry.code)),
    )
  }

  observePriority(
    key: RegistryKey,
    isActive: (owner: Owner) => boolean,
  ): PriorityObservation<JsonValue> {
    return this.#priority(this.#contributions.entries(key), isActive)
  }

  watchPriority(
    key: RegistryKey,
    isActive: (owner: Owner) => boolean,
    observePosition?: (canonical: string) => void,
  ) {
    const entries = this.#contributions.snapshot(key, observePosition)
    return () => {
      const live = [...entries()].filter(({ owner }) => isActive(owner))
      return {
        tokens: Object.freeze(live.map(({ token }) => token)),
        observation: this.#priority(live, () => true),
      }
    }
  }

  #priority(
    entries: Iterable<Entry<Owner>>,
    isActive: (owner: Owner) => boolean,
  ): PriorityObservation<JsonValue> {
    const leaders = priorityLeaders(entries, ({ owner }) => isActive(owner))
    if (!leaders.size) return absent
    if (leaders.size > 1) return conflict
    return Object.freeze({ kind: 'value', value: leaders.values().next().value! })
  }

  observeMultiset(
    key: RegistryKey,
    isActive: (owner: Owner) => boolean,
  ): { readonly kind: 'value'; readonly value: readonly MultisetEntry<JsonValue>[] } {
    return observeMultisetEntries(this.#contributions.entries(key), ({ owner }) => isActive(owner))
  }
}

export function observeMultisetEntries<
  Entry extends { readonly value: JsonValue; readonly code: string },
>(
  entries: Iterable<Entry>,
  isActive: (entry: Entry) => boolean = () => true,
): { readonly kind: 'value'; readonly value: readonly MultisetEntry<JsonValue>[] } {
  const groups = new Map<string, { value: JsonValue; count: number }>()
  for (const entry of entries) {
    if (!isActive(entry)) continue
    const { value, code } = entry
    const group = groups.get(code)
    if (group) group.count++
    else groups.set(code, { value, count: 1 })
  }
  const value = [...groups.keys()].sort().map((code) => Object.freeze(groups.get(code)!))
  return Object.freeze({ kind: 'value', value: Object.freeze(value) })
}

/** Groups the highest-priority entries by canonical data equality. */
export function priorityLeaders<Entry extends RankedData>(
  entries: Iterable<Entry>,
  isActive: (entry: Entry) => boolean = () => true,
): ReadonlyMap<string, JsonValue> {
  let priority = -1
  const leaders = new Map<string, JsonValue>()
  for (const entry of entries) {
    if (!isActive(entry) || entry.priority < priority) continue
    if (entry.priority > priority) {
      leaders.clear()
      priority = entry.priority
    }
    leaders.set(entry.code, entry.value)
  }
  return leaders
}

export function priorityInput(input: unknown): { value: unknown; priority?: number } {
  if (typeof input !== 'object' || input === null || types.isProxy(input)) {
    throw new TypeError('Expected a priority contribution with a value.')
  }
  const prototype: unknown = Object.getPrototypeOf(input)
  if (prototype !== null && prototype !== Object.prototype) {
    throw new TypeError('Expected a plain priority contribution.')
  }
  const keys = Reflect.ownKeys(input)
  if (keys.some((key) => key !== 'value' && key !== 'priority')) {
    throw new TypeError('Expected only value and priority fields.')
  }
  const value = Object.getOwnPropertyDescriptor(input, 'value')
  const priority = Object.getOwnPropertyDescriptor(input, 'priority')
  if (
    !value?.enumerable ||
    !Object.hasOwn(value, 'value') ||
    (priority &&
      (!priority.enumerable ||
        !Object.hasOwn(priority, 'value') ||
        (priority.value !== undefined && typeof priority.value !== 'number')))
  ) {
    throw new TypeError('Expected a data value and an optional numeric priority.')
  }
  return { value: value.value, priority: priority?.value }
}
