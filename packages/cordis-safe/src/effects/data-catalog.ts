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

interface Entry<Owner> {
  readonly token: number
  readonly owner: Owner
  readonly priority: number
  readonly value: JsonValue
  readonly code: string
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
    let top: Entry<Owner> | undefined
    let tied = false
    for (const entry of entries) {
      if (!isActive(entry.owner)) continue
      if (!top || entry.priority > top.priority) {
        top = entry
        tied = false
      } else if (entry.priority === top.priority && entry.code !== top.code) {
        tied = true
      }
    }
    if (!top) return absent
    return tied ? conflict : Object.freeze({ kind: 'value', value: top.value })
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
