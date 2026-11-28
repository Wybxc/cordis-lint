import { Admission } from '../model/admission/validate.js'
import type { JsonObject, JsonValue } from '../model/program.js'
import { priorityOf } from './definitions.js'
import { RegistryKeySpace, type RegistryKey } from './key-space.js'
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
  readonly owner: Owner
  readonly priority: number
  readonly value: JsonValue
  readonly code: string
}

const absent = Object.freeze({ kind: 'absent' } as const)
const conflict = Object.freeze({ kind: 'conflict' } as const)

function normalize(data: unknown): JsonValue {
  const admission = new Admission()
  const value = admission.json(data, [])
  const problem = admission.diagnostics[0]
  if (problem || value === undefined) {
    throw new TypeError(problem?.message ?? 'Expected a finite JSON contribution.')
  }
  return value
}

/** Encodes normalized data without invoking object or array serialization hooks. */
function canonical(value: JsonValue): string {
  const parts: string[] = []
  function write(current: JsonValue): void {
    if (current === null || typeof current !== 'object') {
      parts.push(JSON.stringify(current))
    } else if (Array.isArray(current)) {
      parts.push('[')
      for (let index = 0; index < current.length; index++) {
        if (index > 0) parts.push(',')
        write(current[index])
      }
      parts.push(']')
    } else {
      const record = current as JsonObject
      parts.push('{')
      let separator = ''
      for (const key of Object.keys(record)) {
        parts.push(separator, JSON.stringify(key), ':')
        write(record[key])
        separator = ','
      }
      parts.push('}')
    }
  }
  write(value)
  return parts.join('')
}

/** Keeps independently owned contributions within one provider generation. */
export class DataCatalog<Owner> {
  readonly #keys = new RegistryKeySpace()
  readonly #entries = new Map<string, Set<Entry<Owner>>>()

  add(key: RegistryKey, owner: Owner, data: unknown, priority?: number): () => void {
    const rank = priorityOf(priority)
    const value = normalize(data)
    const entry: Entry<Owner> = { owner, priority: rank, value, code: canonical(value) }
    const position = this.#keys.canonical(key)
    let entries = this.#entries.get(position)
    if (!entries) {
      entries = new Set()
      this.#entries.set(position, entries)
    }
    entries.add(entry)
    return () => {
      if (entries.delete(entry) && entries.size === 0) this.#entries.delete(position)
    }
  }

  observePriority(
    key: RegistryKey,
    isActive: (owner: Owner) => boolean,
  ): PriorityObservation<JsonValue> {
    let top: Entry<Owner> | undefined
    let tied = false
    for (const entry of this.#entries.get(this.#keys.canonical(key)) ?? []) {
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
    const groups = new Map<string, { value: JsonValue; count: number }>()
    for (const { owner, value, code } of this.#entries.get(this.#keys.canonical(key)) ?? []) {
      if (!isActive(owner)) continue
      const group = groups.get(code)
      if (group) group.count++
      else groups.set(code, { value, count: 1 })
    }
    const value = [...groups.keys()].sort().map((code) => Object.freeze(groups.get(code)!))
    return Object.freeze({ kind: 'value', value: Object.freeze(value) })
  }
}
