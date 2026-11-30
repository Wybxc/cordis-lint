import { ContributionStore } from './contributions.js'
import type { JsonValue } from '../model/program.js'
import { observeMultisetEntries } from './data-catalog.js'
import type { IdentityKey, RegistryKey } from './key-space.js'

export type Selection<Value> =
  { readonly kind: 'absent' | 'conflict' } | { readonly kind: 'value'; readonly value: Value }

export function selectByPriority<Value>(
  items: Iterable<Value>,
  priorityOf: (item: Value) => number,
): Selection<Value> {
  let priority = -1
  let result: Selection<Value> = { kind: 'absent' }
  for (const item of items) {
    const current = priorityOf(item)
    if (current < 0) continue
    if (current > priority) {
      priority = current
      result = { kind: 'value', value: item }
    } else if (current === priority) {
      result = { kind: 'conflict' }
    }
  }
  return result
}

export interface RegistrationMetadata {
  readonly namespace: IdentityKey
  readonly value: JsonValue
  readonly code: string
}

export interface RegistryEntry<Owner, Handler> {
  readonly owner: Owner
  readonly handler: Handler
  readonly registration?: number
  readonly priority: number
  readonly orderKey?: string
  readonly metadata?: RegistrationMetadata
}

export class CallbackRegistry<Owner, Handler> {
  readonly #contributions = new ContributionStore<RegistryEntry<Owner, Handler>>()

  register(
    key: RegistryKey,
    owner: Owner,
    handler: Handler,
    priority: number,
    registration?: number,
    observePosition?: (canonical: string) => void,
    orderKey?: string,
    metadata?: RegistrationMetadata,
  ): () => void {
    const entry = Object.freeze({
      owner,
      handler,
      priority,
      ...(orderKey !== undefined && { orderKey }),
      ...(registration !== undefined && { registration }),
      ...(metadata && { metadata }),
    })
    return this.#contributions.add(key, entry, observePosition)
  }

  activeEntries(
    key: RegistryKey,
    isActive: (owner: Owner) => boolean,
    observePosition?: (canonical: string) => void,
  ): readonly RegistryEntry<Owner, Handler>[] {
    return [...this.#contributions.entries(key, observePosition)].filter(({ owner }) => isActive(owner))
  }

  observeCatalog(namespace: IdentityKey, isActive: (owner: Owner) => boolean) {
    const entries: RegistrationMetadata[] = []
    for (const { owner, metadata } of this.#contributions.values()) {
      if (metadata?.namespace === namespace && isActive(owner)) entries.push(metadata)
    }
    return observeMultisetEntries(entries)
  }

  select(
    key: RegistryKey,
    isActive: (owner: Owner) => boolean,
    observePosition?: (canonical: string) => void,
  ): Selection<RegistryEntry<Owner, Handler>> {
    const position = this.position(key)
    observePosition?.(position)
    return this.selectAt(position, isActive)
  }

  position(key: RegistryKey): string {
    return this.#contributions.position(key)
  }

  selectAt(
    position: string,
    isActive: (owner: Owner) => boolean,
  ): Selection<RegistryEntry<Owner, Handler>> {
    return selectByPriority(this.#contributions.entriesAt(position), ({ owner, priority }) =>
      isActive(owner) ? priority : -1,
    )
  }
}
