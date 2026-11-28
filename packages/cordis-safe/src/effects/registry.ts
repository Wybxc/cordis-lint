import { ContributionStore } from './contributions.js'
import type { RegistryKey } from './key-space.js'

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

export interface RegistryEntry<Owner, Handler> {
  readonly owner: Owner
  readonly handler: Handler
  readonly registration?: number
  readonly priority: number
  readonly orderKey?: string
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
  ): () => void {
    const entry = Object.freeze({
      owner,
      handler,
      priority,
      ...(orderKey !== undefined && { orderKey }),
      ...(registration !== undefined && { registration }),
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

  select(
    key: RegistryKey,
    isActive: (owner: Owner) => boolean,
    observePosition?: (canonical: string) => void,
  ): Selection<RegistryEntry<Owner, Handler>> {
    return selectByPriority(this.#contributions.entries(key, observePosition), ({ owner, priority }) =>
      isActive(owner) ? priority : -1,
    )
  }
}
