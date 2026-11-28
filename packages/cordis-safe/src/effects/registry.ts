import { RegistryKeySpace, type RegistryKey } from './key-space.js'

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
  readonly #keys = new RegistryKeySpace()
  readonly #slots = new Map<string, Set<RegistryEntry<Owner, Handler>>>()

  register(
    key: RegistryKey,
    owner: Owner,
    handler: Handler,
    priority: number,
    registration?: number,
    observePosition?: (canonical: string) => void,
    orderKey?: string,
  ): () => void {
    const code = this.#keys.canonical(key)
    observePosition?.(code)
    const entry = Object.freeze({
      owner,
      handler,
      priority,
      ...(orderKey !== undefined && { orderKey }),
      ...(registration !== undefined && { registration }),
    })
    let slot = this.#slots.get(code)
    if (!slot) {
      slot = new Set()
      this.#slots.set(code, slot)
    }
    slot.add(entry)
    return () => {
      if (slot.delete(entry) && slot.size === 0) this.#slots.delete(code)
    }
  }

  activeEntries(
    key: RegistryKey,
    isActive: (owner: Owner) => boolean,
    observePosition?: (canonical: string) => void,
  ): readonly RegistryEntry<Owner, Handler>[] {
    const code = this.#keys.canonical(key)
    observePosition?.(code)
    return [...(this.#slots.get(code) ?? [])].filter(({ owner }) => isActive(owner))
  }

  select(
    key: RegistryKey,
    isActive: (owner: Owner) => boolean,
    observePosition?: (canonical: string) => void,
  ): Selection<RegistryEntry<Owner, Handler>> {
    const code = this.#keys.canonical(key)
    observePosition?.(code)
    return selectByPriority(this.#slots.get(code) ?? [], ({ owner, priority }) =>
      isActive(owner) ? priority : -1,
    )
  }
}
