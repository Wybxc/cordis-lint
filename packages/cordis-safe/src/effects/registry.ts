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
  readonly priority: number
}

export class CallbackRegistry<Owner, Handler> {
  readonly #slots = new Map<string, Set<RegistryEntry<Owner, Handler>>>()

  register(key: string, owner: Owner, handler: Handler, priority: number): () => void {
    const entry = Object.freeze({ owner, handler, priority })
    let slot = this.#slots.get(key)
    if (!slot) {
      slot = new Set()
      this.#slots.set(key, slot)
    }
    slot.add(entry)
    return () => {
      if (slot.delete(entry) && slot.size === 0) this.#slots.delete(key)
    }
  }

  activeEntries(
    key: string,
    isActive: (owner: Owner) => boolean,
  ): readonly RegistryEntry<Owner, Handler>[] {
    return [...(this.#slots.get(key) ?? [])].filter(({ owner }) => isActive(owner))
  }

  select(key: string, isActive: (owner: Owner) => boolean): Selection<RegistryEntry<Owner, Handler>> {
    return selectByPriority(this.#slots.get(key) ?? [], ({ owner, priority }) =>
      isActive(owner) ? priority : -1,
    )
  }
}
