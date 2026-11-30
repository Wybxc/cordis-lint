import { RegistryKeySpace, type RegistryKey } from './key-space.js'

/** An indexed bag whose entries can each be withdrawn by their own receipt. */
export class ContributionStore<Entry> {
  readonly #keys = new RegistryKeySpace()
  readonly #slots = new Map<string, Map<symbol, Entry>>()

  add(key: RegistryKey, entry: Entry, observePosition?: (canonical: string) => void): () => void {
    const position = this.position(key)
    observePosition?.(position)

    let bag = this.#slots.get(position)
    if (!bag) {
      bag = new Map()
      this.#slots.set(position, bag)
    }
    const token = Symbol()
    bag.set(token, entry)
    return () => {
      if (bag.delete(token) && !bag.size) this.#slots.delete(position)
    }
  }

  snapshot(key: RegistryKey, observePosition?: (canonical: string) => void): () => Iterable<Entry> {
    const position = this.position(key)
    observePosition?.(position)
    return () => this.entriesAt(position)
  }

  *values(): Iterable<Entry> {
    for (const bag of this.#slots.values()) yield* bag.values()
  }

  entries(key: RegistryKey, observePosition?: (canonical: string) => void): Iterable<Entry> {
    const position = this.position(key)
    observePosition?.(position)
    return this.entriesAt(position)
  }

  position(key: RegistryKey): string {
    return this.#keys.canonical(key)
  }

  entriesAt(position: string): Iterable<Entry> {
    return this.#slots.get(position)?.values() ?? []
  }
}
