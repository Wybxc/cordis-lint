import type { JsonObject, JsonValue } from '../../model/index.js'
import type { Contribution, Resolution } from '../lifecycle/types.js'

const emptyInitial: JsonObject = Object.freeze({})

/** A provider generation has one bag. Each undo can withdraw only its own token. */
export class ContributionBag {
  readonly #entries = new Map<number, Contribution>()
  readonly #slots = new Map<string, Set<number>>()

  constructor(readonly initial: JsonObject = emptyInitial) {}

  put(contribution: Contribution): void {
    const { token, slot } = contribution
    this.#entries.set(token, contribution)
    let tokens = this.#slots.get(slot)
    if (!tokens) this.#slots.set(slot, (tokens = new Set()))
    tokens.add(token)
  }

  withdraw(token: number): void {
    const entry = this.#entries.get(token)
    if (!entry) return
    this.#entries.delete(token)
    const tokens = this.#slots.get(entry.slot)!
    tokens.delete(token)
    if (tokens.size === 0) this.#slots.delete(entry.slot)
  }

  observe(slot: string): Resolution {
    const tokens = this.#slots.get(slot)
    if (!tokens) {
      return Object.hasOwn(this.initial, slot)
        ? { kind: 'value', value: this.initial[slot] }
        : { kind: 'absent' }
    }

    let rank = -1
    let value: JsonValue = null
    let canonical: string | undefined
    let conflict = false
    for (const token of tokens) {
      const entry = this.#entries.get(token)!
      if (entry.priority > rank) {
        rank = entry.priority
        value = entry.value
        canonical = JSON.stringify(entry.value)
        conflict = false
      } else if (entry.priority === rank && JSON.stringify(entry.value) !== canonical) {
        conflict = true
      }
    }
    return conflict ? { kind: 'conflict' } : { kind: 'value', value }
  }

  slots(): readonly { readonly slot: string; readonly resolution: Resolution }[] {
    const names = [...new Set([...Object.keys(this.initial), ...this.#slots.keys()])].sort()
    return names.map((slot) => ({ slot, resolution: this.observe(slot) }))
  }

  contributions(): readonly Contribution[] {
    return [...this.#entries.values()].map((entry) => ({ ...entry }))
  }
}
