import type { Component } from '../../model/index.js'
import {
  scopedComponentsOf,
  scopedRootsOf,
  type ScopedComponentDeclaration,
  type ScopedPlan,
} from '../../model/scoped.js'
import type { FiberId } from '../lifecycle/types.js'

export type ScopeSegment =
  | readonly [kind: 'root' | 'spawn', index: number]
  | readonly [kind: 'reaction', handler: number, fiber: number]
export type ScopePath = readonly ScopeSegment[]

export type ExportSelection =
  | { readonly kind: 'absent' }
  | { readonly kind: 'selected'; readonly fiber: FiberId; readonly priority: number }
  | { readonly kind: 'conflict'; readonly fibers: readonly FiberId[]; readonly priority: number }

export interface ScopedInstance {
  readonly path: ScopePath
  readonly local: ReadonlyMap<string, string>
  selected: ReadonlyMap<string, string>
  spawned: number
}

interface Candidate {
  readonly fiber: FiberId
  readonly priority: number
  readonly key: string
}

export const physicalKey = (scope: ScopePath, name: string): string => JSON.stringify([scope, name])

export class ScopedServices {
  readonly components: Readonly<Record<string, Component>>
  readonly roots: ReadonlySet<string>
  readonly #declarations: Readonly<Record<string, ScopedComponentDeclaration>>
  readonly #exports = new Map<string, Map<FiberId, Candidate>>()
  readonly #dependencies = new Map<string, ReadonlyMap<string, 'local' | 'global'>>()

  constructor(plan: ScopedPlan) {
    this.#declarations = scopedComponentsOf(plan)
    this.roots = new Set(scopedRootsOf(plan))
    const components: Record<string, Component> = Object.create(null)
    for (const [name, component] of Object.entries(this.#declarations)) {
      this.#dependencies.set(name, new Map(component.requires.map(({ key, kind }) => [key, kind])))
      components[name] = {
        requires: component.requires.map(({ key }) => key),
        provides: [...component.private, ...Object.keys(component.exports)],
        program: component.program,
        reactions: component.reactions,
      }
    }
    this.components = components
  }

  instance(
    name: string,
    next: number,
    parent?: { name: string; scope: ScopedInstance; site: ScopeSegment },
  ): ScopedInstance {
    const local = new Map(parent?.scope.local)
    const selected = new Map<string, string>()
    if (parent) {
      for (const key of this.#declarations[parent.name].private) {
        local.set(key, physicalKey(parent.scope.path, key))
      }
      // The child keeps the inherited choices in its own declaration order.
      for (const [key, kind] of this.#dependencies.get(name)!) {
        if (kind === 'global') {
          selected.set(key, parent.scope.selected.get(key) ?? physicalKey([], key))
        }
      }
    }
    const segment: ScopeSegment = Object.freeze(parent?.site ?? (['root', next] as const))
    const path = Object.freeze([segment, ...(parent?.scope.path ?? [])])
    return { path, local, selected, spawned: 0 }
  }

  key(name: string, scope: ScopedInstance, key: string, selected = scope.selected): string | undefined {
    switch (this.#dependencies.get(name)!.get(key)) {
      case 'local':
        return scope.local.get(key)
      case 'global':
        return selected.get(key)
      default:
        return physicalKey(scope.path, key)
    }
  }

  choose(name: string): ReadonlyMap<string, string> | undefined {
    const selected = new Map<string, string>()
    for (const [key, kind] of this.#dependencies.get(name)!) {
      if (kind !== 'global') continue
      const candidate = this.#top(key)
      if (candidate.length !== 1) return
      selected.set(key, candidate[0].key)
    }
    return selected
  }

  fresh(name: string, scope: ScopedInstance): boolean {
    const committed = scope.selected.entries()
    for (const [key, kind] of this.#dependencies.get(name)!) {
      if (kind !== 'global') continue
      const selected = this.#top(key)
      const previous = committed.next()
      if (
        previous.done ||
        previous.value[0] !== key ||
        selected.length !== 1 ||
        selected[0].key !== previous.value[1]
      ) {
        return false
      }
    }
    return committed.next().done === true
  }

  activate(fiber: FiberId, name: string, scope: ScopedInstance): void {
    for (const [key, priority] of Object.entries(this.#declarations[name].exports)) {
      let candidates = this.#exports.get(key)
      if (!candidates) this.#exports.set(key, (candidates = new Map()))
      candidates.set(fiber, { fiber, priority, key: physicalKey(scope.path, key) })
    }
  }

  deactivate(fiber: FiberId, name: string): void {
    for (const key of Object.keys(this.#declarations[name].exports)) {
      const candidates = this.#exports.get(key)!
      candidates.delete(fiber)
      if (!candidates.size) this.#exports.delete(key)
    }
  }

  #top(name: string): Candidate[] {
    let priority = -1
    const winners: Candidate[] = []
    for (const candidate of this.#exports.get(name)?.values() ?? []) {
      if (candidate.priority < priority) continue
      if (candidate.priority > priority) {
        priority = candidate.priority
        winners.length = 0
      }
      winners.push(candidate)
    }
    return winners
  }

  observe(name: string): ExportSelection {
    const top = this.#top(name)
    if (!top.length) return { kind: 'absent' }
    const { fiber, priority } = top[0]
    if (top.length === 1) return { kind: 'selected', fiber, priority }
    return { kind: 'conflict', fibers: top.map((item) => item.fiber).sort((a, b) => a - b), priority }
  }

  locate(
    name: string,
  ):
    | { readonly kind: 'absent' | 'conflict' }
    | { readonly kind: 'selected'; readonly candidate: Candidate } {
    const top = this.#top(name)
    if (top.length === 1) return { kind: 'selected', candidate: top[0] }
    return { kind: top.length === 0 ? 'absent' : 'conflict' }
  }

  winner(name: string): Candidate | undefined {
    const selection = this.locate(name)
    if (selection.kind === 'selected') return selection.candidate
  }

  candidateNames(): Iterable<string> {
    return this.#exports.keys()
  }
}
