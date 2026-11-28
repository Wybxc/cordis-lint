import { types } from 'node:util'
import type { Component, ProgramVariant, Reaction } from '../component.js'
import type { Diagnostic } from '../diagnostics.js'
import type { Instruction, JsonValue } from '../program.js'
import { rankPlan } from './ranking.js'

type Path = Diagnostic['path']
const hasOwn = Object.hasOwn

export function presenceKey(keys: readonly string[]): string {
  return JSON.stringify([...keys].sort())
}

class Admission {
  readonly diagnostics: Diagnostic[] = []
  readonly components = new Map<string, Component>()
  ranks: ReadonlyMap<string, number> = new Map()
  children: ReadonlySet<string> = new Set()
  programBound = 0
  readonly #jsonParents = new Set<object>()

  report(code: string, path: Path, message: string): void {
    this.diagnostics.push({ code, path, message })
  }

  record(input: unknown, path: Path, allowed?: readonly string[]): Record<string, unknown> | undefined {
    if (input === null || typeof input !== 'object' || types.isProxy(input) || Array.isArray(input)) {
      this.report('shape', path, 'Expected a plain object.')
      return
    }
    const prototype: unknown = Object.getPrototypeOf(input)
    if (prototype !== null && prototype !== Object.prototype) {
      this.report('shape', path, 'Expected a plain object.')
      return
    }
    const record: Record<string, unknown> = Object.create(null)
    for (const key of Reflect.ownKeys(input)) {
      const property = Object.getOwnPropertyDescriptor(input, key)
      if (typeof key !== 'string' || !property?.enumerable || !hasOwn(property, 'value')) {
        this.report('shape', path, 'Expected only enumerable string-keyed data properties.')
        continue
      }
      if (allowed && !allowed.includes(key)) {
        this.report('unknown-field', [...path, key], `Unknown field ${JSON.stringify(key)}.`)
        continue
      }
      record[key] = property.value
    }
    return record
  }

  array(input: unknown, path: Path): unknown[] | undefined {
    if (
      types.isProxy(input) ||
      !Array.isArray(input) ||
      Object.getPrototypeOf(input) !== Array.prototype
    ) {
      this.report('shape', path, 'Expected an array.')
      return
    }
    const keys = Reflect.ownKeys(input)
    if (keys.length !== input.length + 1) {
      this.report('shape', path, 'Expected a dense array without extra properties.')
      return
    }
    const result: unknown[] = []
    for (let index = 0; index < input.length; index++) {
      const property = Object.getOwnPropertyDescriptor(input, String(index))
      if (!property?.enumerable || !hasOwn(property, 'value')) {
        this.report('shape', [...path, index], 'Expected an array data element.')
        return
      }
      result.push(property.value)
    }
    return result
  }

  name(input: unknown, path: Path): string | undefined {
    if (typeof input === 'string' && input.length > 0) return input
    this.report('name', path, 'Expected a nonempty name.')
  }

  names(input: unknown, path: Path): string[] {
    const names = new Set<string>()
    this.array(input, path)?.forEach((value, index) => {
      const name = this.name(value, [...path, index])
      if (name !== undefined) {
        if (names.has(name))
          this.report('duplicate-name', [...path, index], `Duplicate name ${JSON.stringify(name)}.`)
        names.add(name)
      }
    })
    return [...names]
  }

  json(input: unknown, path: Path): JsonValue | undefined {
    if (input === null || typeof input === 'string' || typeof input === 'boolean') return input
    if (typeof input === 'number' && Number.isFinite(input)) return Object.is(input, -0) ? 0 : input
    if (typeof input !== 'object' || types.isProxy(input)) {
      this.report('json-value', path, 'Expected a finite JSON value.')
      return
    }
    if (this.#jsonParents.has(input)) {
      this.report('json-cycle', path, 'JSON values cannot contain cycles.')
      return
    }
    this.#jsonParents.add(input)
    try {
      if (Array.isArray(input)) {
        const elements = this.array(input, path)
        return (
          elements &&
          Object.freeze(elements.map((value, index) => this.json(value, [...path, index]) ?? null))
        )
      }
      const record = this.record(input, path)
      if (!record) return
      const json: Record<string, JsonValue> = Object.create(null)
      for (const key of Object.keys(record).sort()) {
        json[key] = this.json(record[key], [...path, key]) ?? null
      }
      return Object.freeze(json)
    } finally {
      this.#jsonParents.delete(input)
    }
  }

  instruction(input: unknown, path: Path): Instruction | undefined {
    const candidate = this.record(input, path)
    if (!candidate) return
    switch (candidate.op) {
      case 'provide': {
        const item = this.record(input, path, ['op', 'key', 'initial'])!
        const key = this.name(item.key, [...path, 'key'])
        const initial = hasOwn(item, 'initial')
          ? this.record(item.initial, [...path, 'initial'])
          : undefined
        const values: Record<string, JsonValue> = Object.create(null)
        if (initial) {
          for (const slot of Object.keys(initial).sort()) {
            this.name(slot, [...path, 'initial', slot])
            values[slot] = this.json(initial[slot], [...path, 'initial', slot]) ?? null
          }
        }
        if (key !== undefined) return { op: 'provide', key, initial: Object.freeze(values) }
        return
      }
      case 'put': {
        const item = this.record(input, path, ['op', 'key', 'slot', 'value', 'priority'])!
        const key = this.name(item.key, [...path, 'key'])
        const slot = this.name(item.slot, [...path, 'slot'])
        const value = this.json(item.value, [...path, 'value'])
        const priority = hasOwn(item, 'priority') ? item.priority : 0
        if (typeof priority !== 'number' || !Number.isSafeInteger(priority) || priority < 0) {
          this.report(
            'priority',
            [...path, 'priority'],
            'Expected a nonnegative safe integer priority.',
          )
          return
        }
        if (key !== undefined && slot !== undefined && value !== undefined)
          return { op: 'put', key, slot, value, priority }
        return
      }
      case 'spawn': {
        const item = this.record(input, path, ['op', 'component'])!
        const component = this.name(item.component, [...path, 'component'])
        if (component !== undefined) return { op: 'spawn', component }
        return
      }
      case 'fail':
        this.record(input, path, ['op'])
        return { op: 'fail' }
      default:
        this.report(
          'instruction',
          [...path, 'op'],
          'Expected an instruction: provide, put, spawn or fail.',
        )
    }
  }

  program(
    input: unknown,
    path: Path,
    requires: readonly string[],
    provides: readonly string[],
  ): Instruction[] {
    const required = new Set(requires)
    const declared = new Set(provides)
    const provided = new Set<string>()
    const program: Instruction[] = []
    let failed = false
    this.array(input, path)?.forEach((value, index) => {
      const site = [...path, index]
      if (failed) this.report('unreachable', site, 'An instruction cannot follow explicit failure.')
      const item = this.instruction(value, site)
      if (!item) return
      program.push(item)
      switch (item.op) {
        case 'provide':
          if (!declared.has(item.key))
            this.report(
              'undeclared-provision',
              [...site, 'key'],
              `Service ${item.key} is absent from provides.`,
            )
          if (provided.has(item.key))
            this.report(
              'duplicate-provision',
              [...site, 'key'],
              `Service ${item.key} is already provided on this path.`,
            )
          provided.add(item.key)
          break
        case 'put':
          if (!required.has(item.key) && !provided.has(item.key)) {
            this.report(
              'undeclared-access',
              [...site, 'key'],
              `Service ${item.key} must be required or provided earlier on this path.`,
            )
          }
          break
        case 'fail':
          failed = true
          break
      }
    })
    if (!failed) {
      for (const key of provides) {
        if (!provided.has(key))
          this.report('total-provision', path, `Successful startup must provide ${key}.`)
      }
    }
    const bound = program.at(-1)?.op === 'fail' ? program.length - 1 : program.length
    this.programBound = Math.max(this.programBound, bound)
    return program
  }

  component(input: unknown, path: Path): Component | undefined {
    const raw = this.record(input, path, [
      'requires',
      'provides',
      'program',
      'optional',
      'variants',
      'reactions',
    ])
    if (!raw) return
    const requires = this.names(raw.requires, [...path, 'requires'])
    const provides = this.names(raw.provides, [...path, 'provides'])
    const optional = hasOwn(raw, 'optional') ? this.names(raw.optional, [...path, 'optional']) : []
    for (const [index, key] of optional.entries()) {
      if (requires.includes(key))
        this.report(
          'optional-overlap',
          [...path, 'optional', index],
          'A required service cannot also be optional.',
        )
    }
    const program = this.program(raw.program, [...path, 'program'], requires, provides)
    const variants: ProgramVariant[] = []
    const masks = new Set<string>()
    if (hasOwn(raw, 'variants')) {
      this.array(raw.variants, [...path, 'variants'])?.forEach((value, index) => {
        const site = [...path, 'variants', index]
        const spec = this.record(value, site, ['when', 'program'])
        if (!spec) return
        const when = this.names(spec.when, [...site, 'when'])
        for (const [position, key] of when.entries()) {
          if (!optional.includes(key))
            this.report(
              'undeclared-optional',
              [...site, 'when', position],
              `Service ${key} is absent from optional.`,
            )
        }
        const mask = presenceKey(when)
        if (masks.has(mask))
          this.report(
            'ambiguous-variant',
            [...site, 'when'],
            'Another variant already handles this presence set.',
          )
        masks.add(mask)
        variants.push({
          when,
          program: this.program(spec.program, [...site, 'program'], [...requires, ...when], provides),
        })
      })
    }
    const reactions: Record<string, Reaction> = Object.create(null)
    if (hasOwn(raw, 'reactions')) {
      const events = this.record(raw.reactions, [...path, 'reactions'])
      for (const [event, value] of Object.entries(events ?? {})) {
        const site = [...path, 'reactions', event]
        this.name(event, site)
        if (typeof value === 'string') {
          const component = this.name(value, site)
          if (component !== undefined) reactions[event] = component
          continue
        }
        const handler = this.record(value, site, ['cases'])
        if (!handler) continue
        const cases = this.record(handler.cases, [...site, 'cases'])
        const targets: Record<string, string> = Object.create(null)
        for (const [payload, rawTarget] of Object.entries(cases ?? {})) {
          const caseSite = [...site, 'cases', payload]
          this.name(payload, caseSite)
          const target = this.name(rawTarget, caseSite)
          if (target !== undefined) targets[payload] = target
        }
        reactions[event] = { cases: targets }
      }
    }
    return { requires, provides, program, optional, variants, reactions }
  }

  parse(input: unknown): void {
    const root = this.record(input, [], ['components'])
    if (!root) return
    const components = this.record(root.components, ['components'])
    if (!components) return
    for (const [name, value] of Object.entries(components)) {
      const path = ['components', name]
      if (this.name(name, path) === undefined) continue
      const component = this.component(value, path)
      if (component) this.components.set(name, component)
    }
    const rank = rankPlan(this.components, (code, path, message) => this.report(code, path, message))
    this.ranks = rank.ranks
    this.children = rank.children
  }
}

export function validate(input: unknown): Admission {
  const admission = new Admission()
  try {
    admission.parse(input)
  } catch {
    admission.report('unreadable-data', [], 'Unable to read the declaration as plain finite data.')
  }
  return admission
}
