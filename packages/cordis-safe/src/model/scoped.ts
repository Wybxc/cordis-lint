import { rankPlan, type SpawnSite } from './admission/ranking.js'
import { Admission } from './admission/validate.js'
import type { Component } from './component.js'
import type { Diagnostic } from './diagnostics.js'
import { PlanRejected } from './plan.js'
import type { Instruction } from './program.js'

type Path = Diagnostic['path']

export type ScopedInstruction = Exclude<Instruction, { op: 'acquire' }>

export interface ScopedDependency {
  readonly kind: 'local' | 'global'
  readonly key: string
}

export interface ScopedComponentDeclaration {
  readonly requires: readonly ScopedDependency[]
  readonly private: readonly string[]
  readonly exports: Readonly<Record<string, number>>
  readonly program: readonly ScopedInstruction[]
  readonly reactions?: Readonly<Record<string, string>>
}

export interface ScopedPlanDeclaration {
  readonly roots: readonly string[]
  readonly components: Readonly<Record<string, ScopedComponentDeclaration>>
}

interface ScopedRanking {
  readonly rankBound: number
  readonly ranks: readonly { readonly component: string; readonly rank: number }[]
}

export type ScopedLiveness =
  | ({ readonly eligible: true } & ScopedRanking)
  | { readonly eligible: false; readonly diagnostics: readonly Diagnostic[] }

export interface ScopedStartupSpawnBlocker {
  readonly component: string
  readonly target: string
  readonly path: Path
}

export interface ScopedControlConfluence {
  /** Checks declaration premises. The theorem also requires suitable runs and endpoints. */
  readonly eligible: boolean
  readonly startupSpawnBlockers: readonly ScopedStartupSpawnBlocker[]
}

export interface ScopedGlobalChildBlocker {
  readonly component: string
  readonly target: string
  readonly path: Path
  readonly dependencies: readonly string[]
}

export interface ScopedSpawnConfluence {
  /** Checks declaration premises. The theorem also requires a service algebra and suitable runs. */
  readonly declarationEligible: boolean
  readonly globalChildBlockers: readonly ScopedGlobalChildBlocker[]
}

export interface ScopedPlanDescription extends ScopedRanking {
  readonly roots: readonly string[]
  readonly programBound: number
  /** Checks the name-level rank premise of ScopedTerm, separately from admission. */
  readonly liveness: ScopedLiveness
  readonly controlConfluence: ScopedControlConfluence
  readonly spawnConfluence: ScopedSpawnConfluence
}

interface PreparedScopedPlan {
  readonly declaration: ScopedPlanDeclaration
  readonly description: ScopedPlanDescription
}

declare const scopedPlanBrand: unique symbol

export interface ScopedPlan {
  readonly [scopedPlanBrand]: true
}

const admitted = new WeakMap<ScopedPlan, PreparedScopedPlan>()

function dependencies(admission: Admission, input: unknown, path: Path): readonly ScopedDependency[] {
  const result: ScopedDependency[] = []
  const names = new Set<string>()
  for (const [index, value] of (admission.array(input, path) ?? []).entries()) {
    const site = [...path, index]
    const item = admission.record(value, site, ['kind', 'key'])
    if (!item) continue
    const { kind } = item
    const key = admission.name(item.key, [...site, 'key'])
    if (kind !== 'local' && kind !== 'global') {
      admission.report('scoped-dependency', [...site, 'kind'], 'Expected local or global.')
      continue
    }
    if (key === undefined) continue
    if (names.has(key)) {
      admission.report(
        'duplicate-name',
        [...site, 'key'],
        `Duplicate dependency ${JSON.stringify(key)}.`,
      )
      continue
    }
    names.add(key)
    result.push(Object.freeze({ kind, key }))
  }
  return Object.freeze(result)
}

function parseComponent(
  admission: Admission,
  name: string,
  input: unknown,
  spawns: SpawnSite[],
): ScopedComponentDeclaration | undefined {
  const path = ['components', name]
  const item = admission.record(input, path, ['requires', 'private', 'exports', 'program', 'reactions'])
  if (!item) return
  const requires = dependencies(admission, item.requires, [...path, 'requires'])
  const privateKeys = admission.names(item.private, [...path, 'private'])
  const exports = Object.create(null) as Record<string, number>
  for (const [key, priority] of Object.entries(
    admission.record(item.exports, [...path, 'exports']) ?? {},
  )) {
    const site = [...path, 'exports', key]
    if (admission.name(key, site) === undefined) continue
    if (privateKeys.includes(key)) {
      admission.report(
        'duplicate-name',
        site,
        `A private key cannot also be exported: ${JSON.stringify(key)}.`,
      )
      continue
    }
    if (typeof priority !== 'number' || !Number.isSafeInteger(priority) || priority < 0) {
      admission.report('priority', site, 'Expected a nonnegative safe integer export priority.')
      continue
    }
    exports[key] = priority === 0 ? 0 : priority
  }
  const reactions = Object.create(null) as Record<string, string>
  if (Object.hasOwn(item, 'reactions')) {
    const declared = admission.record(item.reactions, [...path, 'reactions'])
    for (const [event, target] of Object.entries(declared ?? {})) {
      const site = [...path, 'reactions', event]
      if (admission.name(event, site) === undefined) continue
      const child = admission.name(target, site)
      if (child !== undefined) reactions[event] = child
    }
  }
  const program = admission.program(
    item.program,
    [...path, 'program'],
    requires.map(({ key }) => key),
    [...privateKeys, ...Object.keys(exports)],
    { component: name, world: new Map(), spawns, scoped: true },
  )
  return Object.freeze({
    requires,
    private: Object.freeze(privateKeys),
    exports: Object.freeze(exports),
    program: Object.freeze(
      program.map((instruction) => Object.freeze(instruction)) as ScopedInstruction[],
    ),
    reactions: Object.freeze(reactions),
  })
}

function checkAncestries(
  admission: Admission,
  components: Readonly<Record<string, ScopedComponentDeclaration>>,
  roots: readonly string[],
  spawns: ReadonlyMap<string, readonly SpawnSite[]>,
  ranks: ReadonlyMap<string, number>,
): void {
  const declaredRoots = new Set(roots)
  const available = new Map(roots.map((root) => [root, new Set<string>()]))
  const order = [...ranks].sort(([, a], [, b]) => a - b)
  for (const [name] of order) {
    const privateAncestors = available.get(name)
    if (!privateAncestors) continue
    const component = components[name]
    for (const [index, { kind, key }] of component.requires.entries()) {
      if (kind === 'local' && !privateAncestors.has(key)) {
        const message = declaredRoots.has(name)
          ? `Root ${JSON.stringify(name)} cannot require the private key ${JSON.stringify(key)}.`
          : `Some ancestry of ${JSON.stringify(name)} has no private provider for ${JSON.stringify(key)}.`
        admission.report(
          'scoped-local-provider',
          ['components', name, 'requires', index, 'key'],
          message,
        )
      }
    }

    // A key is guaranteed at a target only if it is present along every reachable incoming path.
    const outgoing = new Set([...privateAncestors, ...component.private])
    const children = [
      ...(spawns.get(name) ?? []).map(({ target }) => target),
      ...Object.values(component.reactions ?? {}),
    ]
    for (const child of children) {
      const prior = available.get(child)
      if (!prior) available.set(child, new Set(outgoing))
      else
        for (const key of prior) {
          if (!outgoing.has(key)) prior.delete(key)
        }
    }
  }
}

function scopedRanks(
  components: Readonly<Record<string, ScopedComponentDeclaration>>,
  spawns: ReadonlyMap<string, readonly SpawnSite[]>,
  mode: 'admission' | 'liveness',
  report: (code: string, path: Path, message: string) => void,
): ReadonlyMap<string, number> {
  const projected = new Map<string, Component>()
  const sourceIndices = new Map<string, readonly number[]>()
  for (const [name, component] of Object.entries(components)) {
    const positions = component.requires.flatMap(({ kind }, index) =>
      mode === 'liveness' || kind === 'global' ? [index] : [],
    )
    const exports = Object.keys(component.exports)
    sourceIndices.set(name, positions)
    projected.set(name, {
      requires: positions.map((index) => component.requires[index].key),
      provides: mode === 'liveness' ? [...component.private, ...exports] : exports,
      program: component.program,
      reactions: component.reactions,
    })
  }
  const { ranks } = rankPlan(projected, spawns, (code, path, message) => {
    const [, name, field, index] = path
    const sourceIndex =
      typeof name === 'string' && field === 'requires' && typeof index === 'number'
        ? sourceIndices.get(name)?.[index]
        : undefined
    const site = sourceIndex === undefined ? path : [...path.slice(0, 3), sourceIndex, 'key']
    report(code, site, message)
  })
  return ranks
}

function describeRanks(table: ReadonlyMap<string, number>): ScopedRanking {
  const ranks = [...table]
    .sort(([, a], [, b]) => a - b)
    .map(([component, rank]) => Object.freeze({ component, rank }))
  return {
    rankBound: ranks.reduce((bound, item) => Math.max(bound, item.rank), 0),
    ranks: Object.freeze(ranks),
  }
}

function scopedLiveness(
  components: Readonly<Record<string, ScopedComponentDeclaration>>,
  spawns: ReadonlyMap<string, readonly SpawnSite[]>,
): ScopedLiveness {
  const diagnostics: Diagnostic[] = []
  const ranks = scopedRanks(components, spawns, 'liveness', (code, path, message) => {
    diagnostics.push(Object.freeze({ code, path: Object.freeze([...path]), message }))
  })
  return diagnostics.length
    ? Object.freeze({ eligible: false, diagnostics: Object.freeze(diagnostics) })
    : Object.freeze({ eligible: true, ...describeRanks(ranks) })
}

function scopedControlConfluence(
  liveness: ScopedLiveness,
  spawns: ReadonlyMap<string, readonly SpawnSite[]>,
): ScopedControlConfluence {
  const startupSpawnBlockers: ScopedStartupSpawnBlocker[] = []
  for (const [component, sites] of spawns) {
    for (const { target, path } of sites) {
      startupSpawnBlockers.push(Object.freeze({ component, target, path: Object.freeze([...path]) }))
    }
  }
  return Object.freeze({
    eligible: liveness.eligible && startupSpawnBlockers.length === 0,
    startupSpawnBlockers: Object.freeze(startupSpawnBlockers),
  })
}

function scopedSpawnConfluence(
  liveness: ScopedLiveness,
  components: Readonly<Record<string, ScopedComponentDeclaration>>,
  spawns: ReadonlyMap<string, readonly SpawnSite[]>,
): ScopedSpawnConfluence {
  const globalDependencies = new Map<string, readonly string[]>()
  for (const [name, component] of Object.entries(components)) {
    const names = component.requires.filter(({ kind }) => kind === 'global').map(({ key }) => key)
    if (names.length) globalDependencies.set(name, Object.freeze(names))
  }

  const globalChildBlockers: ScopedGlobalChildBlocker[] = []
  const check = (component: string, target: string, path: Path) => {
    const dependencies = globalDependencies.get(target)
    if (dependencies) {
      globalChildBlockers.push(
        Object.freeze({ component, target, path: Object.freeze([...path]), dependencies }),
      )
    }
  }
  for (const [name, component] of Object.entries(components)) {
    for (const { target, path } of spawns.get(name) ?? []) check(name, target, path)
    for (const [event, target] of Object.entries(component.reactions ?? {})) {
      check(name, target, ['components', name, 'reactions', event])
    }
  }
  return Object.freeze({
    declarationEligible: liveness.eligible && globalChildBlockers.length === 0,
    globalChildBlockers: Object.freeze(globalChildBlockers),
  })
}

function validateScoped(
  input: unknown,
  prepare: boolean,
): {
  diagnostics: readonly Diagnostic[]
  prepared?: PreparedScopedPlan
} {
  const admission = new Admission()
  try {
    const record = admission.record(input, [], ['roots', 'components'])
    if (!record) return { diagnostics: admission.diagnostics }
    const roots = admission.names(record.roots, ['roots'])
    const entries = admission.record(record.components, ['components'])
    if (!entries) return { diagnostics: admission.diagnostics }
    const components = Object.create(null) as Record<string, ScopedComponentDeclaration>
    const spawns = new Map<string, readonly SpawnSite[]>()
    for (const [name, value] of Object.entries(entries)) {
      if (admission.name(name, ['components', name]) === undefined) continue
      const sites: SpawnSite[] = []
      const component = parseComponent(admission, name, value, sites)
      if (component) {
        components[name] = component
        spawns.set(name, sites)
      }
    }
    if (admission.diagnostics.length) return { diagnostics: admission.diagnostics }
    for (const [index, name] of roots.entries()) {
      if (!Object.hasOwn(components, name)) {
        admission.report(
          'unknown-component',
          ['roots', index],
          `Unknown root component ${JSON.stringify(name)}.`,
        )
      }
    }
    if (admission.diagnostics.length) return { diagnostics: admission.diagnostics }
    const rankTable = scopedRanks(components, spawns, 'admission', (code, path, message) =>
      admission.report(code, path, message),
    )
    if (!admission.diagnostics.length) {
      checkAncestries(admission, components, roots, spawns, rankTable)
    }
    if (admission.diagnostics.length || !prepare) return { diagnostics: admission.diagnostics }

    const rootNames = Object.freeze(roots)
    const liveness = scopedLiveness(components, spawns)
    const description: ScopedPlanDescription = Object.freeze({
      roots: rootNames,
      programBound: admission.programBound,
      ...describeRanks(rankTable),
      liveness,
      controlConfluence: scopedControlConfluence(liveness, spawns),
      spawnConfluence: scopedSpawnConfluence(liveness, components, spawns),
    })
    return {
      diagnostics: admission.diagnostics,
      prepared: {
        declaration: Object.freeze({ roots: rootNames, components: Object.freeze(components) }),
        description,
      },
    }
  } catch {
    admission.report(
      'unreadable-data',
      [],
      'Unable to read the scoped declaration as plain finite data.',
    )
  }
  return { diagnostics: admission.diagnostics }
}

export function checkScopedPlan(input: unknown): readonly Diagnostic[] {
  return validateScoped(input, false).diagnostics
}

export function defineScopedPlan(input: ScopedPlanDeclaration): ScopedPlan {
  const { diagnostics, prepared } = validateScoped(input, true)
  if (!prepared) throw new PlanRejected(diagnostics)
  const plan = Object.freeze(Object.create(null)) as ScopedPlan
  admitted.set(plan, prepared)
  return plan
}

function preparedScopedPlan(plan: ScopedPlan): PreparedScopedPlan {
  const prepared = admitted.get(plan)
  if (!prepared) throw new TypeError('Expected a plan created by defineScopedPlan.')
  return prepared
}

export function describeScopedPlan(plan: ScopedPlan): ScopedPlanDescription {
  return preparedScopedPlan(plan).description
}

/** Returns the immutable scoped lifecycle IR retained by an admitted plan. */
export function scopedDeclarationOf(plan: ScopedPlan): ScopedPlanDeclaration {
  return preparedScopedPlan(plan).declaration
}

export function scopedComponentsOf(plan: ScopedPlan): ScopedPlanDeclaration['components'] {
  return preparedScopedPlan(plan).declaration.components
}

export function scopedRootsOf(plan: ScopedPlan): ScopedPlanDeclaration['roots'] {
  return preparedScopedPlan(plan).declaration.roots
}
