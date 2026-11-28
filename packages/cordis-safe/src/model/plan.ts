import type { Component, PlanDeclaration, Reaction } from './component.js'
import type { Diagnostic } from './diagnostics.js'
import type { Instruction, PreparedReadInspection, ResourceAcquisitionSite } from './program.js'
import { validate } from './admission/validate.js'

declare const planBrand: unique symbol
export interface Plan {
  readonly [planBrand]: true
}

export interface TrackedFailureBlocker {
  readonly kind: 'optional-program' | 'providing-child' | 'declared-reaction' | 'host-acquisition'
  readonly component: string
  readonly path: Diagnostic['path']
}

export interface TrackedFailureCapabilities {
  /** The declaration fits the conservative controller profile. Run premises still apply. */
  readonly eligible: boolean
  /** No program or handler names another component as a child. */
  readonly rootOnly: boolean
  readonly noOptionalPrograms: boolean
  readonly noProvidingChildren: boolean
  /** The controller profile excludes declared reactions to enforce a startup-only input language. */
  readonly noReactions: boolean
  /** External orchestration in DynamicF addresses the root ledger. */
  readonly rootOrchestrationRequired: true
  readonly blockers: readonly TrackedFailureBlocker[]
}

export interface PlanDescription {
  readonly programBound: number
  readonly rankBound: number
  readonly ranks: readonly { readonly component: string; readonly rank: number }[]
  readonly noOptionalChildren: boolean
  readonly noProvidingChildren: boolean
  readonly trackedFailure: TrackedFailureCapabilities
  readonly preparedReads: readonly PreparedReadInspection[]
  readonly resourceAcquisitions: readonly ResourceAcquisitionSite[]
}

interface PreparedPlan {
  readonly components: Readonly<Record<string, Component>>
  readonly description: PlanDescription
  readonly spawnPaths: WeakMap<Instruction, Diagnostic['path']>
}

const admitted = new WeakMap<Plan, PreparedPlan>()

export class PlanRejected extends Error {
  constructor(readonly diagnostics: readonly Diagnostic[]) {
    super(diagnostics.map(({ path, message }) => `${JSON.stringify(path)} ${message}`).join('\n'))
    this.name = 'PlanRejected'
  }
}

function freezeComponent(component: Component): Component {
  const program = (items: Component['program']) =>
    Object.freeze(items.map((item) => Object.freeze(item)))
  const reactions = Object.create(null) as Record<string, Reaction>
  for (const [event, reaction] of Object.entries(component.reactions ?? {})) {
    reactions[event] =
      typeof reaction === 'string' ? reaction : Object.freeze({ cases: Object.freeze(reaction.cases) })
  }
  return Object.freeze({
    requires: Object.freeze([...component.requires]),
    provides: Object.freeze([...component.provides]),
    program: program(component.program),
    optional: Object.freeze([...(component.optional ?? [])]),
    variants: Object.freeze(
      (component.variants ?? []).map((variant) =>
        Object.freeze({
          when: Object.freeze([...variant.when]),
          program: program(variant.program),
        }),
      ),
    ),
    reactions: Object.freeze(reactions),
  })
}

function trackedFailureCapabilities(
  components: ReadonlyMap<string, Component>,
  children: ReadonlySet<string>,
  acquisitions: readonly { component: string; path: Diagnostic['path'] }[],
): TrackedFailureCapabilities {
  const blockers: TrackedFailureBlocker[] = []
  const block = (kind: TrackedFailureBlocker['kind'], component: string, field: keyof Component) => {
    const path = Object.freeze(['components', component, field])
    blockers.push(Object.freeze({ kind, component, path }))
  }

  for (const [name, component] of components) {
    if (component.optional?.length) block('optional-program', name, 'optional')
    if (component.variants?.length) block('optional-program', name, 'variants')
    if (children.has(name) && component.provides.length) block('providing-child', name, 'provides')
    if (Object.keys(component.reactions ?? {}).length) block('declared-reaction', name, 'reactions')
  }

  for (const { component, path } of acquisitions) {
    blockers.push(
      Object.freeze({ kind: 'host-acquisition', component, path: Object.freeze([...path]) }),
    )
  }

  return Object.freeze({
    eligible: blockers.length === 0,
    rootOnly: children.size === 0,
    noOptionalPrograms: !blockers.some(({ kind }) => kind === 'optional-program'),
    noProvidingChildren: !blockers.some(({ kind }) => kind === 'providing-child'),
    noReactions: !blockers.some(({ kind }) => kind === 'declared-reaction'),
    rootOrchestrationRequired: true,
    blockers: Object.freeze(blockers),
  })
}

export function checkPlan(input: unknown): readonly Diagnostic[] {
  return validate(input).diagnostics
}

export function definePlan(input: PlanDeclaration): Plan {
  const admission = validate(input)
  if (admission.diagnostics.length > 0) throw new PlanRejected(admission.diagnostics)
  const plan = Object.freeze(Object.create(null)) as Plan
  const ranks = [...admission.ranks].map(([component, rank]) => Object.freeze({ component, rank }))
  const children = [...admission.children].map((child) => admission.components.get(child)!)
  const trackedFailure = trackedFailureCapabilities(
    admission.components,
    admission.children,
    admission.hostAcquisitions,
  )
  const description: PlanDescription = Object.freeze({
    programBound: admission.programBound,
    rankBound: ranks.reduce((bound, item) => Math.max(bound, item.rank), 0),
    ranks: Object.freeze(ranks),
    noOptionalChildren: children.every((child) => !child.optional?.length),
    noProvidingChildren: trackedFailure.noProvidingChildren,
    trackedFailure,
    preparedReads: Object.freeze(
      admission.preparedReads.map((read) =>
        Object.freeze({ ...read, path: Object.freeze([...read.path]) }),
      ),
    ),
    resourceAcquisitions: Object.freeze(
      admission.hostAcquisitions
        .filter(({ reachable }) => reachable)
        .map(({ component, driver, path }) =>
          Object.freeze({ component, driver, path: Object.freeze([...path]) }),
        ),
    ),
  })
  const components = Object.create(null) as Record<string, Component>
  for (const [name, component] of admission.components) components[name] = freezeComponent(component)
  admitted.set(plan, {
    components: Object.freeze(components),
    description,
    spawnPaths: admission.spawnPaths,
  })
  return plan
}

function preparedPlan(plan: Plan): PreparedPlan {
  const prepared = admitted.get(plan)
  if (!prepared) throw new TypeError('Expected a plan created by definePlan.')
  return prepared
}

export function describePlan(plan: Plan): PlanDescription {
  return preparedPlan(plan).description
}

export function spawnSourcePath(
  plan: Plan,
  instruction: Extract<Instruction, { op: 'spawn' }>,
): Diagnostic['path'] {
  return preparedPlan(plan).spawnPaths.get(instruction)!
}

/** Returns the immutable runtime components after admission and prepared-read lowering. */
export function componentsOf(plan: Plan): Readonly<Record<string, Component>> {
  return preparedPlan(plan).components
}
