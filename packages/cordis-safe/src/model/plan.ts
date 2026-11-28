import type { Component, PlanDeclaration, Reaction } from './component.js'
import type { Diagnostic } from './diagnostics.js'
import { validate } from './admission/validate.js'

declare const planBrand: unique symbol
export interface Plan {
  readonly [planBrand]: true
}

export interface PlanDescription {
  readonly programBound: number
  readonly rankBound: number
  readonly ranks: readonly { readonly component: string; readonly rank: number }[]
  readonly noOptionalChildren: boolean
  readonly noProvidingChildren: boolean
}

interface PreparedPlan {
  readonly components: Readonly<Record<string, Component>>
  readonly description: PlanDescription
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

export function checkPlan(input: unknown): readonly Diagnostic[] {
  return validate(input).diagnostics
}

export function definePlan(input: PlanDeclaration): Plan {
  const admission = validate(input)
  if (admission.diagnostics.length > 0) throw new PlanRejected(admission.diagnostics)
  const plan = Object.freeze(Object.create(null)) as Plan
  const ranks = [...admission.ranks].map(([component, rank]) => Object.freeze({ component, rank }))
  const children = [...admission.children].map((child) => admission.components.get(child)!)
  const description: PlanDescription = Object.freeze({
    programBound: admission.programBound,
    rankBound: ranks.reduce((bound, item) => Math.max(bound, item.rank), 0),
    ranks: Object.freeze(ranks),
    noOptionalChildren: children.every((child) => !child.optional?.length),
    noProvidingChildren: children.every((child) => child.provides.length === 0),
  })
  const components = Object.create(null) as Record<string, Component>
  for (const [name, component] of admission.components) components[name] = freezeComponent(component)
  admitted.set(plan, { components: Object.freeze(components), description })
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

/** Returns the immutable declaration that was admitted by definePlan. */
export function componentsOf(plan: Plan): Readonly<Record<string, Component>> {
  return preparedPlan(plan).components
}
