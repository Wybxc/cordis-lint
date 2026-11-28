import { Admission } from '../model/admission/validate.js'
import type { ComponentDeclaration, Reaction } from '../model/component.js'
import { definePlan, PlanRejected, type Plan } from '../model/plan.js'
import type { JsonValue } from '../model/program.js'
import {
  assertAdmitted,
  authoringSettings,
  prepareElaboration,
  registeredNames,
  renderProgram,
  requireRenderer,
  type PlanConfig,
  type RenderDefinition,
} from './record.js'
import type { ScopedRenderContext } from './scoped.js'
import type { RenderContribution, ServiceCapability, ServiceMenu, ServiceName } from './service.js'

export { createScopedComponentAuthoring } from './scoped.js'
export type {
  AuthoredScopedComponent,
  ScopedComponentAuthoring,
  ScopedRenderContext,
  ScopedRenderDeclaration,
} from './scoped.js'

export { defineRenderService } from './service.js'
export type {
  RenderContribution,
  Service,
  ServiceCapability,
  ServiceMenu,
  ServiceOperations,
} from './service.js'

export interface RenderContext<
  Menu extends ServiceMenu,
  Required extends ServiceName<Menu>,
  Optional extends ServiceName<Menu>,
  Provided extends ServiceName<Menu>,
> extends ScopedRenderContext<Menu, Required, Provided> {
  optional<Key extends Optional>(key: Key): ServiceCapability<Menu[Key]> | undefined
  acquire(
    key: Required | Optional | Provided,
    driver: string,
    contribution: RenderContribution,
  ): undefined
}

export interface RenderDeclaration<
  Required extends string,
  Optional extends string,
  Provided extends string,
> {
  readonly requires?: readonly Required[]
  readonly optional?: readonly Optional[]
  readonly provides?: readonly Provided[]
  readonly reactions?: Readonly<Record<string, Reaction>>
}

declare const componentBrand: unique symbol

export interface AuthoredComponent<Config = JsonValue> {
  readonly [componentBrand]: (config: Config) => void
}

type AnyAuthoredComponent = AuthoredComponent<never>
type ComponentTable = Readonly<Record<string, AnyAuthoredComponent>>
export interface AuthoringLimits {
  /** Total render projections across the plan. Defaults to 4,096. */
  readonly maxProjections?: number
  /** Recorded instructions per render. Defaults to 2,048. */
  readonly maxInstructions?: number
}

/** The caller authorizes ordinary synchronous TypeScript code to run during elaboration. */
export interface AuthoringTrust {
  readonly trust: 'execute-render-callbacks'
}

export interface ComponentAuthoring<Menu extends ServiceMenu> {
  /** Registers an opaque component without calling its renderer. */
  defineComponent<
    const Required extends ServiceName<Menu> = never,
    const Optional extends ServiceName<Menu> = never,
    const Provided extends ServiceName<Menu> = never,
    Config = unknown,
  >(
    declaration: RenderDeclaration<Required, Optional, Provided>,
    render: (context: RenderContext<Menu, Required, Optional, Provided>, config: Config) => undefined,
  ): AuthoredComponent<Config>

  /** Records every presence projection against one immutable snapshot and admits the plan. */
  elaboratePlan<const Components extends ComponentTable>(
    input: {
      readonly components: Components
      readonly config: NoInfer<PlanConfig<Components, typeof componentBrand>>
    },
    trust: AuthoringTrust,
  ): Plan
}

interface Definition extends RenderDefinition {
  readonly optional: readonly string[]
  readonly reactions?: Readonly<Record<string, Reaction>>
}

function projection(keys: readonly string[], mask: number): string[] {
  return keys.filter((_, index) => Math.floor(mask / 2 ** index) % 2 === 1)
}

export function createComponentAuthoring<const Menu extends ServiceMenu>(
  menu: Menu,
  limits: AuthoringLimits = {},
): ComponentAuthoring<Menu> {
  const settings = authoringSettings(menu, limits)
  const definitions = new WeakMap<object, Definition>()
  const authoring: ComponentAuthoring<Menu> = {
    defineComponent(declaration, render) {
      const admission = new Admission()
      const raw = admission.record(declaration, [], ['requires', 'optional', 'provides', 'reactions'])
      if (!raw || admission.diagnostics.length) throw new PlanRejected(admission.diagnostics)
      const requires = registeredNames(raw.requires, ['requires'], settings, admission)
      const optional = registeredNames(raw.optional, ['optional'], settings, admission)
      const provides = registeredNames(raw.provides, ['provides'], settings, admission)
      for (const [index, key] of optional.entries()) {
        if (requires.includes(key) || provides.includes(key)) {
          admission.report(
            'optional-overlap',
            ['optional', index],
            'An optional service cannot also be required or provided.',
          )
        }
      }
      const reactions =
        raw.reactions === undefined
          ? undefined
          : admission.component('render', {
              requires: [],
              provides: [],
              program: [],
              reactions: raw.reactions,
            })?.reactions
      const renderer = requireRenderer(render, admission)
      assertAdmitted(admission)
      const token = Object.freeze(Object.create(null))
      definitions.set(token, { requires, optional, provides, reactions, render: renderer })
      return token
    },

    elaboratePlan(input, trust) {
      const count = ({ optional }: Definition) => 2 ** optional.length
      const { config, components } = prepareElaboration(input, trust, definitions, count, settings)
      const ir: Record<string, ComponentDeclaration> = Object.create(null)
      for (const [name, definition] of components) {
        const site = ['components', name]
        const render = (when: readonly string[], path: readonly (string | number)[]) =>
          renderProgram(definition, settings, config, path, {
            keys: definition.optional,
            present: new Set(when),
          })
        const program = render([], [...site, 'program'])
        const variants: NonNullable<ComponentDeclaration['variants']>[number][] = []
        for (let mask = 1; mask < count(definition); mask++) {
          const when = projection(definition.optional, mask)
          variants.push({ when, program: render(when, [...site, 'variants', mask - 1, 'program']) })
        }
        ir[name] = {
          requires: definition.requires,
          provides: definition.provides,
          program,
          ...(definition.optional.length ? { optional: definition.optional, variants } : {}),
          ...(definition.reactions ? { reactions: definition.reactions } : {}),
        }
      }
      return definePlan({ components: ir })
    },
  }
  return Object.freeze(authoring)
}
