import { Admission } from '../model/admission/validate.js'
import { PlanRejected } from '../model/plan.js'
import type { JsonObject, JsonValue } from '../model/program.js'
import {
  defineScopedPlan,
  type ScopedComponentDeclaration,
  type ScopedDependency,
  type ScopedPlan,
} from '../model/scoped.js'
import type { AuthoringLimits, AuthoringTrust } from './index.js'
import {
  assertAdmitted,
  authoringSettings,
  checkRegistered,
  prepareElaboration,
  registeredNames,
  renderProgram,
  requireRenderer,
  type PlanConfig,
  type RenderDefinition,
} from './record.js'
import type { ServiceCapability, ServiceMenu, ServiceName } from './service.js'

export interface ScopedRenderContext<
  Menu extends ServiceMenu,
  Required extends ServiceName<Menu>,
  Provided extends ServiceName<Menu>,
> {
  use<Key extends Required | Provided>(key: Key): ServiceCapability<Menu[Key]>
  provide(key: Provided, initial?: JsonObject): undefined
  spawn(component: string): undefined
  fail(): undefined
}

export interface ScopedRenderDeclaration<
  Required extends string,
  Private extends string,
  Exports extends Readonly<Record<string, number>>,
> {
  readonly requires?: readonly (ScopedDependency & { readonly key: Required })[]
  readonly private?: readonly Private[]
  readonly exports?: Exports
  readonly reactions?: Readonly<Record<string, string>>
}

declare const scopedComponentBrand: unique symbol

export interface AuthoredScopedComponent<Config = JsonValue> {
  readonly [scopedComponentBrand]: (config: Config) => void
}

type ComponentTable = Readonly<Record<string, AuthoredScopedComponent<never>>>

export interface ScopedComponentAuthoring<Menu extends ServiceMenu> {
  /** Registers an opaque scoped component without calling its renderer. */
  defineComponent<
    const Required extends ServiceName<Menu> = never,
    const Private extends ServiceName<Menu> = never,
    const Exports extends Readonly<Record<string, number>> = {},
    Config = unknown,
  >(
    declaration: ScopedRenderDeclaration<Required, Private, Exports> & {
      readonly exports?: Exports & Readonly<Record<Exclude<keyof Exports, ServiceName<Menu>>, never>>
    },
    render: (
      context: ScopedRenderContext<Menu, Required, Private | Extract<keyof Exports, ServiceName<Menu>>>,
      config: Config,
    ) => undefined,
  ): AuthoredScopedComponent<Config>

  /** Runs one bounded render per component and admits the scoped declaration. */
  elaboratePlan<const Components extends ComponentTable>(
    input: {
      readonly roots: readonly string[]
      readonly components: Components
      readonly config: NoInfer<PlanConfig<Components, typeof scopedComponentBrand>>
    },
    trust: AuthoringTrust,
  ): ScopedPlan
}

interface ScopedDefinition extends RenderDefinition {
  readonly dependencies: readonly ScopedDependency[]
  readonly private: readonly string[]
  readonly exports: Readonly<Record<string, number>>
  readonly reactions?: Readonly<Record<string, string>>
}

function readDependencies(
  raw: unknown,
  admission: Admission,
  settings: ReturnType<typeof authoringSettings>,
): readonly ScopedDependency[] {
  const dependencies = new Map<string, ScopedDependency>()
  const entries = raw === undefined ? [] : (admission.array(raw, ['requires']) ?? [])
  for (const [index, item] of entries.entries()) {
    const path = ['requires', index]
    const dependency = admission.record(item, path, ['kind', 'key'])
    if (!dependency) continue
    const { kind } = dependency
    const key = admission.name(dependency.key, [...path, 'key'])
    if (kind !== 'local' && kind !== 'global') {
      admission.report('scoped-dependency', [...path, 'kind'], 'Expected local or global.')
      continue
    }
    if (key === undefined) continue
    checkRegistered(key, [...path, 'key'], settings, admission)
    if (dependencies.has(key)) {
      admission.report(
        'duplicate-name',
        [...path, 'key'],
        `Duplicate dependency ${JSON.stringify(key)}.`,
      )
      continue
    }
    dependencies.set(key, Object.freeze({ kind, key }))
  }
  return Object.freeze([...dependencies.values()])
}

function readExports(
  raw: unknown,
  privateKeys: readonly string[],
  admission: Admission,
  settings: ReturnType<typeof authoringSettings>,
): Readonly<Record<string, number>> {
  const exports = Object.create(null) as Record<string, number>
  if (raw === undefined) return Object.freeze(exports)
  for (const [key, priority] of Object.entries(admission.record(raw, ['exports']) ?? {})) {
    const path = ['exports', key]
    if (admission.name(key, path) === undefined) continue
    checkRegistered(key, path, settings, admission)
    if (privateKeys.includes(key)) {
      admission.report(
        'duplicate-name',
        path,
        `A private key cannot also be exported: ${JSON.stringify(key)}.`,
      )
      continue
    }
    if (typeof priority !== 'number' || !Number.isSafeInteger(priority) || priority < 0) {
      admission.report('priority', path, 'Expected a nonnegative safe integer export priority.')
      continue
    }
    exports[key] = priority === 0 ? 0 : priority
  }
  return Object.freeze(exports)
}

function readReactions(raw: unknown, admission: Admission): ScopedDefinition['reactions'] {
  if (raw === undefined) return
  const reactions = Object.create(null) as Record<string, string>
  for (const [event, target] of Object.entries(admission.record(raw, ['reactions']) ?? {})) {
    const path = ['reactions', event]
    if (admission.name(event, path) === undefined) continue
    const name = admission.name(target, path)
    if (name !== undefined) reactions[event] = name
  }
  return Object.freeze(reactions)
}

export function createScopedComponentAuthoring<const Menu extends ServiceMenu>(
  menu: Menu,
  limits: AuthoringLimits = {},
): ScopedComponentAuthoring<Menu> {
  const settings = authoringSettings(menu, limits)
  const definitions = new WeakMap<object, ScopedDefinition>()
  const authoring: ScopedComponentAuthoring<Menu> = {
    defineComponent(declaration, render) {
      const admission = new Admission()
      const raw = admission.record(declaration, [], ['requires', 'private', 'exports', 'reactions'])
      if (!raw || admission.diagnostics.length) throw new PlanRejected(admission.diagnostics)
      const dependencies = readDependencies(raw.requires, admission, settings)
      const privateKeys = registeredNames(raw.private, ['private'], settings, admission)
      const exports = readExports(raw.exports, privateKeys, admission, settings)
      const reactions = readReactions(raw.reactions, admission)
      const renderer = requireRenderer(render, admission)
      assertAdmitted(admission)
      const token = Object.freeze(Object.create(null))
      definitions.set(token, {
        requires: dependencies.map(({ key }) => key),
        provides: [...privateKeys, ...Object.keys(exports)],
        private: privateKeys,
        dependencies,
        exports,
        reactions,
        render: renderer,
      })
      return token
    },

    elaboratePlan(input, trust) {
      const { config, components, roots } = prepareElaboration(
        input,
        trust,
        definitions,
        () => 1,
        settings,
        true,
      )
      const ir: Record<string, ScopedComponentDeclaration> = Object.create(null)
      for (const [name, definition] of components) {
        ir[name] = {
          requires: definition.dependencies,
          private: definition.private,
          exports: definition.exports,
          program: renderProgram(definition, settings, config, ['components', name, 'program']),
          ...(definition.reactions ? { reactions: definition.reactions } : {}),
        }
      }
      return defineScopedPlan({ roots, components: ir })
    },
  }
  return Object.freeze(authoring)
}
