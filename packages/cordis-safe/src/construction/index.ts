import { types } from 'node:util'
import { Admission } from '../model/admission/validate.js'
import type { ComponentDeclaration, Reaction } from '../model/component.js'
import type { Diagnostic } from '../model/diagnostics.js'
import { definePlan, PlanRejected, type Plan } from '../model/plan.js'
import type { Instruction, JsonObject, JsonValue } from '../model/program.js'
import {
  serviceDefinition,
  type RenderContribution,
  type ServiceCapability,
  type ServiceMenu,
  type ServiceOperations,
} from './service.js'

export { defineService } from './service.js'
export type {
  RenderContribution,
  Service,
  ServiceCapability,
  ServiceMenu,
  ServiceOperations,
} from './service.js'

type ServiceName<Menu extends ServiceMenu> = Extract<keyof Menu, string>
type Path = Diagnostic['path']

export interface RenderContext<
  Menu extends ServiceMenu,
  Required extends ServiceName<Menu>,
  Optional extends ServiceName<Menu>,
  Provided extends ServiceName<Menu>,
> {
  use<Key extends Required | Provided>(key: Key): ServiceCapability<Menu[Key]>
  optional<Key extends Optional>(key: Key): ServiceCapability<Menu[Key]> | undefined
  provide(key: Provided, initial?: JsonObject): undefined
  acquire(
    key: Required | Optional | Provided,
    driver: string,
    contribution: RenderContribution,
  ): undefined
  spawn(component: string): undefined
  fail(): undefined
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

export interface AuthoredComponent<Config extends JsonValue = JsonValue> {
  readonly [componentBrand]: (config: Config) => void
}

type AnyAuthoredComponent = AuthoredComponent<never>
type ComponentTable = Readonly<Record<string, AnyAuthoredComponent>>
type ConfigFunction<Component> = Component extends AnyAuthoredComponent
  ? Component[typeof componentBrand]
  : never
type PlanConfig<Components extends ComponentTable> = [keyof Components] extends [never]
  ? JsonValue
  : ConfigFunction<Components[keyof Components]> extends (config: infer Config) => void
    ? Config
    : never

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
    Config extends JsonValue = JsonValue,
  >(
    declaration: RenderDeclaration<Required, Optional, Provided>,
    render: (context: RenderContext<Menu, Required, Optional, Provided>, config: Config) => undefined,
  ): AuthoredComponent<Config>

  /** Records every presence projection against one immutable snapshot and admits the plan. */
  elaboratePlan<const Components extends ComponentTable>(
    input: { readonly components: Components; readonly config: NoInfer<PlanConfig<Components>> },
    trust: AuthoringTrust,
  ): Plan
}

interface Definition {
  readonly requires: readonly string[]
  readonly optional: readonly string[]
  readonly provides: readonly string[]
  readonly reactions?: Readonly<Record<string, Reaction>>
  readonly render: (context: unknown, config: JsonValue) => unknown
}

function assertAdmitted(admission: Admission): void {
  if (admission.diagnostics.length) throw new PlanRejected(admission.diagnostics)
}

function readLimit(value: unknown, fallback: number, name: string): number {
  if (value === undefined) return fallback
  if (typeof value === 'number' && Number.isSafeInteger(value) && value > 0) return value
  throw new TypeError(`Expected a positive safe integer for ${name}.`)
}

function projection(keys: readonly string[], mask: number): string[] {
  return keys.filter((_, index) => Math.floor(mask / 2 ** index) % 2 === 1)
}

function renderProgram(
  definition: Definition,
  menu: ReadonlyMap<string, ServiceOperations>,
  config: JsonValue,
  present: ReadonlySet<string>,
  path: Path,
  maxInstructions: number,
): readonly Instruction[] {
  const program: Instruction[] = []
  const capabilities = new Map<string, object>()
  let active = true
  let failed = false
  let rejected: Error | undefined

  function requireActive(): void {
    if (!active) throw new TypeError('Component render context is closed.')
    if (rejected) throw rejected
  }

  function reject(code: string, site: Path, message: string): never {
    rejected = new PlanRejected([{ code, path: site, message }])
    throw rejected
  }

  function requireEffect(): Path {
    requireActive()
    const site = [...path, program.length]
    if (failed) reject('unreachable', site, 'An instruction cannot follow explicit failure.')
    if (program.length >= maxInstructions) {
      reject('shape', site, `A render may record at most ${maxInstructions} instructions.`)
    }
    return site
  }

  function record(item: unknown, site: Path, admission = new Admission()): undefined {
    const instruction = admission.instruction(item, site)
    if (admission.diagnostics.length) {
      rejected = new PlanRejected(admission.diagnostics)
      throw rejected
    }
    // Only the construction recorders above supply instruction tags.
    program.push(Object.freeze(instruction as Instruction))
    return undefined
  }

  function contribute(
    op: 'put' | 'acquire',
    key: string,
    contribution: unknown,
    site: Path,
    driver?: string,
  ): undefined {
    const admission = new Admission()
    const data = admission.record(contribution, site, ['slot', 'value', 'priority'])
    const instruction = op === 'put' ? { ...data, op, key } : { ...data, op, key, driver }
    return record(instruction, site, admission)
  }

  function capability(key: string): object {
    const existing = capabilities.get(key)
    if (existing) return existing
    const methods: Record<string, (...args: never[]) => undefined> = Object.create(null)
    for (const [method, map] of Object.entries(menu.get(key)!)) {
      methods[method] = (...args) => {
        requireEffect()
        const value = map(...args)
        // Recheck because a trusted mapper can call another captured capability.
        return contribute('put', key, value, requireEffect())
      }
    }
    Object.freeze(methods)
    capabilities.set(key, methods)
    return methods
  }

  const common = new Set([...definition.requires, ...definition.provides])
  const optional = new Set(definition.optional)
  const provides = new Set(definition.provides)
  const context = Object.freeze({
    use(key: string): object {
      requireActive()
      if (!common.has(key))
        reject('undeclared-access', path, 'Service is not declared as required or provided.')
      return capability(key)
    },
    optional(key: string): object | undefined {
      requireActive()
      if (!optional.has(key)) reject('undeclared-access', path, 'Service is not declared as optional.')
      if (present.has(key)) return capability(key)
    },
    provide(key: string, initial?: JsonObject): undefined {
      const site = requireEffect()
      if (!provides.has(key))
        reject('undeclared-provision', site, 'Service is not declared as provided.')
      return record(
        initial === undefined ? { op: 'provide', key } : { op: 'provide', key, initial },
        site,
      )
    },
    acquire(key: string, driver: string, contribution: RenderContribution): undefined {
      const site = requireEffect()
      if (!common.has(key) && !present.has(key))
        reject('undeclared-access', site, 'Service is absent in this render.')
      return contribute('acquire', key, contribution, site, driver)
    },
    spawn(component: string): undefined {
      return record({ op: 'spawn', component }, requireEffect())
    },
    fail(): undefined {
      const result = record({ op: 'fail' }, requireEffect())
      failed = true
      return result
    },
  })

  try {
    const render = definition.render
    const result = render(context, config)
    if (rejected) throw rejected
    if (result !== undefined)
      throw new TypeError('A component render must complete synchronously with no return value.')
    return Object.freeze(program)
  } finally {
    active = false
  }
}

export function createComponentAuthoring<const Menu extends ServiceMenu>(
  menu: Menu,
  limits: AuthoringLimits = {},
): ComponentAuthoring<Menu> {
  const admission = new Admission()
  const registered = new Map<string, ServiceOperations>()
  for (const [key, token] of Object.entries(admission.record(menu, ['menu']) ?? {})) {
    const definition = serviceDefinition(token)
    if (definition?.name === key) registered.set(key, definition.operations)
    else
      admission.report('shape', ['menu', key], 'Expected a service with this name from defineService.')
  }
  const options = admission.record(limits, ['limits'], ['maxProjections', 'maxInstructions'])
  assertAdmitted(admission)
  const maxProjections = readLimit(options?.maxProjections, 4096, 'maxProjections')
  const maxInstructions = readLimit(options?.maxInstructions, 2048, 'maxInstructions')
  const definitions = new WeakMap<AnyAuthoredComponent, Definition>()

  const authoring: ComponentAuthoring<Menu> = {
    defineComponent(declaration, render) {
      const admission = new Admission()
      const raw = admission.record(declaration, [], ['requires', 'optional', 'provides', 'reactions'])
      if (!raw || admission.diagnostics.length) throw new PlanRejected(admission.diagnostics)
      const names = (field: 'requires' | 'optional' | 'provides') => {
        const names = raw[field] === undefined ? [] : admission.names(raw[field], [field])
        for (const [index, key] of names.entries()) {
          if (!registered.has(key)) {
            admission.report('shape', [field, index], `Unknown service ${JSON.stringify(key)}.`)
          }
        }
        return Object.freeze(names)
      }
      const requires = names('requires')
      const optional = names('optional')
      const provides = names('provides')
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
      if (
        typeof render !== 'function' ||
        types.isProxy(render) ||
        types.isAsyncFunction(render) ||
        types.isGeneratorFunction(render)
      ) {
        admission.report('shape', ['render'], 'Expected a synchronous component render callback.')
      }
      assertAdmitted(admission)
      const token = Object.freeze(Object.create(null))
      definitions.set(token, {
        requires,
        optional,
        provides,
        reactions,
        render: render as Definition['render'],
      })
      return token
    },

    elaboratePlan(input, trust) {
      const admission = new Admission()
      const permission = admission.record(trust, [], ['trust'])
      if (permission?.trust !== 'execute-render-callbacks') {
        admission.report(
          'shape',
          ['trust'],
          'Explicit trust is required to execute component render callbacks.',
        )
      }
      assertAdmitted(admission)

      const raw = admission.record(input, [], ['components', 'config'])
      const table = admission.record(raw?.components, ['components'])
      const config = admission.json(raw?.config, ['config'])
      const components = new Map<string, Definition>()
      let remaining = maxProjections
      for (const [name, token] of Object.entries(table ?? {})) {
        const site = ['components', name]
        admission.name(name, site)
        const definition = definitions.get(token as AnyAuthoredComponent)
        if (!definition) {
          admission.report('shape', site, 'Expected a component from this authoring instance.')
          continue
        }
        const count = 2 ** definition.optional.length
        if (count > remaining) {
          admission.report(
            'shape',
            site,
            `The plan exceeds its budget of ${maxProjections} render projections.`,
          )
        } else {
          remaining -= count
        }
        components.set(name, definition)
      }
      if (config === undefined || admission.diagnostics.length) {
        throw new PlanRejected(admission.diagnostics)
      }

      const ir: Record<string, ComponentDeclaration> = Object.create(null)
      for (const [name, definition] of components) {
        const site = ['components', name]
        const render = (when: readonly string[], path: Path) =>
          renderProgram(definition, registered, config, new Set(when), path, maxInstructions)
        const program = render([], [...site, 'program'])
        const variants: NonNullable<ComponentDeclaration['variants']>[number][] = []
        const count = 2 ** definition.optional.length
        for (let mask = 1; mask < count; mask++) {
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
