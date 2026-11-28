import { types } from 'node:util'
import { Admission } from '../model/admission/validate.js'
import type { Diagnostic } from '../model/diagnostics.js'
import { PlanRejected } from '../model/plan.js'
import type { Instruction, JsonObject, JsonValue } from '../model/program.js'
import type { ScopedInstruction } from '../model/scoped.js'
import { serviceDefinition, type RenderContribution, type ServiceOperations } from './service.js'

type Path = Diagnostic['path']
type ConfigFunction<Component, Brand extends PropertyKey> =
  Component extends Record<Brand, (config: never) => void> ? Component[Brand] : never
export type PlanConfig<Components, Brand extends PropertyKey> = [keyof Components] extends [never]
  ? JsonValue
  : ConfigFunction<Components[keyof Components], Brand> extends (config: infer Config) => void
    ? Config
    : never

export interface RenderDefinition {
  readonly requires: readonly string[]
  readonly provides: readonly string[]
  readonly render: (context: unknown, config: JsonValue) => unknown
}

interface AuthoringSettings {
  readonly registered: ReadonlyMap<string, ServiceOperations>
  readonly maxProjections: number
  readonly maxInstructions: number
}

interface OptionalProjection {
  readonly keys: readonly string[]
  readonly present: ReadonlySet<string>
}

export function assertAdmitted(admission: Admission): void {
  if (admission.diagnostics.length) throw new PlanRejected(admission.diagnostics)
}

function readLimit(value: unknown, fallback: number, name: string): number {
  if (value === undefined) return fallback
  if (typeof value === 'number' && Number.isSafeInteger(value) && value > 0) return value
  throw new TypeError(`Expected a positive safe integer for ${name}.`)
}

export function authoringSettings(menu: unknown, limits: unknown): AuthoringSettings {
  const admission = new Admission()
  const registered = new Map<string, ServiceOperations>()
  for (const [key, token] of Object.entries(admission.record(menu, ['menu']) ?? {})) {
    const definition = serviceDefinition(token)
    if (definition?.name === key) registered.set(key, definition.operations)
    else
      admission.report(
        'shape',
        ['menu', key],
        'Expected a service with this name from defineRenderService.',
      )
  }
  const options = admission.record(limits, ['limits'], ['maxProjections', 'maxInstructions'])
  assertAdmitted(admission)
  const maxProjections = readLimit(options?.maxProjections, 4096, 'maxProjections')
  const maxInstructions = readLimit(options?.maxInstructions, 2048, 'maxInstructions')
  return { registered, maxProjections, maxInstructions }
}

export function checkRegistered(
  key: string,
  path: Path,
  settings: AuthoringSettings,
  admission: Admission,
): void {
  if (!settings.registered.has(key)) {
    admission.report('shape', path, `Unknown service ${JSON.stringify(key)}.`)
  }
}

export function registeredNames(
  input: unknown,
  path: Path,
  settings: AuthoringSettings,
  admission: Admission,
): readonly string[] {
  const names = input === undefined ? [] : admission.names(input, path)
  for (const [index, key] of names.entries())
    checkRegistered(key, [...path, index], settings, admission)
  return Object.freeze(names)
}

export function requireRenderer(render: unknown, admission: Admission): RenderDefinition['render'] {
  if (
    typeof render !== 'function' ||
    types.isProxy(render) ||
    types.isAsyncFunction(render) ||
    types.isGeneratorFunction(render)
  ) {
    admission.report('shape', ['render'], 'Expected a synchronous component render callback.')
  }
  return render as RenderDefinition['render']
}

export function prepareElaboration<Definition>(
  input: unknown,
  trust: unknown,
  definitions: WeakMap<object, Definition>,
  count: (definition: Definition) => number,
  { maxProjections }: AuthoringSettings,
  scoped = false,
): { config: JsonValue; components: ReadonlyMap<string, Definition>; roots: readonly string[] } {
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

  const raw = admission.record(
    input,
    [],
    scoped ? ['roots', 'components', 'config'] : ['components', 'config'],
  )
  const roots = scoped ? admission.names(raw?.roots, ['roots']) : []
  const table = admission.record(raw?.components, ['components'])
  const config = admission.json(raw?.config, ['config'])
  const components = new Map<string, Definition>()
  let remaining = maxProjections
  for (const [name, token] of Object.entries(table ?? {})) {
    const site = ['components', name]
    admission.name(name, site)
    const definition = definitions.get(token as object)
    if (!definition) {
      admission.report('shape', site, 'Expected a component from this authoring instance.')
      continue
    }
    const projections = count(definition)
    if (projections > remaining) {
      admission.report(
        'shape',
        site,
        `The plan exceeds its budget of ${maxProjections} render projections.`,
      )
    } else {
      remaining -= projections
    }
    components.set(name, definition)
  }
  for (const [index, root] of roots.entries()) {
    if (!components.has(root))
      admission.report(
        'unknown-component',
        ['roots', index],
        `Unknown root component ${JSON.stringify(root)}.`,
      )
  }
  if (config === undefined || admission.diagnostics.length)
    throw new PlanRejected(admission.diagnostics)
  return { config, components, roots }
}

export function renderProgram(
  definition: RenderDefinition,
  settings: AuthoringSettings,
  config: JsonValue,
  path: Path,
): readonly ScopedInstruction[]
export function renderProgram(
  definition: RenderDefinition,
  settings: AuthoringSettings,
  config: JsonValue,
  path: Path,
  projection: OptionalProjection,
): readonly Instruction[]
export function renderProgram(
  definition: RenderDefinition,
  { registered, maxInstructions }: AuthoringSettings,
  config: JsonValue,
  path: Path,
  projection?: OptionalProjection,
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
    for (const [method, map] of Object.entries(registered.get(key)!)) {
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
  const provides = new Set(definition.provides)
  const commonContext = {
    use(key: string): object {
      requireActive()
      if (!common.has(key))
        reject('undeclared-access', path, 'Service is not declared as required or provided.')
      return capability(key)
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
    spawn(component: string): undefined {
      return record({ op: 'spawn', component }, requireEffect())
    },
    fail(): undefined {
      const result = record({ op: 'fail' }, requireEffect())
      failed = true
      return result
    },
  }
  const context = Object.freeze(
    projection
      ? {
          ...commonContext,
          optional(key: string): object | undefined {
            requireActive()
            if (!projection.keys.includes(key))
              reject('undeclared-access', path, 'Service is not declared as optional.')
            if (projection.present.has(key)) return capability(key)
          },
          acquire(key: string, driver: string, contribution: RenderContribution): undefined {
            const site = requireEffect()
            if (!common.has(key) && !projection.present.has(key))
              reject('undeclared-access', site, 'Service is absent in this render.')
            return contribute('acquire', key, contribution, site, driver)
          },
        }
      : commonContext,
  )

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
