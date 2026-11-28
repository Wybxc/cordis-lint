import {
  createComponentAuthoring,
  defineService,
  PlanRejected,
  type AuthoredComponent,
  type AuthoringLimits,
  type ComponentAuthoring,
  type JsonObject,
  type JsonValue,
  type Plan,
  type RenderContext,
  type RenderContribution,
  type RenderDeclaration,
  type Service,
  type ServiceMenu,
  type ServiceOperations,
} from 'cordis-safe'
import ts from 'typescript'
import { Callable, EvaluationUnknown, Opaque, type Evaluator, type Value } from './evaluation.js'
import { inInstalledPackage, PLAN_PACKAGE } from './model-origin.js'

type RecordValue = Record<string, Value>
type Context = RenderContext<ServiceMenu, string, string, string>

export class BuiltinFailure extends Error {
  constructor(
    readonly node: ts.Node,
    readonly failure: PlanRejected | TypeError,
  ) {
    super(failure.message, { cause: failure })
  }
}

function checked<T>(node: ts.Node, perform: () => T): T {
  try {
    return perform()
  } catch (error) {
    if (error instanceof PlanRejected || error instanceof TypeError) {
      throw new BuiltinFailure(node, error)
    }
    throw error
  }
}

function record(value: Value, node: ts.Node, name: string): RecordValue {
  if (value && typeof value === 'object' && Object.getPrototypeOf(value) === null) {
    return value as RecordValue
  }
  throw new EvaluationUnknown(node, `Expected an interpreted object for ${name}.`)
}

function text(value: Value, node: ts.Node, name: string): string {
  if (typeof value === 'string') return value
  throw new EvaluationUnknown(node, `Expected a string for ${name}.`)
}

function requireCount(args: readonly Value[], node: ts.Node, min: number, max = min): void {
  if (args.length < min || args.length > max) {
    throw new EvaluationUnknown(node, `Expected ${min === max ? min : `${min}–${max}`} arguments.`)
  }
}

function data(value: Value, node: ts.Node, evaluator: Evaluator): JsonValue {
  const active = new Set<object>()
  function copy(value: Value, depth: number): JsonValue {
    evaluator.consume(node)
    if (depth > 64) {
      throw new EvaluationUnknown(node, 'An elaboration value exceeds its data nesting limit.')
    }
    if (value === null || typeof value === 'string' || typeof value === 'boolean') return value
    if (typeof value === 'number' && Number.isFinite(value)) return value
    if (!value || typeof value !== 'object' || active.has(value)) {
      throw new EvaluationUnknown(node, 'An elaboration value must be finite JSON data.')
    }
    active.add(value)
    try {
      if (Array.isArray(value)) return value.map((item) => copy(item, depth + 1))
      const result: Record<string, JsonValue> = Object.create(null)
      for (const [key, item] of Object.entries(record(value, node, 'JSON data'))) {
        result[key] = copy(item, depth + 1)
      }
      return result
    } finally {
      active.delete(value)
    }
  }
  return copy(value, 0)
}

function facade(methods: Record<string, Callable>): RecordValue {
  return Object.freeze(Object.assign(Object.create(null), methods)) as RecordValue
}

/** The bridge exposes only fixed construction operations. All user callbacks are interpreted. */
export class ConstructionBuiltins {
  readonly #services = new WeakMap<Opaque, Service>()
  readonly #components = new WeakMap<Opaque, AuthoredComponent>()
  readonly #plans = new WeakMap<Opaque, Plan>()
  readonly #imports: ReadonlyMap<string, Callable>

  constructor(
    readonly program: ts.Program,
    evaluator: () => Evaluator,
  ) {
    this.#imports = new Map([
      ['defineService', new Callable((args, node) => this.define(args, node, evaluator()))],
      ['createComponentAuthoring', new Callable((args, node) => this.author(args, node, evaluator()))],
    ])
  }

  resolve(specifier: string, exported: string, node: ts.Node): Value {
    const method = specifier === PLAN_PACKAGE ? this.#imports.get(exported) : undefined
    if (method && ts.isStringLiteral(node)) {
      const checker = this.program.getTypeChecker()
      const module = checker.getSymbolAtLocation(node)
      const binding =
        module && checker.getExportsOfModule(module).find((item) => item.name === exported)
      const target =
        binding && (binding.flags & ts.SymbolFlags.Alias) !== 0
          ? checker.getAliasedSymbol(binding)
          : binding
      const declarations = target?.declarations
      if (
        declarations?.length &&
        declarations.every((item) => inInstalledPackage(item.getSourceFile().fileName))
      ) {
        return method
      }
    }
    throw new EvaluationUnknown(
      node,
      `Import ${JSON.stringify(specifier)} / ${exported} is outside the effect interpreter.`,
    )
  }

  plan(value: Value): Plan | undefined {
    return value instanceof Opaque ? this.#plans.get(value) : undefined
  }

  private define(args: readonly Value[], node: ts.Node, evaluator: Evaluator): Opaque {
    requireCount(args, node, 2)
    const name = text(args[0], node, 'service name')
    const operations: Record<string, ServiceOperations[string]> = Object.create(null)
    for (const [operation, body] of Object.entries(record(args[1], node, 'service operations'))) {
      if (!(body instanceof Callable)) {
        throw new EvaluationUnknown(
          node,
          `Operation ${JSON.stringify(operation)} needs an interpreted function.`,
        )
      }
      evaluator.seal(body, node)
      operations[operation] = (...values) =>
        data(evaluator.invoke(body, values, node), node, evaluator) as unknown as RenderContribution
    }
    const service = checked(node, () => defineService(name, operations))
    const handle = new Opaque()
    this.#services.set(handle, service)
    return handle
  }

  private author(args: readonly Value[], node: ts.Node, evaluator: Evaluator): Value {
    requireCount(args, node, 1, 2)
    const services: Record<string, Service> = Object.create(null)
    for (const [key, handle] of Object.entries(record(args[0], node, 'service menu'))) {
      const service = handle instanceof Opaque ? this.#services.get(handle) : undefined
      if (!service)
        throw new EvaluationUnknown(node, `Service ${JSON.stringify(key)} needs a definition.`)
      services[key] = service
    }
    const limits =
      args[1] === undefined ? undefined : (data(args[1], node, evaluator) as AuthoringLimits)
    const authoring = checked(node, () => createComponentAuthoring(services, limits))
    return facade({
      defineComponent: new Callable((args, site) => this.component(authoring, args, site, evaluator)),
      elaboratePlan: new Callable((args, site) => this.elaborate(authoring, args, site, evaluator)),
    })
  }

  private component(
    authoring: ComponentAuthoring<ServiceMenu>,
    args: readonly Value[],
    node: ts.Node,
    evaluator: Evaluator,
  ): Opaque {
    requireCount(args, node, 2)
    const declaration = data(args[0], node, evaluator) as RenderDeclaration<string, string, string>
    const callback = args[1]
    if (!(callback instanceof Callable)) {
      throw new EvaluationUnknown(node, 'A component needs an interpreted render function.')
    }
    evaluator.seal(callback, node)
    const component = checked(node, () =>
      authoring.defineComponent(declaration, (ctx, config) => {
        const result = evaluator.invoke(callback, [contextView(ctx, evaluator), config as Value], node)
        if (result !== undefined)
          throw new EvaluationUnknown(node, 'A component render must return undefined.')
        return undefined
      }),
    )
    const handle = new Opaque()
    this.#components.set(handle, component)
    return handle
  }

  private elaborate(
    authoring: ComponentAuthoring<ServiceMenu>,
    args: readonly Value[],
    node: ts.Node,
    evaluator: Evaluator,
  ): Opaque {
    requireCount(args, node, 2)
    const input = record(args[0], node, 'elaboration input')
    const marker = record(args[1], node, 'elaboration options')
    if (Object.keys(marker).length !== 1 || marker.trust !== 'execute-render-callbacks') {
      throw new EvaluationUnknown(node, 'Expected the component elaboration marker.')
    }
    if (Object.keys(input).some((key) => key !== 'config' && key !== 'components')) {
      throw new EvaluationUnknown(node, 'Elaboration input has an unsupported field.')
    }
    const components: Record<string, AuthoredComponent> = Object.create(null)
    for (const [key, handle] of Object.entries(record(input.components, node, 'component table'))) {
      const component = handle instanceof Opaque ? this.#components.get(handle) : undefined
      if (!component)
        throw new EvaluationUnknown(node, `Component ${JSON.stringify(key)} needs a definition.`)
      components[key] = component
    }
    const config = data(input.config, node, evaluator)
    const plan = checked(node, () =>
      authoring.elaboratePlan({ components, config }, { trust: 'execute-render-callbacks' }),
    )
    const handle = new Opaque()
    this.#plans.set(handle, plan)
    return handle
  }
}

function capability(value: object | undefined): Value {
  if (value === undefined) return
  const methods: Record<string, Callable> = Object.create(null)
  for (const [key, call] of Object.entries(value)) {
    methods[key] = new Callable((args, node) =>
      checked(node, () => {
        const method = call as (...values: readonly Value[]) => undefined
        return method(...args)
      }),
    )
  }
  return facade(methods)
}

function contextView(ctx: Context, evaluator: Evaluator): RecordValue {
  return facade({
    use: new Callable((args, node) => {
      requireCount(args, node, 1)
      return capability(checked(node, () => ctx.use(text(args[0], node, 'service'))))
    }),
    optional: new Callable((args, node) => {
      requireCount(args, node, 1)
      return capability(checked(node, () => ctx.optional(text(args[0], node, 'optional service'))))
    }),
    provide: new Callable((args, node) => {
      requireCount(args, node, 1, 2)
      const key = text(args[0], node, 'provided service')
      const initial = args[1] === undefined ? undefined : (data(args[1], node, evaluator) as JsonObject)
      return checked(node, () => ctx.provide(key, initial))
    }),
    acquire: new Callable((args, node) => {
      requireCount(args, node, 3)
      const key = text(args[0], node, 'service')
      const driver = text(args[1], node, 'driver')
      const contribution = data(args[2], node, evaluator) as unknown as RenderContribution
      return checked(node, () => ctx.acquire(key, driver, contribution))
    }),
    spawn: new Callable((args, node) => {
      requireCount(args, node, 1)
      return checked(node, () => ctx.spawn(text(args[0], node, 'child component')))
    }),
    fail: new Callable((args, node) => {
      requireCount(args, node, 0)
      return checked(node, () => ctx.fail())
    }),
  })
}
