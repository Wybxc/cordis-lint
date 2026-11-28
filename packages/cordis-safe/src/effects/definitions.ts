import { types } from 'node:util'
import type { OperationTable, ResourceDriver } from './invocation.js'
import type { DispatchResult } from './runtime.js'

export const DEFAULT_ACTIVATION_EFFECT_LIMIT = 4096

declare const serviceIdentity: unique symbol
declare const operationTypes: unique symbol
declare const registryTypes: unique symbol
declare const eventTypes: unique symbol
declare const callbackMethods: unique symbol
declare const componentType: unique symbol
declare const localType: unique symbol

export interface EffectService {
  readonly [serviceIdentity]: true
}

export interface OperationalService<Operations extends object> extends EffectService {
  readonly [operationTypes]: (operations: Operations) => Operations
}

export interface RegistryService<Request, Response> extends EffectService {
  readonly [registryTypes]: (request: Request, response: Response) => readonly [Request, Response]
}

export interface EventService<Events extends object> extends EffectService {
  readonly [eventTypes]: (events: Events) => Events
}

export type EmissionResult =
  | { readonly kind: 'absent' | 'conflict' }
  | { readonly kind: 'delivered'; readonly fulfilled: number; readonly rejected: readonly unknown[] }

export interface CallbackRegistration {
  readonly key: string
  readonly priority?: number
}

export type CallbackProjector = (...args: never[]) => string | CallbackRegistration
export type CallbackProjectors = Readonly<Record<string, CallbackProjector>>

export interface CallbackService<
  Request,
  Response,
  Methods extends CallbackProjectors,
> extends RegistryService<Request, Response> {
  readonly [callbackMethods]: Methods
}

export type CallbackCapabilities<
  Methods extends CallbackProjectors,
  Request,
  Response,
  Available extends EffectService = EffectService,
  Resources extends EffectService = EffectService,
> = {
  readonly [Method in keyof Methods & string]: (
    ...args: [
      ...Parameters<Methods[Method]>,
      handler: RegistryHandler<Request, Response, Available, Resources>,
    ]
  ) => void
}

type AnyRegistry = EffectService & { readonly [registryTypes]: unknown }
type AnyEvent = EffectService & { readonly [eventTypes]: unknown }
type AnyOperationalService = EffectService & { readonly [operationTypes]: unknown }

export interface LocalServiceDependency<Service extends EffectService = EffectService> {
  readonly [localType]: Service
}

export interface ComponentRef<Config = void> {
  readonly [componentType]: (config: Config) => void
}

type AnyComponent = ComponentRef<never>

export interface ServiceExport {
  readonly service: EffectService
  readonly priority?: number
}

export interface EffectComponentDeclaration {
  readonly name: string
  readonly requires?: readonly (EffectService | LocalServiceDependency)[]
  readonly optional?: readonly (EffectService | LocalServiceDependency)[]
  readonly provides?: readonly EffectService[]
  readonly exports?: readonly (EffectService | ServiceExport)[]
  readonly children?: readonly AnyComponent[]
  readonly resources?: readonly AnyOperationalService[]
  readonly maxEffects?: number
}

export interface CallScope<
  Available extends EffectService = EffectService,
  Resources extends EffectService = EffectService,
> {
  readonly signal: AbortSignal
  use<Operations extends object>(service: OperationalService<Operations> & Available): Operations
  dispatch<Request, Response>(
    service: RegistryService<Request, Response> & Available,
    key: string,
    input: NoInfer<Request>,
  ): Promise<DispatchResult<Response>>
  emit<Events extends object, Topic extends keyof Events & string>(
    service: EventService<Events> & Available,
    topic: Topic,
    input: NoInfer<Events[Topic]>,
  ): Promise<EmissionResult>
  acquire<Operations extends object>(
    service: OperationalService<Operations> & Resources,
    driver: ResourceDriver<Operations>,
  ): Promise<Operations>
}

export type RegistryHandler<
  Request,
  Response,
  Available extends EffectService = EffectService,
  Resources extends EffectService = EffectService,
> = (request: Request, scope: CallScope<Available, Resources>) => Response | PromiseLike<Response>

export interface RegistryCapability<
  Request,
  Response,
  Available extends EffectService = EffectService,
  Resources extends EffectService = EffectService,
> {
  register(
    key: string,
    handler: RegistryHandler<Request, Response, Available, Resources>,
    priority?: number,
  ): void
}

export type EventHandler<
  Payload,
  Available extends EffectService = EffectService,
  Resources extends EffectService = EffectService,
> = RegistryHandler<Payload, void, Available, Resources>

export interface EventCapability<
  Events extends object,
  Available extends EffectService = EffectService,
  Resources extends EffectService = EffectService,
> {
  on<Topic extends keyof Events & string>(
    topic: Topic,
    handler: EventHandler<NoInfer<Events[Topic]>, Available, Resources>,
  ): void
}

export interface ActivationResourceDriver<Value> {
  acquire(signal: AbortSignal): Value
  release(value: Value): void | PromiseLike<void>
}

export interface ActivationScope<
  Available extends EffectService = EffectService,
  Provisions extends EffectService = EffectService,
  Children extends AnyComponent = AnyComponent,
  Resources extends EffectService = EffectService,
> {
  readonly signal: AbortSignal
  use<Request, Response, Methods extends CallbackProjectors>(
    service: CallbackService<Request, Response, Methods> & Available,
  ): CallbackCapabilities<Methods, Request, Response, Available, Resources>
  use<Request, Response>(
    service: RegistryService<Request, Response> & Available,
  ): RegistryCapability<Request, Response, Available, Resources>
  use<Events extends object>(
    service: EventService<Events> & Available,
  ): EventCapability<Events, Available, Resources>
  optional<Request, Response, Methods extends CallbackProjectors>(
    service: CallbackService<Request, Response, Methods> & Available,
  ): CallbackCapabilities<Methods, Request, Response, Available, Resources> | undefined
  optional<Request, Response>(
    service: RegistryService<Request, Response> & Available,
  ): RegistryCapability<Request, Response, Available, Resources> | undefined
  optional<Events extends object>(
    service: EventService<Events> & Available,
  ): EventCapability<Events, Available, Resources> | undefined
  has(service: Available): boolean
  provide(service: (AnyRegistry | AnyEvent) & Provisions): void
  provide<Operations extends object>(
    service: OperationalService<Operations> & Provisions,
    implementation: NoInfer<Operations>,
  ): void
  spawn<Config>(component: ComponentRef<Config> & Children, config: NoInfer<Config>): void
  acquire<Value>(driver: ActivationResourceDriver<Value>): Value
}

type Entry<Declaration, Key extends keyof EffectComponentDeclaration> = Key extends keyof Declaration
  ? NonNullable<Declaration[Key]> extends readonly (infer Item)[]
    ? Item
    : never
  : never

type ServiceOf<Item> = Item extends EffectService
  ? Item
  : Item extends LocalServiceDependency<infer Service>
    ? Service
    : Item extends { readonly service: infer Service extends EffectService }
      ? Service
      : never

type Provisions<Declaration> = ServiceOf<Entry<Declaration, 'provides' | 'exports'>>
type ScopedActivation<Declaration> = ActivationScope<
  ServiceOf<Entry<Declaration, 'requires' | 'optional'>> | Provisions<Declaration>,
  Provisions<Declaration>,
  Extract<Entry<Declaration, 'children'>, AnyComponent>,
  ServiceOf<Entry<Declaration, 'resources'>>
>

interface ServiceMetadata {
  readonly name: string
  readonly kind: 'registry' | 'event' | 'operational'
  readonly methods: readonly string[]
  readonly projectors?: ReadonlyMap<string, CallbackProjector>
}

export interface DependencyMetadata {
  readonly service: EffectService
  readonly local: boolean
  readonly optional: boolean
}

export interface ComponentMetadata {
  readonly name: string
  readonly dependencies: readonly DependencyMetadata[]
  readonly provisions: ReadonlyMap<EffectService, number | undefined>
  readonly children: ReadonlySet<AnyComponent>
  readonly resources: ReadonlySet<EffectService>
  readonly maxEffects: number
  activate(scope: ActivationScope, config: unknown): unknown
}

const services = new WeakMap<EffectService, ServiceMetadata>()
const locals = new WeakMap<object, EffectService>()
const components = new WeakMap<AnyComponent, ComponentMetadata>()

function identity<Reference extends object>(): Reference {
  return Object.freeze(Object.create(null)) as Reference
}

function named(value: string, subject: string): void {
  if (typeof value !== 'string' || value.trim() === '')
    throw new TypeError(`Expected a ${subject} name.`)
}

export function priorityOf(value = 0): number {
  if (!Number.isSafeInteger(value) || value < 0) {
    throw new TypeError('Expected a nonnegative safe integer priority.')
  }
  return value
}

export function serviceMetadata(service: EffectService): ServiceMetadata {
  const metadata = services.get(service)
  if (!metadata) throw new TypeError('Expected a service identity from cordis-safe.')
  return metadata
}

export function componentMetadata(component: AnyComponent): ComponentMetadata {
  const metadata = components.get(component)
  if (!metadata) throw new TypeError('Expected a component identity from defineComponent.')
  return metadata
}

export function defineOperationalService<Operations extends object>(
  name: string,
  methods: readonly (keyof Operations & string)[],
): OperationalService<Operations> {
  named(name, 'service')
  const members = [...methods]
  for (const member of members) {
    named(member, 'method')
    if (member === 'then') throw new TypeError('A scope facade cannot expose a then method.')
  }
  if (new Set(members).size !== members.length) throw new TypeError('Duplicate service method.')
  const service = identity<OperationalService<Operations>>()
  services.set(service, { name, kind: 'operational', methods: Object.freeze(members) })
  return service
}

export function defineRegistryService<Request, Response>(
  name: string,
): RegistryService<Request, Response> {
  named(name, 'service')
  const service = identity<RegistryService<Request, Response>>()
  services.set(service, { name, kind: 'registry', methods: [] })
  return service
}

export function defineEventService<Events extends object>(name: string): EventService<Events> {
  named(name, 'service')
  const service = identity<EventService<Events>>()
  services.set(service, { name, kind: 'event', methods: [] })
  return service
}

/** Defines domain-shaped registration methods over the same owned callback registry. */
export function defineCallbackService<Request, Response>() {
  return <const Methods extends CallbackProjectors>(
    name: string,
    methods: Methods,
  ): CallbackService<Request, Response, Methods> => {
    named(name, 'service')
    if (!methods || typeof methods !== 'object' || types.isProxy(methods)) {
      throw new TypeError('Expected a table of callback projectors.')
    }
    const prototype = Object.getPrototypeOf(methods)
    if (prototype !== Object.prototype && prototype !== null) {
      throw new TypeError('Callback projectors must be declared as own methods on a plain object.')
    }
    const projectors = new Map<string, CallbackProjector>()
    for (const [method, descriptor] of Object.entries(Object.getOwnPropertyDescriptors(methods))) {
      named(method, 'method')
      if (method === 'then') throw new TypeError('A callback service cannot expose a then method.')
      const projector: unknown = descriptor.value
      if (
        typeof projector !== 'function' ||
        types.isProxy(projector) ||
        types.isAsyncFunction(projector) ||
        types.isGeneratorFunction(projector)
      ) {
        throw new TypeError(`Expected a synchronous callback projector for ${name}.${method}.`)
      }
      projectors.set(method, projector as CallbackProjector)
    }
    const service = identity<CallbackService<Request, Response, Methods>>()
    services.set(service, { name, kind: 'registry', methods: [], projectors })
    return service
  }
}

export function local<Service extends EffectService>(
  service: Service,
): LocalServiceDependency<Service> {
  serviceMetadata(service)
  const dependency = identity<LocalServiceDependency<Service>>()
  locals.set(dependency, service)
  return dependency
}

export function operationTable(service: EffectService, implementation: unknown): OperationTable {
  const { kind, methods, name } = serviceMetadata(service)
  if (kind !== 'operational' || !implementation || typeof implementation !== 'object') {
    throw new TypeError(`Expected an operational implementation of ${name}.`)
  }
  const table = new Map<string, (...args: never[]) => unknown>()
  for (const method of methods) {
    const descriptor = Object.getOwnPropertyDescriptor(implementation, method)
    if (!descriptor || !('value' in descriptor) || typeof descriptor.value !== 'function') {
      throw new TypeError(`Expected an own method ${name}.${method}.`)
    }
    const call = descriptor.value as (...args: never[]) => unknown
    table.set(method, (...args) => Reflect.apply(call, implementation, args))
  }
  return table
}

export function defineComponent<const Declaration extends EffectComponentDeclaration, Config = void>(
  declaration: Declaration,
  activate: (scope: ScopedActivation<Declaration>, config: Config) => void,
): ComponentRef<Config> {
  const { name, maxEffects = DEFAULT_ACTIVATION_EFFECT_LIMIT } = declaration
  named(name, 'component')
  if (
    typeof activate !== 'function' ||
    types.isProxy(activate) ||
    types.isAsyncFunction(activate) ||
    types.isGeneratorFunction(activate)
  ) {
    throw new TypeError(`Expected a synchronous component activation for ${name}.`)
  }
  if (!Number.isSafeInteger(maxEffects) || maxEffects < 0) {
    throw new TypeError(`Expected a nonnegative safe integer effect limit for ${name}.`)
  }
  const dependencies: DependencyMetadata[] = []
  const keys = new Set<EffectService>()
  for (const mode of ['requires', 'optional'] as const) {
    for (const input of declaration[mode] ?? []) {
      const privateService = locals.get(input)
      const service = privateService ?? (input as EffectService)
      const { name: serviceName } = serviceMetadata(service)
      if (keys.has(service)) throw new TypeError(`Duplicate dependency ${serviceName} for ${name}.`)
      keys.add(service)
      dependencies.push({ service, local: privateService !== undefined, optional: mode === 'optional' })
    }
  }
  const provisions = new Map<EffectService, number | undefined>()
  const provide = (service: EffectService, priority: number | undefined) => {
    const { name: serviceName } = serviceMetadata(service)
    if (provisions.has(service)) {
      throw new TypeError(`Ambiguous provision ${serviceName} for ${name}.`)
    }
    provisions.set(service, priority)
  }
  for (const service of declaration.provides ?? []) provide(service, undefined)
  for (const exported of declaration.exports ?? []) {
    if (services.has(exported as EffectService)) provide(exported as EffectService, 0)
    else {
      const entry = exported as ServiceExport
      provide(entry.service, priorityOf(entry.priority))
    }
  }
  const children = new Set(declaration.children ?? [])
  for (const child of children) componentMetadata(child)
  const resources = new Set(declaration.resources ?? [])
  for (const service of resources) {
    if (serviceMetadata(service).kind !== 'operational') {
      throw new TypeError('An invocation resource requires an operational service identity.')
    }
  }
  const component = identity<ComponentRef<Config>>()
  components.set(component, {
    name,
    dependencies,
    provisions,
    children,
    resources,
    maxEffects,
    activate: (scope, config) => activate(scope as ScopedActivation<Declaration>, config as Config),
  })
  return component
}
