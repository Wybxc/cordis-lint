import type { ManagedTimerOptions } from './timer.js'
import { types } from 'node:util'
import type { JsonValue } from '../model/program.js'
import { normalizeJson } from './json-data.js'
import {
  defineIdentityKey,
  isCallbackNamespace,
  type IdentityKey,
  type RegistryKey,
} from './key-space.js'
import {
  legacyOperationalMethods,
  operationalMethods,
  type MethodDescriptorTable,
  type MethodSignature,
  type OperationsFromMethods,
} from './operational.js'
import type { Operation, OperationTable, ResourceDriver } from './invocation.js'
import {
  scopedOperation,
  type ProviderImplementation,
  type ProviderOperationTable,
  type ScopedImplementation,
  type ScopedOperation,
} from './provider-operation.js'
import {
  physicalService,
  projectionMetadata,
  type AnyCapabilityProjection,
  type CapabilityProjection,
  type ProjectionActivation,
  type ProjectionInvocation,
  type ProjectionStartup,
  type ServiceAccess,
} from './projection.js'
import type {
  DerivationScope,
  ObservationOf,
  ReactiveCoordinates,
  ReactiveObservations,
  ReactiveSource,
  ValidateReactiveCoordinates,
  WatchMember,
} from './reactive.js'
import type { DispatchResult } from './runtime.js'
import {
  protocolMetadata,
  type ActivationOf,
  type AnyServiceProtocol,
  type AsyncOperationProtocol,
  type InvocationOf,
  type ProviderOf,
  type ProtocolOperationsOf,
  type StartupOf,
  type ServiceProtocolMetadata,
} from './service-protocol.js'
import type { StartupProviderDriver } from './startup.js'

export const DEFAULT_ACTIVATION_EFFECT_LIMIT = 4096

declare const serviceIdentity: unique symbol
declare const declaredIdentity: unique symbol
declare const operationTypes: unique symbol
declare const registryTypes: unique symbol
declare const eventTypes: unique symbol
declare const invocationAuthority: unique symbol
declare const providerAuthority: unique symbol
declare const callbackMethods: unique symbol
declare const componentType: unique symbol
declare const localType: unique symbol

export interface EffectService<Identity extends symbol = symbol> {
  readonly [serviceIdentity]: true
  readonly [declaredIdentity]: Identity
}

export interface OperationalService<Operations extends object> extends EffectService {
  readonly [operationTypes]: (operations: Operations) => Operations
}

export interface RegistryService<
  Request,
  Response,
  Key extends RegistryKey = string,
> extends EffectService {
  readonly [registryTypes]: (
    request: Request,
    response: Response,
    key: Key,
  ) => readonly [Request, Response, Key]
}

export interface EventService<Events extends object> extends EffectService {
  readonly [eventTypes]: (events: Events) => Events
}

export type EmissionResult =
  | { readonly kind: 'absent' | 'conflict' }
  | { readonly kind: 'delivered'; readonly fulfilled: number; readonly rejected: readonly unknown[] }

export interface CallbackRegistration {
  readonly key: RegistryKey
  readonly priority?: number
}

export type CallbackProjector = (...args: never[]) => RegistryKey | CallbackRegistration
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
  Available extends ServiceAccess = EffectService,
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

export interface LocalServiceDependency<Service extends ServiceAccess = ServiceAccess> {
  readonly [localType]: Service
}

export interface ComponentRef<Config = void> {
  readonly [componentType]: (config: Config) => void
  readonly [declaredIdentity]: symbol
}

type AnyComponent = ComponentRef<never>

export interface ServiceExport {
  readonly service: EffectService
  readonly priority?: number
}

export interface EffectReactionDeclaration {
  readonly component: AnyComponent
  readonly subject: ServiceAccess
}

export interface EffectComponentDeclaration {
  readonly name: string
  readonly requires?: readonly (ServiceAccess | LocalServiceDependency)[]
  readonly optional?: readonly (ServiceAccess | LocalServiceDependency)[]
  readonly provides?: readonly EffectService[]
  readonly exports?: readonly (EffectService | ServiceExport)[]
  readonly children?: readonly AnyComponent[]
  readonly reactions?: readonly EffectReactionDeclaration[]
  readonly resources?: readonly (AnyOperationalService | AnyServiceProtocol)[]
  readonly maxEffects?: number
}

type PublicationOperations<Reference> =
  Reference extends CapabilityProjection<infer Protocol, infer Invoke, infer _Activate, infer _Startup>
    ? [AsyncOperationProtocol<Protocol>] extends [never]
      ? never
      : [Invoke] extends [never]
        ? never
        : ProjectionInvocation<Reference>
    : Reference extends AnyServiceProtocol
      ? [AsyncOperationProtocol<Reference>] extends [never]
        ? never
        : ProtocolOperationsOf<Reference>
      : never

type PublicationReference<Reference> = Reference extends ServiceAccess
  ? [PublicationOperations<Reference>] extends [never]
    ? never
    : Reference
  : never

type InvocationResourceDriver<Lease> = {
  acquire: ResourceDriver<Lease>['acquire']
  release: (value: NoInfer<Lease>) => ReturnType<ResourceDriver<Lease>['release']>
}

export interface CallScope<
  Available extends ServiceAccess = EffectService,
  Resources extends EffectService = EffectService,
> {
  readonly [invocationAuthority]: (
    available: Available,
    resources: Resources,
  ) => readonly [Available, Resources]
  readonly signal: AbortSignal
  withScope<Result>(
    body: (child: CallScope<Available, Resources>) => Result | PromiseLike<Result>,
  ): Promise<Result>
  withPublication<Reference extends Available, Result>(
    reference: Reference & PublicationReference<NoInfer<Reference>>,
    body: (operations: PublicationOperations<NoInfer<Reference>>) => Result | PromiseLike<Result>,
  ): Promise<Result>
  use<Projection extends AnyCapabilityProjection & Available>(
    service: Projection,
  ): ProjectionInvocation<Projection>
  use<Protocol extends AnyServiceProtocol & Available>(service: Protocol): InvocationOf<Protocol>
  use<Operations extends object>(service: OperationalService<Operations> & Available): Operations
  dispatch<Request, Response, Key extends RegistryKey>(
    service: RegistryService<Request, Response, Key> & Available,
    key: NoInfer<Key>,
    input: NoInfer<Request>,
  ): Promise<DispatchResult<Response>>
  emit<Events extends object, Topic extends keyof Events & string>(
    service: EventService<Events> & Available,
    topic: Topic,
    input: NoInfer<Events[Topic]>,
  ): Promise<EmissionResult>
  acquire<
    Protocol extends AnyServiceProtocol & Resources,
    Lease extends ProtocolOperationsOf<Protocol> = ProtocolOperationsOf<Protocol>,
  >(
    service: Protocol,
    driver: InvocationResourceDriver<Lease>,
  ): Promise<ProtocolOperationsOf<Protocol>>
  acquire<Operations extends object, Lease extends Operations = Operations>(
    service: OperationalService<Operations> & Resources,
    driver: InvocationResourceDriver<Lease>,
  ): Promise<Operations>
}

export interface ProviderScope<
  Available extends ServiceAccess = EffectService,
  Provisions extends EffectService = EffectService,
  Resources extends EffectService = EffectService,
> extends CallScope<Available, Resources> {
  readonly [providerAuthority]: (provisions: Provisions) => Provisions
  withScope<Result>(
    body: (child: ProviderScope<Available, Provisions, Resources>) => Result | PromiseLike<Result>,
  ): Promise<Result>
  self<Protocol extends AnyServiceProtocol & Provisions>(service: Protocol): InvocationOf<Protocol>
  self<Operations extends object>(service: OperationalService<Operations> & Provisions): Operations
}

export type RegistryHandler<
  Request,
  Response,
  Available extends ServiceAccess = EffectService,
  Resources extends EffectService = EffectService,
> = (request: Request, scope: CallScope<Available, Resources>) => Response | PromiseLike<Response>

export interface RegistryCapability<
  Request,
  Response,
  Available extends ServiceAccess = EffectService,
  Resources extends EffectService = EffectService,
  Key extends RegistryKey = string,
> {
  register(
    key: Key,
    handler: RegistryHandler<Request, Response, Available, Resources>,
    priority?: number,
  ): void
}

export type EventHandler<
  Payload,
  Available extends ServiceAccess = EffectService,
  Resources extends EffectService = EffectService,
> = RegistryHandler<Payload, void, Available, Resources>

export interface EventCapability<
  Events extends object,
  Available extends ServiceAccess = EffectService,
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

export interface StartupScope<
  Available extends ServiceAccess = EffectService,
  Provisions extends EffectService = EffectService,
  Resources extends EffectService = EffectService,
> extends Pick<
  ActivationScope<Available | Provisions, Provisions, never, Resources>,
  'provide' | 'implement'
> {
  readonly signal: AbortSignal
  acquire<Lease>(driver: ResourceDriver<Lease>): Promise<Lease>
  read<Projection extends AnyCapabilityProjection & Available>(
    reference: Projection & (keyof ProjectionStartup<Projection> extends never ? never : unknown),
  ): ProjectionStartup<Projection>
  read<Protocol extends AnyServiceProtocol & Available>(
    reference: Protocol & (keyof StartupOf<Protocol> extends never ? never : unknown),
  ): StartupOf<Protocol>
}

export interface ActivationScope<
  Available extends ServiceAccess = EffectService,
  Provisions extends EffectService = EffectService,
  Children extends AnyComponent = AnyComponent,
  Resources extends EffectService = EffectService,
  StartupAvailable extends ServiceAccess = Available,
> {
  readonly signal: AbortSignal
  use<Projection extends AnyCapabilityProjection & Available>(
    service: Projection,
  ): ProjectionActivation<Projection, Available, Resources>
  use<Protocol extends AnyServiceProtocol & Available>(
    service: Protocol,
  ): ActivationOf<Protocol, Available, Resources>
  use<Request, Response, Methods extends CallbackProjectors>(
    service: CallbackService<Request, Response, Methods> & Available,
  ): CallbackCapabilities<Methods, Request, Response, Available, Resources>
  use<Request, Response, Key extends RegistryKey>(
    service: RegistryService<Request, Response, Key> & Available,
  ): RegistryCapability<Request, Response, Available, Resources, Key>
  use<Events extends object>(
    service: EventService<Events> & Available,
  ): EventCapability<Events, Available, Resources>
  optional<Projection extends AnyCapabilityProjection & Available>(
    service: Projection,
  ): ProjectionActivation<Projection, Available, Resources> | undefined
  optional<Protocol extends AnyServiceProtocol & Available>(
    service: Protocol,
  ): ActivationOf<Protocol, Available, Resources> | undefined
  optional<Request, Response, Methods extends CallbackProjectors>(
    service: CallbackService<Request, Response, Methods> & Available,
  ): CallbackCapabilities<Methods, Request, Response, Available, Resources> | undefined
  optional<Request, Response, Key extends RegistryKey>(
    service: RegistryService<Request, Response, Key> & Available,
  ): RegistryCapability<Request, Response, Available, Resources, Key> | undefined
  optional<Events extends object>(
    service: EventService<Events> & Available,
  ): EventCapability<Events, Available, Resources> | undefined
  has(service: Available): boolean
  implement<Args extends unknown[], Result>(
    body: (
      this: void,
      scope: ProviderScope<Exclude<Available, Provisions>, Provisions, Resources>,
      ...args: Args
    ) => Promise<Result>,
  ): ScopedImplementation<(...args: Args) => Promise<Result>>
  derive<
    Source extends StartupAvailable & (AnyServiceProtocol | AnyCapabilityProjection),
    Member extends WatchMember<NoInfer<Source>>,
    Output extends Provisions & AnyServiceProtocol,
  >(
    input: ReactiveSource<Source, Member>,
    output: Output & AsyncOperationProtocol<NoInfer<Output>>,
    build: (
      observation: ObservationOf<Source, Member>,
      scope: DerivationScope,
    ) => NoInfer<ProviderOf<Output>> | PromiseLike<NoInfer<ProviderOf<Output>>>,
  ): void
  derive<const Sources extends ReactiveCoordinates, Output extends Provisions & AnyServiceProtocol>(
    inputs: Sources & NoInfer<ValidateReactiveCoordinates<StartupAvailable, Sources>>,
    output: Output & AsyncOperationProtocol<NoInfer<Output>>,
    build: (
      observation: ReactiveObservations<Sources>,
      scope: DerivationScope,
    ) => NoInfer<ProviderOf<Output>> | PromiseLike<NoInfer<ProviderOf<Output>>>,
  ): void
  provide<Protocol extends AnyServiceProtocol & Provisions>(
    service: Protocol,
    ...implementation: keyof ProviderOf<Protocol> extends never
      ? []
      : [implementation: NoInfer<ProviderImplementation<ProviderOf<Protocol>>>]
  ): void
  provide(service: (AnyRegistry | AnyEvent) & Provisions): void
  provide<Operations extends object>(
    service: OperationalService<Operations> & Provisions,
    implementation: NoInfer<ProviderImplementation<Operations>>,
  ): void
  provideAsync<Protocol extends AnyServiceProtocol & Provisions, Lease>(
    service: Protocol & (keyof ProviderOf<Protocol> extends never ? never : unknown),
    driver: StartupProviderDriver<Lease, NoInfer<ProviderImplementation<ProviderOf<Protocol>>>>,
  ): void
  provideAsync<Service extends AnyOperationalService & Provisions, Lease>(
    service: Service & (keyof OperationsOf<Service> extends never ? never : unknown),
    driver: StartupProviderDriver<Lease, NoInfer<ProviderImplementation<OperationsOf<Service>>>>,
  ): void
  start(
    body: (
      this: void,
      startup: StartupScope<StartupAvailable, Provisions, Resources>,
    ) => void | PromiseLike<void>,
  ): void
  start<Value>(driver: ResourceDriver<Value>): void
  /** Executes once after publication, in a generation-owned invocation. */
  timeout(
    delay: number,
    body: (this: void, scope: CallScope<Available, Resources>) => void | PromiseLike<void>,
    options?: ManagedTimerOptions,
  ): void
  /** Schedules the next delivery after the previous invocation and its managed work drain. */
  interval(
    delay: number,
    body: (this: void, scope: CallScope<Available, Resources>) => void | PromiseLike<void>,
    options?: ManagedTimerOptions,
  ): void
  spawn<Config>(component: ComponentRef<Config> & Children, config: NoInfer<Config>): void
  acquire<Value>(driver: ActivationResourceDriver<Value>): Value
}

type Entry<Declaration, Key extends keyof EffectComponentDeclaration> = Key extends keyof Declaration
  ? NonNullable<Declaration[Key]> extends readonly (infer Item)[]
    ? Item
    : never
  : never

type ServiceOf<Item> = Item extends ServiceAccess
  ? Item
  : Item extends LocalServiceDependency<infer Service>
    ? Service
    : Item extends { readonly service: infer Service extends EffectService }
      ? Service
      : never

type Provisions<Declaration> = Extract<
  ServiceOf<Entry<Declaration, 'provides' | 'exports'>>,
  EffectService
>
type ScopedActivation<Declaration> = ActivationScope<
  ServiceOf<Entry<Declaration, 'requires' | 'optional'>> | Provisions<Declaration>,
  Provisions<Declaration>,
  Extract<Entry<Declaration, 'children'>, AnyComponent>,
  Extract<ServiceOf<Entry<Declaration, 'resources'>>, EffectService>,
  ServiceOf<Entry<Declaration, 'requires' | 'optional'>>
>

interface ServiceMetadata {
  readonly name: string
  readonly registration?: 'selection' | 'broadcast'
  readonly protocol?: ServiceProtocolMetadata
  readonly methods: readonly string[]
  readonly published?: readonly string[]
  readonly projectors?: ReadonlyMap<string, CallbackMethodMetadata>
}

export interface CallbackMethodMetadata {
  readonly projector: CallbackProjector
  readonly namespace: IdentityKey
}

export interface DependencyMetadata {
  readonly service: EffectService
  readonly local: boolean
  readonly optional: boolean
}

export interface ComponentMetadata {
  readonly name: string
  readonly dependencies: readonly DependencyMetadata[]
  readonly grants: ReadonlySet<ServiceAccess>
  readonly provisions: ReadonlyMap<EffectService, number | undefined>
  readonly children: ReadonlySet<AnyComponent>
  readonly reactions: ReadonlyMap<
    AnyComponent,
    { readonly subject: ServiceAccess; readonly index: number }
  >
  readonly resources: ReadonlySet<EffectService>
  readonly maxEffects: number
  activate(scope: unknown, config: unknown): unknown
}

const services = new WeakMap<EffectService, ServiceMetadata>()
const locals = new WeakMap<object, ServiceAccess>()
const components = new WeakMap<AnyComponent, ComponentMetadata>()

function identity<Reference extends object>(): Reference {
  return Object.freeze(Object.create(null)) as Reference
}

const namedIdentities = new Map<symbol, WeakRef<object>>()
const nominalReferences = new WeakMap<object, symbol>()

export type WithIdentity<Reference, Identity extends symbol> = Reference & {
  readonly [declaredIdentity]: Identity
}

/** Associates a stable static symbol with an already-opaque reference. */
export function withIdentity<
  const Identity extends symbol,
  Reference extends ServiceAccess | AnyComponent,
>(id: Identity, reference: Reference): WithIdentity<Reference, Identity> {
  if (
    typeof id !== 'symbol' ||
    (!lookupService(reference as EffectService) &&
      !projectionMetadata(reference) &&
      !components.has(reference as AnyComponent))
  ) {
    throw new TypeError('Expected a symbol and a Cordis service, projection or component reference.')
  }
  const previous = nominalReferences.get(reference)
  const existing = namedIdentities.get(id)?.deref()
  if ((existing && existing !== reference) || (previous !== undefined && previous !== id)) {
    throw new TypeError('A nominal identity is already associated with a different reference.')
  }
  nominalReferences.set(reference, id)
  namedIdentities.set(id, new WeakRef(reference))
  return reference as WithIdentity<Reference, Identity>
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

function lookupService(service: EffectService): ServiceMetadata | undefined {
  const stored = services.get(service)
  if (stored) return stored
  const protocol = protocolMetadata(service)
  if (!protocol) return undefined
  const methods: string[] = []
  const published: string[] = []
  for (const [name, member] of protocol.members) {
    if (member.kind === 'operation') methods.push(name)
    else if (member.kind === 'published') published.push(name)
  }
  const metadata = { name: protocol.name, methods, published, protocol }
  services.set(service, metadata)
  return metadata
}

export function serviceMetadata(service: EffectService): ServiceMetadata {
  const metadata = lookupService(service)
  if (!metadata) throw new TypeError('Expected a service identity from cordis-safe.')
  return metadata
}

export function isComponent(reference: unknown): reference is AnyComponent {
  return (
    typeof reference === 'object' && reference !== null && components.has(reference as AnyComponent)
  )
}

export function componentMetadata(component: AnyComponent): ComponentMetadata {
  const metadata = components.get(component)
  if (!metadata) throw new TypeError('Expected a component identity from defineComponent.')
  return metadata
}

export type OperationsOf<Service> = Service extends AnyServiceProtocol
  ? ProtocolOperationsOf<Service>
  : Service extends OperationalService<infer Operations>
    ? Operations
    : never

export function defineOperationalService<const Methods extends MethodDescriptorTable<Methods>>(
  name: string,
  methods: Methods,
): OperationalService<OperationsFromMethods<Methods>>
export function defineOperationalService<const Names extends readonly string[]>(
  name: string,
  methods: Names,
): OperationalService<Readonly<Record<Names[number], MethodSignature>>>
export function defineOperationalService(name: string, methods: unknown): EffectService {
  named(name, 'service')
  const members = Array.isArray(methods)
    ? legacyOperationalMethods(methods)
    : operationalMethods(methods)
  const service = identity<OperationalService<never>>()
  services.set(service, { name, methods: members })
  return service
}

export function defineRegistryService<Request, Response>(
  name: string,
): RegistryService<Request, Response>
export function defineRegistryService<Key extends RegistryKey, Request, Response>(
  name: string,
): RegistryService<Request, Response, Key>
export function defineRegistryService(name: string): EffectService {
  named(name, 'service')
  const service = identity<EffectService>()
  services.set(service, { name, registration: 'selection', methods: [] })
  return service
}

export function defineEventService<Events extends object>(name: string): EventService<Events> {
  named(name, 'service')
  const service = identity<EventService<Events>>()
  services.set(service, { name, registration: 'broadcast', methods: [] })
  return service
}

const sharedNamespaces = new WeakMap<object, IdentityKey>()

export function inCallbackNamespace<Projector extends CallbackProjector>(
  namespace: IdentityKey,
  projector: Projector,
): (...args: Parameters<Projector>) => ReturnType<Projector> {
  if (!isCallbackNamespace(namespace)) throw new TypeError('Expected a callback namespace.')
  if (!validProjector(projector)) throw new TypeError('Expected a synchronous callback projector.')
  const wrapped = (...args: Parameters<Projector>): ReturnType<Projector> =>
    projector(...args) as ReturnType<Projector>
  sharedNamespaces.set(wrapped, namespace)
  return wrapped
}

function validProjector(projector: unknown): projector is CallbackProjector {
  return (
    typeof projector === 'function' &&
    !types.isProxy(projector) &&
    !types.isAsyncFunction(projector) &&
    !types.isGeneratorFunction(projector)
  )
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
    const projectors = new Map<string, CallbackMethodMetadata>()
    for (const [method, descriptor] of Object.entries(Object.getOwnPropertyDescriptors(methods))) {
      named(method, 'method')
      if (method === 'then') throw new TypeError('A callback service cannot expose a then method.')
      const projector: unknown = descriptor.value
      if (!validProjector(projector)) {
        throw new TypeError(`Expected a synchronous callback projector for ${name}.${method}.`)
      }
      projectors.set(method, {
        projector,
        namespace: sharedNamespaces.get(projector) ?? defineIdentityKey(`${name}.${method}`),
      })
    }
    const service = identity<CallbackService<Request, Response, Methods>>()
    services.set(service, { name, registration: 'selection', methods: [], projectors })
    return service
  }
}

export function local<Service extends ServiceAccess>(
  service: Service,
): LocalServiceDependency<Service> {
  serviceMetadata(physicalService(service))
  const dependency = identity<LocalServiceDependency<Service>>()
  locals.set(dependency, service)
  return dependency
}

export function operationTable(service: EffectService, implementation: unknown): OperationTable
export function operationTable(
  service: EffectService,
  implementation: unknown,
  owner: object,
): ProviderOperationTable
export function operationTable(
  service: EffectService,
  implementation: unknown,
  owner?: object,
): ProviderOperationTable {
  const { methods, name } = serviceMetadata(service)
  if (implementation === undefined && methods.length === 0) return new Map()
  if (!implementation || typeof implementation !== 'object' || types.isProxy(implementation)) {
    throw new TypeError(`Expected an operational implementation of ${name}.`)
  }
  const table = new Map<string, Operation | ScopedOperation>()
  for (const method of methods) {
    const descriptor = Object.getOwnPropertyDescriptor(implementation, method)
    if (descriptor && 'value' in descriptor) {
      if (typeof descriptor.value === 'function') {
        const call = descriptor.value as Operation
        table.set(method, (...args) => Reflect.apply(call, implementation, args))
        continue
      }
      const managed = owner && scopedOperation(owner, descriptor.value)
      if (managed) {
        table.set(method, managed)
        continue
      }
    }
    throw new TypeError(`Expected an own method or scoped implementation of ${name}.${method}.`)
  }
  return table
}

export function publishedTable(
  service: EffectService,
  implementation: unknown,
): ReadonlyMap<string, JsonValue> | undefined {
  const { name, published } = serviceMetadata(service)
  if (!published?.length) return
  if (typeof implementation !== 'object' || implementation === null || types.isProxy(implementation)) {
    throw new TypeError(`Expected an implementation with published data for ${name}.`)
  }
  const sealed = new Map<string, JsonValue>()
  for (const member of published) {
    const descriptor = Object.getOwnPropertyDescriptor(implementation, member)
    if (!descriptor || !Object.hasOwn(descriptor, 'value')) {
      throw new TypeError(`Expected an own published JSON property for ${name}.${member}.`)
    }
    sealed.set(member, normalizeJson(descriptor.value))
  }
  return sealed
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
  const dependencies = new Map<EffectService, DependencyMetadata>()
  const grants = new Set<ServiceAccess>()
  for (const mode of ['requires', 'optional'] as const) {
    for (const input of declaration[mode] ?? []) {
      const privateAccess = locals.get(input)
      const reference = privateAccess ?? (input as ServiceAccess)
      const service = physicalService(reference)
      const { name: serviceName } = serviceMetadata(service)
      if (grants.has(reference)) throw new TypeError(`Duplicate dependency ${serviceName} for ${name}.`)
      grants.add(reference)
      const local = privateAccess !== undefined
      const previous = dependencies.get(service)
      if (previous && previous.local !== local) {
        throw new TypeError(`Ambiguous local and global dependency ${serviceName} for ${name}.`)
      }
      const optional = mode === 'optional' && previous?.optional !== false
      dependencies.set(service, { service, local, optional })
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
    if (lookupService(exported as EffectService)) provide(exported as EffectService, 0)
    else {
      const entry = exported as ServiceExport
      provide(entry.service, priorityOf(entry.priority))
    }
  }
  const children = new Set(declaration.children ?? [])
  for (const child of children) componentMetadata(child)
  const reactions = new Map<AnyComponent, { subject: ServiceAccess; index: number }>()
  for (const { component, subject } of declaration.reactions ?? []) {
    const effect = componentMetadata(component)
    const service = physicalService(subject)
    if (reactions.has(component))
      throw new TypeError(`Duplicate reaction component ${effect.name} for ${name}.`)
    if (
      !effect.grants.has(subject) ||
      !effect.dependencies.some(
        (dependency) => dependency.service === service && !dependency.local && !dependency.optional,
      )
    ) {
      throw new TypeError(`Reaction ${effect.name} must require its exact subject service.`)
    }
    for (const grant of effect.grants) {
      if (grant !== subject && physicalService(grant) === service) {
        throw new TypeError(`Reaction ${effect.name} has an alternate grant for its subject service.`)
      }
    }
    reactions.set(component, { subject, index: reactions.size })
  }
  const resources = new Set(declaration.resources ?? [])
  for (const service of resources) {
    if (serviceMetadata(service).registration !== undefined) {
      throw new TypeError('An invocation resource requires an operational service identity.')
    }
  }
  const component = identity<ComponentRef<Config>>()
  components.set(component, {
    name,
    dependencies: [...dependencies.values()],
    grants,
    provisions,
    children,
    reactions,
    resources,
    maxEffects,
    activate: (scope, config) => activate(scope as ScopedActivation<Declaration>, config as Config),
  })
  return component
}
