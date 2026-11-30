import type { ServiceAccess } from './projection.js'
import { types } from 'node:util'
import type {
  ImmutableData,
  MultisetObservation,
  PriorityContribution,
  PriorityObservation,
} from './data-catalog.js'
import type {
  CallbackProjector,
  CallbackRegistration,
  EffectService,
  EmissionResult,
  EventHandler,
  RegistryHandler,
} from './definitions.js'
import {
  isOrderedContinuations,
  type ExecutableHandler,
  type ExecutableOrder,
  type OrderedContinuations,
} from './executable.js'
import {
  defineIdentityKey,
  isCallbackNamespace,
  type CallbackNamespace,
  type IdentityKey,
  type RegistryKey,
} from './key-space.js'
import {
  isMethodDescriptor,
  method,
  type MethodDescriptor,
  type MethodSignature,
} from './operational.js'
import type { DispatchResult } from './runtime.js'

export { method as operation }

declare const executableType: unique symbol
declare const callbackType: unique symbol
declare const callbackCatalogType: unique symbol
declare const catalogEntriesType: unique symbol
declare const multicastType: unique symbol
declare const dataType: unique symbol
declare const publishedType: unique symbol
declare const protocolType: unique symbol
declare const activationAuthority: unique symbol

export interface ExecutableDescriptor<Keys extends readonly RegistryKey[], Input, Output> {
  readonly [executableType]: readonly [Keys, Input, Output]
}

export interface CallbackDescriptor<Keys extends readonly RegistryKey[], Input, Output> {
  readonly [callbackType]: readonly [Keys, Input, Output]
}

export interface CatalogedCallbackDescriptor<
  Keys extends readonly RegistryKey[],
  Input,
  Output,
  Value,
> {
  readonly [callbackCatalogType]: readonly [Keys, Input, Output, Value]
}

export interface CatalogEntriesDescriptor<Value> {
  readonly [catalogEntriesType]: Value
}

export interface MulticastDescriptor<Payload> {
  readonly [multicastType]: Payload
}

type DataPolicy = 'priority' | 'multiset'

export interface DataMemberDescriptor<
  Keys extends readonly RegistryKey[],
  Value,
  Policy extends DataPolicy,
> {
  readonly [dataType]: readonly [Keys, Value, Policy]
}

/** A deeply immutable JSON observation supplied once when the provider is staged. */
export interface PublishedDescriptor<Value> {
  readonly [publishedType]: Value
}

type AnyCallback = CallbackDescriptor<readonly RegistryKey[], unknown, unknown>
type AnyCatalogedCallback = CatalogedCallbackDescriptor<
  readonly RegistryKey[],
  unknown,
  unknown,
  unknown
>
type AnyMulticast = MulticastDescriptor<unknown>
type AnyOperation = MethodDescriptor<MethodSignature>
type AnyDataMember = DataMemberDescriptor<readonly RegistryKey[], unknown, DataPolicy>
type AnyExecutable = ExecutableDescriptor<readonly RegistryKey[], unknown, unknown>
type ActivatableDescriptor =
  AnyCallback | AnyCatalogedCallback | AnyMulticast | AnyDataMember | AnyExecutable
type ManagedDescriptor = ActivatableDescriptor | CatalogEntriesDescriptor<unknown>
type AnyPublished = PublishedDescriptor<unknown>
type MemberDescriptor = ManagedDescriptor | AnyOperation | AnyPublished

type MemberName<Name> = Name extends string | number
  ? {} extends Record<Name, unknown>
    ? never
    : `${Name}` extends '' | 'then'
      ? never
      : `${Name}`
  : never

type IsUnion<Value, Whole = Value> = Value extends unknown
  ? [Whole] extends [Value]
    ? false
    : true
  : never

type MemberTable<Members> = {
  readonly [Name in keyof Members]-?: [MemberName<Name>] extends [never]
    ? never
    : true extends IsUnion<Members[Name]>
      ? never
      : MemberDescriptor
}

// The runtime snapshots precisely one table. Its facade cannot implement open or conditional keys.
type CompleteMembers<Members> = true extends IsUnion<Members> ? never : MemberTable<Members>

export interface ServiceProtocol<Members = unknown> extends EffectService {
  readonly [protocolType]: (members: Members) => Members
}

export type AnyServiceProtocol = EffectService & { readonly [protocolType]: unknown }

type MembersOf<Protocol> = Protocol extends ServiceProtocol<infer Members> ? Members : never

type PriorityDescriptor = DataMemberDescriptor<readonly RegistryKey[], unknown, 'priority'>

export type ProtocolPriorities<Protocol extends AnyServiceProtocol> = {
  readonly [
    Name in keyof MembersOf<Protocol> as MembersOf<Protocol>[Name] extends PriorityDescriptor
      ? MemberName<Name>
      : never
  ]: MembersOf<Protocol>[Name]
}

export type AsyncOperationProtocol<Protocol extends AnyServiceProtocol> =
  keyof MembersOf<Protocol> extends never
    ? never
    : MembersOf<Protocol>[keyof MembersOf<Protocol>] extends MethodDescriptor<
          (...args: never[]) => Promise<unknown>
        >
      ? Protocol
      : never

export type ProtocolOperationsOf<Protocol extends AnyServiceProtocol> = {
  readonly [
    Name in keyof MembersOf<Protocol> as MembersOf<Protocol>[Name] extends AnyOperation
      ? MemberName<Name>
      : never
  ]: MembersOf<Protocol>[Name] extends MethodDescriptor<infer Signature> ? Signature : never
}

export type StartupOf<Protocol extends AnyServiceProtocol> = {
  readonly [
    Name in keyof MembersOf<Protocol> as MembersOf<Protocol>[Name] extends AnyPublished
      ? MemberName<Name>
      : never
  ]: MembersOf<Protocol>[Name] extends PublishedDescriptor<infer Value> ? ImmutableData<Value> : never
}

export type ProviderOf<Protocol extends AnyServiceProtocol> = ProtocolOperationsOf<Protocol> &
  StartupOf<Protocol>

type RegistrationMember<Member, Available extends ServiceAccess, Resources extends EffectService> =
  Member extends ExecutableDescriptor<infer Keys, infer Input, infer Output>
    ? (
        ...args: [
          ...keys: Keys,
          order: ExecutableOrder,
          body: ExecutableHandler<Input, Output, Available, Resources>,
        ]
      ) => void
    : Member extends CatalogedCallbackDescriptor<infer Keys, infer Input, infer Output, infer Value>
      ? (
          ...args: [
            ...keys: Keys,
            contribution: {
              readonly value: ImmutableData<Value>
              readonly handle: RegistryHandler<Input, Output, Available, Resources>
            },
          ]
        ) => void
      : Member extends CallbackDescriptor<infer Keys, infer Input, infer Output>
        ? (
            ...args: [...keys: Keys, handler: RegistryHandler<Input, Output, Available, Resources>]
          ) => void
        : Member extends MulticastDescriptor<infer Payload>
          ? (handler: EventHandler<Payload, Available, Resources>) => void
          : Member extends DataMemberDescriptor<infer Keys, infer Value, infer Policy>
            ? (
                ...args: [
                  ...keys: Keys,
                  contribution: Policy extends 'priority'
                    ? PriorityContribution<Value>
                    : ImmutableData<Value>,
                ]
              ) => void
            : never

export type ActivationOf<
  Protocol extends AnyServiceProtocol,
  Available extends ServiceAccess = Protocol,
  Resources extends EffectService = never,
> = {
  readonly [
    Name in keyof MembersOf<Protocol> as MembersOf<Protocol>[Name] extends ActivatableDescriptor
      ? MemberName<Name>
      : never
  ]: RegistrationMember<MembersOf<Protocol>[Name], Available, Resources>
} & {
  readonly [activationAuthority]: (
    available: Available,
    resources: Resources,
  ) => readonly [Available, Resources]
}

type HostMember<Member> =
  Member extends ExecutableDescriptor<infer Keys, infer Input, infer Output>
    ? (...args: [...keys: Keys, input: Input]) => Promise<DispatchResult<Output>>
    : Member extends
          | CallbackDescriptor<infer Keys, infer Input, infer Output>
          | CatalogedCallbackDescriptor<infer Keys, infer Input, infer Output, unknown>
      ? (...args: [...keys: Keys, input: Input]) => Promise<DispatchResult<Output>>
      : Member extends MulticastDescriptor<infer Payload>
        ? (payload: Payload) => Promise<EmissionResult>
        : Member extends DataMemberDescriptor<infer Keys, infer Value, infer Policy>
          ? (
              ...keys: Keys
            ) => Promise<
              Policy extends 'priority' ? PriorityObservation<Value> : MultisetObservation<Value>
            >
          : Member extends CatalogEntriesDescriptor<infer Value>
            ? () => Promise<MultisetObservation<Value>>
            : never

export type ProtocolCallbacks<Protocol extends AnyServiceProtocol> = {
  readonly [
    Name in keyof MembersOf<Protocol> as MembersOf<Protocol>[Name] extends
      AnyCallback | AnyCatalogedCallback
      ? MemberName<Name>
      : never
  ]: MembersOf<Protocol>[Name] extends
    | CallbackDescriptor<infer Keys, infer Input, infer Output>
    | CatalogedCallbackDescriptor<infer Keys, infer Input, infer Output, unknown>
    ? { readonly keys: Keys; readonly input: Input; readonly output: Output }
    : never
}

export type HostOf<Protocol extends AnyServiceProtocol> = {
  readonly [
    Name in keyof MembersOf<Protocol> as MembersOf<Protocol>[Name] extends ManagedDescriptor
      ? MemberName<Name>
      : never
  ]: HostMember<MembersOf<Protocol>[Name]>
}

export type InvocationOf<Protocol extends AnyServiceProtocol> = ProtocolOperationsOf<Protocol> &
  HostOf<Protocol>

export interface CallbackOptions<Keys extends readonly RegistryKey[], Input, Output> {
  readonly key?: (...keys: Keys) => RegistryKey | CallbackRegistration
  readonly namespace?: CallbackNamespace<NoInfer<Input>, NoInfer<Output>>
}

interface CallbackSpec {
  readonly namespace?: IdentityKey
  readonly projector?: CallbackProjector
  readonly cataloged?: true
}

export type ProtocolMember =
  | { readonly kind: 'executable'; readonly namespace: IdentityKey }
  | { readonly kind: 'operation' }
  | { readonly kind: 'published' }
  | { readonly kind: 'catalog-entries'; readonly namespace: IdentityKey }
  | ({ readonly kind: 'callback'; readonly namespace: IdentityKey } & CallbackSpec)
  | { readonly kind: 'multicast'; readonly namespace: IdentityKey }
  | { readonly kind: 'data'; readonly namespace: IdentityKey; readonly policy: DataPolicy }

export interface ServiceProtocolMetadata {
  readonly name: string
  readonly members: ReadonlyMap<string, ProtocolMember>
}

const executableDescriptors = new WeakSet<object>()
const publishedDescriptors = new WeakSet<object>()
const callbackSpecs = new WeakMap<object, CallbackSpec>()
const catalogEntries = new WeakMap<object, IdentityKey>()
const multicastDescriptors = new WeakSet<object>()
const dataDescriptors = new WeakMap<object, DataPolicy>()
const protocols = new WeakMap<object, ServiceProtocolMetadata>()

function identity<Value extends object>(): Value {
  return Object.freeze(Object.create(null)) as Value
}

export function ownData(input: unknown, subject: string): ReadonlyMap<string, unknown> {
  if (typeof input !== 'object' || input === null || types.isProxy(input)) {
    throw new TypeError(`Expected a plain ${subject} object.`)
  }
  const prototype: unknown = Object.getPrototypeOf(input)
  if (prototype !== Object.prototype && prototype !== null) {
    throw new TypeError(`Expected a plain ${subject} object.`)
  }
  const entries = new Map<string, unknown>()
  for (const key of Reflect.ownKeys(input)) {
    if (typeof key !== 'string') throw new TypeError(`Expected string keys for ${subject}.`)
    const property = Object.getOwnPropertyDescriptor(input, key)
    if (!property?.enumerable || !Object.hasOwn(property, 'value')) {
      throw new TypeError(`Expected own enumerable data properties for ${subject}.`)
    }
    entries.set(key, property.value)
  }
  return entries
}

export function executable<Keys extends readonly RegistryKey[], Input, Output>(
  policy: OrderedContinuations,
): ExecutableDescriptor<Keys, Input, Output> {
  if (!isOrderedContinuations(policy)) throw new TypeError('Expected an executable member policy.')
  const descriptor = identity<ExecutableDescriptor<Keys, Input, Output>>()
  executableDescriptors.add(descriptor)
  return descriptor
}

function callbackSpec(options: unknown): CallbackSpec {
  let namespace: IdentityKey | undefined
  let projector: CallbackProjector | undefined
  if (options !== undefined) {
    for (const [name, value] of ownData(options, 'callback options')) {
      if (name === 'namespace' && isCallbackNamespace(value)) {
        namespace = value
      } else if (
        name === 'key' &&
        typeof value === 'function' &&
        !types.isProxy(value) &&
        !types.isAsyncFunction(value) &&
        !types.isGeneratorFunction(value)
      ) {
        projector = value as CallbackProjector
      } else {
        throw new TypeError(`Invalid callback option ${name}.`)
      }
    }
  }
  return {
    ...(namespace === undefined ? {} : { namespace }),
    ...(projector === undefined ? {} : { projector }),
  }
}

export function callback<Keys extends readonly RegistryKey[], Input, Output>(
  options?: CallbackOptions<Keys, Input, Output>,
): CallbackDescriptor<Keys, Input, Output> {
  const descriptor = identity<CallbackDescriptor<Keys, Input, Output>>()
  callbackSpecs.set(descriptor, callbackSpec(options))
  return descriptor
}

/** Both members observe registrations in one private namespace. */
export function catalogedCallback<Keys extends readonly RegistryKey[], Input, Output, Value>(
  options?: Pick<CallbackOptions<Keys, Input, Output>, 'key'>,
): {
  readonly callback: CatalogedCallbackDescriptor<Keys, Input, Output, Value>
  readonly entries: CatalogEntriesDescriptor<Value>
} {
  const spec = callbackSpec(options)
  const descriptor = identity<CatalogedCallbackDescriptor<Keys, Input, Output, Value>>()
  if (spec.namespace) throw new TypeError('A cataloged callback requires its own namespace.')
  const namespace = defineIdentityKey('cataloged callback')
  const entries = identity<CatalogEntriesDescriptor<Value>>()
  callbackSpecs.set(descriptor, { ...spec, namespace, cataloged: true })
  catalogEntries.set(entries, namespace)
  return Object.freeze({ callback: descriptor, entries })
}

export function multicast<Payload>(): MulticastDescriptor<Payload> {
  const descriptor = identity<MulticastDescriptor<Payload>>()
  multicastDescriptors.add(descriptor)
  return descriptor
}

function dataMember<Keys extends readonly RegistryKey[], Value, Policy extends DataPolicy>(
  policy: Policy,
): DataMemberDescriptor<Keys, Value, Policy> {
  const descriptor = identity<DataMemberDescriptor<Keys, Value, Policy>>()
  dataDescriptors.set(descriptor, policy)
  return descriptor
}

export function priorityRegister<Keys extends readonly RegistryKey[], Value>(): DataMemberDescriptor<
  Keys,
  Value,
  'priority'
> {
  return dataMember('priority')
}

export function multiset<Keys extends readonly RegistryKey[], Value>(): DataMemberDescriptor<
  Keys,
  Value,
  'multiset'
> {
  return dataMember('multiset')
}

export function published<Value>(): PublishedDescriptor<Value> {
  const descriptor = identity<PublishedDescriptor<Value>>()
  publishedDescriptors.add(descriptor)
  return descriptor
}

function buildProtocol<Members>(
  name: string,
  members: unknown,
  inherited?: ServiceProtocolMetadata['members'],
): ServiceProtocol<Members> {
  if (typeof name !== 'string' || name.trim() === '') throw new TypeError('Expected a protocol name.')
  const definitions = new Map(inherited)
  for (const [member, descriptor] of ownData(members, 'protocol members')) {
    if (!member.trim() || member === 'then') throw new TypeError(`Invalid protocol member ${member}.`)
    if (definitions.has(member)) throw new TypeError(`Protocol member ${member} is already defined.`)
    if (typeof descriptor !== 'object' || descriptor === null) {
      throw new TypeError(`Expected a protocol descriptor for ${member}.`)
    }
    const spec = callbackSpecs.get(descriptor)
    const catalog = catalogEntries.get(descriptor)
    const policy = dataDescriptors.get(descriptor)
    if (isMethodDescriptor(descriptor)) {
      definitions.set(member, { kind: 'operation' })
    } else if (publishedDescriptors.has(descriptor)) {
      definitions.set(member, { kind: 'published' })
    } else if (spec) {
      const namespace = spec.namespace ?? defineIdentityKey(member)
      definitions.set(member, { ...spec, kind: 'callback', namespace })
    } else if (catalog) {
      definitions.set(member, { kind: 'catalog-entries', namespace: catalog })
    } else if (executableDescriptors.has(descriptor)) {
      definitions.set(member, { kind: 'executable', namespace: defineIdentityKey(member) })
    } else if (multicastDescriptors.has(descriptor)) {
      definitions.set(member, { kind: 'multicast', namespace: defineIdentityKey(member) })
    } else if (policy) {
      definitions.set(member, { kind: 'data', policy, namespace: defineIdentityKey(member) })
    } else {
      throw new TypeError(`Expected a protocol descriptor for ${member}.`)
    }
  }
  const catalogs = new Set<IdentityKey>()
  for (const definition of definitions.values()) {
    if (definition.kind !== 'callback' || !definition.cataloged) continue
    if (catalogs.has(definition.namespace))
      throw new TypeError('A protocol has more than one writer for a callback catalog.')
    catalogs.add(definition.namespace)
  }
  for (const definition of definitions.values()) {
    if (definition.kind === 'catalog-entries' && !catalogs.has(definition.namespace))
      throw new TypeError('A callback catalog requires its associated registration member.')
  }
  const protocol = identity<ServiceProtocol<Members>>()
  protocols.set(protocol, { name, members: definitions })
  return protocol
}

export function defineService<const Members extends object>(
  name: string,
  members: Members & CompleteMembers<NoInfer<Members>>,
): ServiceProtocol<Members> {
  return buildProtocol(name, members)
}

export { defineService as defineProtocol }

type NonOverlappingMembers<Members, Base> = {
  [Name in keyof Members]: MemberName<Name> extends MemberName<keyof Base> ? never : Members[Name]
}

/** An extension declares a new service reference. The base and its installed generations are unchanged. */
export function extendProtocol<Base extends AnyServiceProtocol, const Members extends object>(
  base: Base,
  name: string,
  members: Members &
    CompleteMembers<NoInfer<Members>> &
    NonOverlappingMembers<NoInfer<Members>, MembersOf<Base>>,
): ServiceProtocol<MembersOf<Base> & Members> {
  const metadata = protocolMetadata(base)
  if (!metadata) throw new TypeError('Expected a base service protocol.')
  return buildProtocol(name, members, metadata.members)
}

export function protocolMetadata(service: unknown): ServiceProtocolMetadata | undefined {
  return typeof service === 'object' && service !== null ? protocols.get(service) : undefined
}
