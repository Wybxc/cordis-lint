import { types } from 'node:util'
import type { EffectService } from './definitions.js'
import {
  protocolMetadata,
  type ActivationOf,
  type AnyServiceProtocol,
  type HostOf,
  type InvocationOf,
  type ServiceProtocolMetadata,
  type StartupOf,
} from './service-protocol.js'

declare const projectionIdentity: unique symbol

type ProjectionPhase = 'invoke' | 'activate' | 'startup'

export interface CapabilityProjection<
  Protocol extends AnyServiceProtocol,
  Invoke extends string,
  Activate extends string,
  Startup extends string = never,
> {
  readonly [projectionIdentity]: (
    rights: readonly [Protocol, Invoke, Activate, Startup],
  ) => readonly [Protocol, Invoke, Activate, Startup]
}

export type AnyCapabilityProjection = { readonly [projectionIdentity]: unknown }
export type ServiceAccess = EffectService | AnyCapabilityProjection

export type ProjectionInvocation<Projection extends AnyCapabilityProjection> =
  Projection extends CapabilityProjection<infer Protocol, infer Invoke, infer _Activate, infer _Startup>
    ? Pick<InvocationOf<Protocol>, Extract<Invoke, keyof InvocationOf<Protocol>>>
    : never

export type ProjectionActivation<
  Projection extends AnyCapabilityProjection,
  Available extends ServiceAccess,
  Resources extends EffectService,
> =
  Projection extends CapabilityProjection<infer Protocol, infer _Invoke, infer Activate, infer _Startup>
    ? Pick<
        ActivationOf<Protocol, Available, Resources>,
        Extract<Activate, keyof ActivationOf<Protocol>>
      >
    : never

export type ProjectionHost<Projection extends AnyCapabilityProjection> =
  Projection extends CapabilityProjection<infer Protocol, infer Invoke, infer _Activate, infer _Startup>
    ? Pick<HostOf<Protocol>, Extract<Invoke, keyof HostOf<Protocol>>>
    : never

export type ProjectionStartup<Projection extends AnyCapabilityProjection> =
  Projection extends CapabilityProjection<infer Protocol, infer _Invoke, infer _Activate, infer Startup>
    ? Pick<StartupOf<Protocol>, Extract<Startup, keyof StartupOf<Protocol>>>
    : never

type ProjectionOptions<Protocol extends AnyServiceProtocol> = {
  readonly invoke?: readonly Extract<keyof InvocationOf<Protocol>, string>[]
  readonly activate?: readonly Extract<keyof ActivationOf<Protocol>, string>[]
  readonly startup?: readonly Extract<keyof StartupOf<Protocol>, string>[]
}

type IsUnion<Value, Whole = Value> = Value extends unknown
  ? [Whole] extends [Value]
    ? false
    : true
  : never

type ExactMemberList<Names> = Names extends readonly string[]
  ? number extends Names['length']
    ? never
    : { readonly [Index in keyof Names]: true extends IsUnion<Names[Index]> ? never : Names[Index] }
  : never

// A runtime subset from a conditional list cannot expose every possible member in its static type.
type ExactOptions<Options> =
  true extends IsUnion<Options>
    ? never
    : {
        readonly [Phase in keyof Options]-?: Phase extends ProjectionPhase
          ? {} extends Pick<Options, Phase>
            ? never
            : true extends IsUnion<Options[Phase]>
              ? never
              : ExactMemberList<Options[Phase]>
          : never
      }

type Selected<Options, Phase extends ProjectionPhase> = [Options] extends [
  {
    readonly [Name in Phase]: readonly (infer Member extends string)[]
  },
]
  ? Member
  : never

interface ProjectionMetadata {
  readonly service: AnyServiceProtocol
  readonly invoke: ReadonlySet<string>
  readonly activate: ReadonlySet<string>
  readonly startup: ReadonlySet<string>
}

const projections = new WeakMap<object, ProjectionMetadata>()

function permissions(
  input: unknown,
  phase: ProjectionPhase,
  protocol: ServiceProtocolMetadata,
): ReadonlySet<string> {
  const members = new Set<string>()
  if (input === undefined) return members
  if (!Array.isArray(input) || types.isProxy(input) || input.length > protocol.members.size) {
    throw new TypeError(`Expected a bounded list of ${phase} member names.`)
  }
  for (let index = 0; index < input.length; index++) {
    const descriptor = Object.getOwnPropertyDescriptor(input, String(index))
    const name: unknown = descriptor && Object.hasOwn(descriptor, 'value') && descriptor.value
    const member = typeof name === 'string' ? protocol.members.get(name) : undefined
    if (
      typeof name !== 'string' ||
      !member ||
      (phase === 'startup' && member.kind !== 'published') ||
      (phase !== 'startup' && member.kind === 'published') ||
      (phase === 'activate' && (member.kind === 'operation' || member.kind === 'catalog-entries'))
    ) {
      throw new TypeError(`Expected a declared ${phase} member name.`)
    }
    if (members.has(name)) throw new TypeError(`Duplicate ${phase} member name.`)
    members.add(name)
  }
  return members
}

/** Selects phase-specific rights on one existing service protocol. */
export function select<
  Protocol extends AnyServiceProtocol,
  const Options extends ProjectionOptions<NoInfer<Protocol>>,
>(
  service: Protocol,
  options: Options,
  ...exact: [Options] extends [ExactOptions<Options>] ? [] : [never]
): CapabilityProjection<
  Protocol,
  Selected<Options, 'invoke'>,
  Selected<Options, 'activate'>,
  Selected<Options, 'startup'>
>
export function select(service: AnyServiceProtocol, options: unknown): AnyCapabilityProjection {
  const protocol = protocolMetadata(service)
  if (!protocol) throw new TypeError('Expected a service protocol to select from.')
  if (!options || typeof options !== 'object' || types.isProxy(options)) {
    throw new TypeError('Expected plain capability projection options.')
  }
  const prototype: unknown = Object.getPrototypeOf(options)
  if (prototype !== null && prototype !== Object.prototype) {
    throw new TypeError('Expected plain capability projection options.')
  }
  for (const field of Reflect.ownKeys(options)) {
    const property = Object.getOwnPropertyDescriptor(options, field)
    if (
      (field !== 'invoke' && field !== 'activate' && field !== 'startup') ||
      !property ||
      !Object.hasOwn(property, 'value')
    ) {
      throw new TypeError('Expected own lists of projection member names.')
    }
  }
  const invoke = permissions(
    Object.getOwnPropertyDescriptor(options, 'invoke')?.value,
    'invoke',
    protocol,
  )
  const activate = permissions(
    Object.getOwnPropertyDescriptor(options, 'activate')?.value,
    'activate',
    protocol,
  )
  const startup = permissions(
    Object.getOwnPropertyDescriptor(options, 'startup')?.value,
    'startup',
    protocol,
  )
  const projection = Object.freeze(Object.create(null)) as AnyCapabilityProjection
  projections.set(projection, { service, invoke, activate, startup })
  return projection
}

export function projectionMetadata(reference: object): ProjectionMetadata | undefined {
  return projections.get(reference)
}

export function physicalService(reference: ServiceAccess): EffectService {
  return projectionMetadata(reference)?.service ?? (reference as EffectService)
}
