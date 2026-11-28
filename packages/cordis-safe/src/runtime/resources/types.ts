import type { JsonValue } from '../../model/index.js'
import type { FiberId, Inspection, LifecycleLabel, Runtime, Transition } from '../lifecycle/types.js'

/** The value is the same immutable data published to the managed service. */
export interface ResourceRequest {
  readonly driver: string
  readonly key: string
  readonly slot: string
  readonly token: number
  readonly fiber: FiberId
  readonly value: JsonValue
}

export type ResourceRelease = () => void | Promise<void>
export type ResourceDriver = (request: ResourceRequest) => ResourceRelease | Promise<ResourceRelease>
export type ResourceDrivers = Readonly<Record<string, ResourceDriver>>

type ResourceIdentity = Pick<ResourceRequest, 'driver' | 'token' | 'fiber'>
export type ResourceFailure = ResourceIdentity & {
  readonly phase: 'acquire-failed' | 'leaked'
  readonly message: string
}
export type ResourceOutcome =
  (ResourceIdentity & { readonly phase: 'acquired' | 'released' }) | ResourceFailure

export interface ResourceInspection extends Inspection {
  readonly held: readonly number[]
  readonly released: readonly number[]
  readonly leaked: readonly number[]
  readonly resourceFailures: readonly ResourceFailure[]
}

export interface ResourceTransition extends Transition {
  readonly resource?: ResourceOutcome
}

export interface ResourceRuntime extends Pick<Runtime, 'enabled' | 'read' | 'snapshot'> {
  install(component: string): Promise<FiberId>
  dispose(id: FiberId): Promise<void>
  reset(id: FiberId): Promise<void>
  restart(id: FiberId): Promise<void>
  react(id: FiberId, event: string): Promise<FiberId>
  advance(label?: LifecycleLabel): Promise<ResourceTransition | undefined>
  settle(): Promise<readonly ResourceTransition[]>
  inspect(): ResourceInspection
}
