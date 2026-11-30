import {
  componentMetadata,
  serviceMetadata,
  type ComponentMetadata,
  type ComponentRef,
} from './definitions.js'
import {
  defaultRealm,
  dependencyLane,
  ownLane,
  peekOwnLane,
  realmMetadata,
  resolveLane,
  type Lane,
  type Realm,
} from './realm.js'
import type { RealmPlacement } from './admission.js'
import { physicalService, projectionMetadata } from './projection.js'
import type { StartupTicketAction } from './startup.js'
import type {
  ChronologicalLifecycleEvent,
  TraceDataOwnership,
  TraceDeriveProvision,
  TraceGroupedDeriveProvision,
} from './chronological-trace.js'
import type { InvocationAction } from './trace.js'

type Component = ComponentRef<never>

type TraceDependency = readonly [service: number, local: boolean, optional: boolean]
type TraceProvision = readonly [service: number, priority: number | null]

export type LifecycleTraceBinding = readonly [service: number, generation: number]

export type LifecycleTraceView = readonly LifecycleTraceBinding[]

export type LifecycleTraceResource = 'registry' | 'data' | 'sync-resource' | 'startup'

export interface LifecycleTraceTimer {
  readonly mode: 'timeout' | 'interval'
  readonly delay: number
}

export type LifecycleTraceDispatchMode = 'selection' | 'broadcast' | 'ordered'

export type LifecycleTraceSelectionResult = 'value' | 'absent' | 'conflict'

export interface LifecycleProjectionAuthority {
  readonly projection: number
  readonly member: number
}

export type LifecycleTraceInvocationAction =
  | Exclude<InvocationAction, { kind: 'ack' | 'call-start' }>
  | (Extract<InvocationAction, { kind: 'call-start' }> & {
      readonly authority?: LifecycleProjectionAuthority
    })
  | { readonly kind: 'scope-closed' }

interface RouteOrigin {
  readonly caller: number
  readonly work: number
}

export type LifecycleTraceIdentityProbe =
  | { readonly kind: 'realm'; readonly realm: Realm }
  | { readonly kind: 'placement'; readonly realm: Realm; readonly component: Component }
  | { readonly kind: 'lane'; readonly realm: Realm; readonly service: Lane['service'] }

export type LifecycleTraceEvent =
  | {
      readonly kind: 'realm'
      readonly realm: number
      readonly imports: readonly {
        readonly protocol: number
        readonly from: number
        readonly allow?: readonly (number | null)[]
      }[]
    }
  | { readonly kind: 'lane'; readonly lane: number; readonly realm: number; readonly protocol: number }
  | {
      readonly kind: 'realm-placement'
      readonly component: number
      readonly realm: number
      readonly definition: number
    }
  | { readonly kind: 'realm-admit'; readonly roots: readonly number[] }
  | {
      readonly kind: 'declare'
      readonly component: number
      readonly budget: number
      readonly dependencies: readonly TraceDependency[]
      readonly provisions: readonly TraceProvision[]
      readonly children: readonly number[]
      readonly reactions?: readonly {
        readonly component: number
        readonly service: number
        readonly projection?: number
      }[]
      readonly resources: readonly number[]
      readonly published?: readonly (readonly [service: number, members: readonly number[]])[]
      readonly projectionGrants?: {
        readonly projections: readonly number[]
        readonly bases: readonly number[]
      }
    }
  | {
      readonly kind: 'projection'
      readonly projection: number
      readonly service: number
      readonly activate: readonly number[]
      readonly invoke: readonly number[]
      readonly startup?: readonly number[]
    }
  | {
      readonly kind: 'snapshot-seal'
      readonly generation: number
      readonly service: number
      readonly member: number
      readonly value: string
    }
  | {
      readonly kind: 'snapshot-read'
      readonly generation: number
      readonly job: number
      readonly provider: number
      readonly service: number
      readonly member: number
      readonly value: string
      readonly authority?: LifecycleProjectionAuthority
    }
  | {
      readonly kind: 'projection-observe'
      readonly service: number
      readonly result: LifecycleTraceSelectionResult
      readonly generation?: number
      readonly authority?: LifecycleProjectionAuthority
      readonly realm?: number
    }
  | {
      readonly kind: 'root'
      readonly instance: number
      readonly component: number
      readonly root: number
      readonly realm?: number
    }
  | {
      readonly kind: 'attach-reaction'
      readonly owner: number
      readonly subject: number
      readonly service: number
      readonly edge: number
      readonly component: number
      readonly instance: number
    }
  | {
      readonly kind: 'request'
      readonly instance: number
      readonly action: 'restart' | 'dispose'
    }
  | {
      readonly kind: 'begin'
      readonly instance: number
      readonly generation: number
      readonly view: LifecycleTraceView
    }
  | {
      readonly kind: 'startup-job'
      readonly generation: number
      readonly job: number
      readonly mode: 'legacy' | 'scope'
    }
  | { readonly kind: 'startup-job-start'; readonly generation: number; readonly job: number }
  | {
      readonly kind: 'startup-lease'
      readonly generation: number
      readonly job: number
      readonly ticket: number
      readonly token: number
    }
  | {
      readonly kind: 'startup-provide'
      readonly generation: number
      readonly job: number
      readonly service: number
    }
  | {
      readonly kind: 'startup-job-end'
      readonly generation: number
      readonly job: number
      readonly successful: boolean
    }
  | { readonly kind: 'effect'; readonly generation: number }
  | {
      readonly kind: 'effect-end'
      readonly generation: number
      readonly successful: boolean
    }
  | {
      readonly kind: 'provide'
      readonly generation: number
      readonly service: number
      readonly asynchronous: boolean
      readonly derive?: TraceGroupedDeriveProvision
    }
  | {
      readonly kind: 'spawn'
      readonly generation: number
      readonly instance: number
      readonly component: number
      readonly slot: number
    }
  | {
      readonly kind: 'own'
      readonly generation: number
      readonly token: number
      readonly resource: LifecycleTraceResource
      readonly timer?: LifecycleTraceTimer
      readonly binding?: LifecycleTraceBinding
      readonly position?: number
      readonly priority?: number
      readonly orderKey?: string
      readonly authority?: LifecycleProjectionAuthority
    }
  | {
      readonly kind: 'fault' | 'starting' | 'startup-done' | 'publish' | 'clean' | 'finish'
      readonly generation: number
    }
  | {
      readonly kind: 'close'
      readonly generation: number
      readonly generations: readonly number[]
    }
  | {
      readonly kind: 'route'
      readonly request: number
      readonly caller: number | null
      readonly work: number | null
      readonly service: number
      readonly mode: LifecycleTraceDispatchMode
      readonly result: LifecycleTraceSelectionResult
      readonly generation?: number
      readonly authority?: LifecycleProjectionAuthority
      readonly realm?: number
    }
  | {
      readonly kind: 'select'
      readonly request: number
      readonly position: number
      readonly result: LifecycleTraceSelectionResult
      readonly registrations: readonly number[]
    }
  | { readonly kind: 'route-end'; readonly request: number; readonly successful: boolean }
  | {
      readonly kind: 'call'
      readonly request: number
      readonly call: number
      readonly owner: number
      readonly registry: number
      readonly registration: number
      readonly pins: readonly number[]
    }
  | {
      readonly kind: 'timer-call'
      readonly timer: number
      readonly call: number
      readonly owner: number
      readonly registry: number
      readonly pins: readonly number[]
      readonly providers: LifecycleTraceView
      readonly ancestors: readonly number[]
      readonly resources: readonly number[]
    }
  | {
      readonly kind: 'provider-call'
      readonly parent: number
      readonly work: number
      readonly call: number
      readonly service: number
      readonly generation: number
      readonly pins: readonly number[]
    }
  | {
      readonly kind: 'ordered-enter' | 'ordered-discard'
      readonly request: number
      readonly index: number
      readonly call: number
    }
  | {
      readonly kind: 'ordered-next'
      readonly request: number
      readonly index: number
      readonly call: number
      readonly work: number
    }
  | {
      readonly kind: 'ordered-next-refused'
      readonly request: number
      readonly index: number
      readonly call: number
      /** The work ticket reserved by the earlier use. */
      readonly work: number
    }
  | {
      readonly kind: 'local-scope'
      readonly parent: number
      readonly work: number
      readonly call: number
    }
  | {
      readonly kind: 'invocation'
      readonly call: number
      readonly action: LifecycleTraceInvocationAction
    }
  | {
      readonly kind: 'startup'
      readonly generation: number
      readonly ticket: number
      readonly action: StartupTicketAction
    }
  | { readonly kind: 'ack'; readonly call: number }
  | { readonly kind: 'claim' | 'undo'; readonly generation: number; readonly token: number }
  | { readonly kind: 'remove'; readonly instance: number }

type DeclarationFrame =
  | { readonly reference: Component }
  | { readonly component: number; readonly metadata: ComponentMetadata; readonly reference: Component }

/** Captures scheduler facts by identity. Pulling a batch leaves subsequent identities intact. */
export class LifecycleTrace {
  readonly #components = new WeakMap<Realm, WeakMap<Component, number>>()
  readonly #services = new WeakMap<Lane, number>()
  readonly #realms = new WeakMap<Realm, number>()
  readonly #protocols = new WeakMap<Lane['service'], number>()
  readonly #definitions = new WeakMap<Component, number>()
  readonly #projections = new WeakMap<object, WeakMap<Lane, number>>()
  readonly #members = new WeakMap<object, Map<string, number>>()
  readonly #positions = new WeakMap<object, Map<string, number>>()
  #nextRequest = 0
  #nextComponent = 0
  #nextService = 0
  #nextRealm = 0
  #nextProtocol = 0
  #nextDefinition = 0
  #nextProjection = 0
  #events: LifecycleTraceEvent[] = []
  #recorded = 0

  constructor(readonly observe?: (event: ChronologicalLifecycleEvent) => void) {}

  peekIdentity(probe: LifecycleTraceIdentityProbe): number | undefined {
    switch (probe.kind) {
      case 'realm':
        return this.#realms.get(probe.realm)
      case 'placement':
        return this.#components.get(probe.realm)?.get(probe.component)
      case 'lane': {
        const lane = peekOwnLane(probe.realm, probe.service)
        return lane && this.#services.get(lane)
      }
    }
  }

  #protocol(reference: Lane['service']): number {
    const known = this.#protocols.get(reference)
    if (known !== undefined) return known
    const id = this.#nextProtocol++
    this.#protocols.set(reference, id)
    return id
  }

  realm(reference: Realm): number | undefined {
    if (reference === defaultRealm) return undefined
    const pending: { reference: Realm; upstream: boolean }[] = [{ reference, upstream: false }]
    while (pending.length > 0) {
      const frame = pending.pop()!
      if (this.#realms.has(frame.reference)) continue
      const { imports } = realmMetadata(frame.reference)
      if (!frame.upstream) {
        pending.push({ reference: frame.reference, upstream: true })
        const sources = [...imports.values()]
        for (let index = sources.length - 1; index >= 0; index--) {
          pending.push({ reference: sources[index].from, upstream: false })
        }
        continue
      }
      const realm = this.#nextRealm++
      this.#realms.set(frame.reference, realm)
      this.emit({
        kind: 'realm',
        realm,
        imports: [...imports].map(([protocol, { from, lane, declaredAllow }]) => ({
          protocol: this.#protocol(protocol),
          from: this.#realms.get(from)!,
          ...(declaredAllow && {
            allow: [...declaredAllow].map((ref) =>
              projectionMetadata(ref) ? this.#projection(ref, lane) : null,
            ),
          }),
        })),
      })
    }
    return this.#realms.get(reference)
  }

  service(reference: Lane): number {
    const known = this.#services.get(reference)
    if (known !== undefined) return known
    const realm = this.realm(reference.realm)
    const service = this.#nextService++
    this.#services.set(reference, service)
    if (realm !== undefined) {
      this.emit({ kind: 'lane', lane: service, realm, protocol: this.#protocol(reference.service) })
    }
    return service
  }

  admit(placements: readonly RealmPlacement[]): void {
    const roots = new Set<number>()
    for (const { component, realm } of placements) {
      if (realm !== defaultRealm) roots.add(this.component(component, realm))
    }
    if (roots.size > 0) this.emit({ kind: 'realm-admit', roots: [...roots] })
  }

  member(service: object, name: string): number {
    let members = this.#members.get(service)
    if (!members) {
      members = new Map()
      this.#members.set(service, members)
    }
    const known = members.get(name)
    if (known !== undefined) return known
    const member = members.size
    members.set(name, member)
    return member
  }

  #projection(reference: object, lane: Lane): number {
    let projected = this.#projections.get(reference)
    if (!projected) this.#projections.set(reference, (projected = new WeakMap()))
    const known = projected.get(lane)
    if (known !== undefined) return known
    const { activate, invoke, startup } = projectionMetadata(reference)!
    const projection = this.#nextProjection++
    projected.set(lane, projection)
    this.emit({
      kind: 'projection',
      projection,
      service: this.service(lane),
      activate: [...activate].map((member) => this.member(lane, member)),
      invoke: [...invoke].map((member) => this.member(lane, member)),
      ...(startup.size && { startup: [...startup].map((member) => this.member(lane, member)) }),
    })
    return projection
  }

  authority(reference: object, name: string, lane: Lane): LifecycleProjectionAuthority {
    return Object.freeze({
      projection: this.#projection(reference, lane),
      member: this.member(lane, name),
    })
  }

  position(registry: object, canonical: string): number {
    let positions = this.#positions.get(registry)
    if (!positions) {
      positions = new Map()
      this.#positions.set(registry, positions)
    }
    const known = positions.get(canonical)
    if (known !== undefined) return known
    const position = positions.size
    positions.set(canonical, position)
    return position
  }

  route(
    service: Lane,
    mode: LifecycleTraceDispatchMode,
    result: LifecycleTraceSelectionResult,
    generation?: number,
    origin?: RouteOrigin,
    authority?: LifecycleProjectionAuthority,
    realm?: number,
  ): number {
    const request = this.#nextRequest++
    this.emit({
      kind: 'route',
      request,
      caller: origin?.caller ?? null,
      work: origin?.work ?? null,
      service: this.service(service),
      mode,
      result,
      ...(generation !== undefined && { generation }),
      ...(authority && { authority }),
      ...(realm !== undefined && { realm }),
    })
    return request
  }

  invocation(
    call: number,
    action: InvocationAction,
    authority?: LifecycleProjectionAuthority,
    joined = true,
  ): void {
    const event: LifecycleTraceEvent = {
      kind: 'invocation',
      call,
      action:
        action.kind === 'ack'
          ? { kind: 'scope-closed' }
          : action.kind === 'call-start' && authority
            ? { ...action, authority }
            : action,
    }
    if (joined) this.emit(event)
    else this.record(event)
  }

  component(reference: Component, realm: Realm): number {
    const realmId = this.realm(realm)
    let placed = this.#components.get(realm)
    if (!placed) this.#components.set(realm, (placed = new WeakMap()))
    const known = placed.get(reference)
    if (known !== undefined) return known
    // Children are declared before the row that references them. The worklist
    // keeps a deep but admitted declaration graph off the host call stack.
    const pending: DeclarationFrame[] = [{ reference }]
    while (pending.length) {
      const frame = pending.pop()!
      if ('metadata' in frame) {
        const { component, metadata, reference } = frame
        const projections: number[] = []
        const bases: number[] = []
        const local = new Set(
          metadata.dependencies
            .filter((dependency) => dependency.local)
            .map((dependency) => dependency.service),
        )
        const laneOf = (service: Lane['service']) =>
          local.has(service) ? ownLane(realm, service) : dependencyLane(realm, service)
        for (const reference of metadata.grants) {
          if (projectionMetadata(reference))
            projections.push(this.#projection(reference, laneOf(physicalService(reference))))
        }
        if (projections.length > 0) {
          for (const reference of metadata.grants) {
            if (!projectionMetadata(reference))
              bases.push(this.service(laneOf(physicalService(reference))))
          }
        }
        const published: (readonly [service: number, members: readonly number[]])[] = []
        for (const service of metadata.provisions.keys()) {
          const members = serviceMetadata(service).published
          if (members?.length) {
            const lane = ownLane(realm, service)
            published.push([this.service(lane), members.map((name) => this.member(lane, name))])
          }
        }
        const declaration: LifecycleTraceEvent = {
          kind: 'declare',
          component,
          budget: metadata.maxEffects,
          dependencies: metadata.dependencies.map(({ service, local, optional }) => [
            this.service(laneOf(service)),
            local,
            optional,
          ]),
          provisions: [...metadata.provisions].map(([service, priority]) => [
            this.service(ownLane(realm, service)),
            priority ?? null,
          ]),
          children: [...metadata.children].map((child) => placed.get(child)!),
          ...(metadata.reactions.size > 0 && {
            reactions: [...metadata.reactions].map(([child, { subject }]) => {
              const lane = resolveLane(realm, subject)
              return {
                component: placed.get(child)!,
                service: this.service(lane),
                ...(projectionMetadata(subject) && { projection: this.#projection(subject, lane) }),
              }
            }),
          }),
          resources: [...metadata.resources].map((service) => this.service(ownLane(realm, service))),
          ...(projections.length > 0 && { projectionGrants: { projections, bases } }),
          ...(published.length > 0 && { published }),
        }
        if (realmId !== undefined) {
          let definition = this.#definitions.get(reference)
          if (definition === undefined) {
            definition = this.#nextDefinition++
            this.#definitions.set(reference, definition)
          }
          this.emit({ kind: 'realm-placement', component, realm: realmId, definition })
        }
        this.emit(declaration)
      } else if (!placed.has(frame.reference)) {
        const metadata = componentMetadata(frame.reference)
        const component = this.#nextComponent++
        placed.set(frame.reference, component)
        pending.push({ component, metadata, reference: frame.reference })
        const children = [...metadata.children, ...metadata.reactions.keys()]
        for (let index = children.length - 1; index >= 0; index--) {
          pending.push({ reference: children[index] })
        }
      }
    }
    return placed.get(reference)!
  }

  get recorded(): number {
    return this.#recorded
  }

  /** Record the ordinary projection of an atomic chronological receipt. */
  record(event: LifecycleTraceEvent): void {
    this.#events.push(event)
    this.#recorded++
  }

  emit(event: LifecycleTraceEvent): void
  emit(
    event: Extract<LifecycleTraceEvent, { kind: 'own' }>,
    extension: { readonly data: TraceDataOwnership },
  ): void
  emit(
    event: Extract<LifecycleTraceEvent, { kind: 'provide' }>,
    extension: { readonly derive: TraceDeriveProvision },
  ): void
  emit(
    event: LifecycleTraceEvent,
    extension?: { readonly data?: TraceDataOwnership; readonly derive?: TraceDeriveProvision },
  ): void {
    this.record(event)
    this.observe?.(extension ? { ...event, ...extension } : event)
  }

  take(): readonly LifecycleTraceEvent[] {
    const events = this.#events
    this.#events = []
    return events
  }
}
