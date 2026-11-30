import { AsyncLocalStorage } from 'node:async_hooks'
import { types } from 'node:util'
import type { JsonValue } from '../model/program.js'
import { Admission } from '../model/admission/validate.js'
import { canonicalJson } from './json-data.js'
import type { ScopePath, ScopeSegment } from '../runtime/scoped/keys.js'
import { admitRealms, initialPlacements, type RealmPlacement } from './admission.js'
import {
  assertRealm,
  defaultRealm,
  dependencyLane,
  ownLane,
  resolveLane,
  type Lane,
  type Realm,
} from './realm.js'
import {
  callbackPosition,
  eventCapability,
  rawRegistryPosition,
  registryCapability,
  type RegisteredHandler,
} from './capability.js'
import { DataCatalog } from './data-catalog.js'
import {
  ChronologicalTrace,
  isManagedRelease,
  isManagedRetirement,
  runManagedRelease,
  runRetirement,
  type ChronologicalTraceEvent,
  type TraceDataOwnership,
  type TraceDeriveProvision,
  type TraceDeriveSource,
} from './chronological-trace.js'
import {
  componentMetadata,
  operationTable,
  priorityOf,
  publishedTable,
  serviceMetadata,
  type ActivationResourceDriver,
  type CallbackProjectors,
  type CallbackService,
  type CallScope,
  type ComponentMetadata,
  type ComponentRef,
  type EffectService,
  type EmissionResult,
  type EventService,
  type RegistryService,
} from './definitions.js'
import {
  InvocationScope,
  isBusinessInvocation,
  isolateInvocationSignal,
  type InvocationOptions,
  type InvocationOperations,
  type CleanupFailure,
  type InvocationOperation,
  type InvocationOperationTable,
  type ResourceDriver,
} from './invocation.js'
import type { RegistryKey } from './key-space.js'
import {
  LifecycleTrace,
  type LifecycleTraceIdentityProbe,
  type LifecycleProjectionAuthority,
  type LifecycleTraceDispatchMode,
  type LifecycleTraceEvent,
  type LifecycleTraceResource,
  type LifecycleTraceTimer,
} from './lifecycle-trace.js'
import {
  dataPosition,
  memberAlgebras,
  protocolActivation,
  type MemberAlgebra,
  type MemberCalls,
} from './member-algebra.js'
import {
  physicalService,
  projectionMetadata,
  type AnyCapabilityProjection,
  type ProjectionHost,
  type ServiceAccess,
} from './projection.js'
import {
  describeScopedImplementation,
  type ProviderOperationTable,
  type ScopedOperation,
} from './provider-operation.js'
import { continueOnce, executableResult, orderExecutables } from './executable.js'
import {
  protocolMetadata,
  type AnyServiceProtocol,
  type HostOf,
  type ProtocolCallbacks,
} from './service-protocol.js'
import {
  CallbackRegistry,
  selectByPriority,
  type RegistryEntry,
  type Selection,
  type RegistrationMetadata,
} from './registry.js'
import { driverMethod } from './resource-driver.js'
import {
  isStartupBody,
  startupOperations,
  startupTicket,
  type StartupProviderDriver,
  type StartupTicket,
  type StartupTicketAction,
} from './startup.js'
import { ReactiveWatch, type DerivationFailure, type ReactiveTraceEvent } from './reactive.js'
import { runStartupTask, startupWork } from './startup-scope.js'
import { managedTimer, type ManagedTimerOptions, type TimerBody } from './timer.js'
import {
  InvocationTrace,
  invocationTraceScope,
  type InvocationTraceEvent,
  type InvocationTraceScope,
  type InvocationTraceTarget,
  type StartupTraceEvent,
  type TracedProvider,
} from './trace.js'

declare const handleIdentity: unique symbol
export interface ComponentHandle {
  readonly [handleIdentity]: true
}

type Component = ComponentRef<never>
type UndoAction = () => void | PromiseLike<void>
type Undo = UndoAction | { readonly run: UndoAction; readonly token: number }
type View = ReadonlyMap<EffectService, Binding>
type InvocationView = Map<Lane, Binding>
type Phase = 'activating' | 'starting' | 'active' | 'draining'

const signalAborted = Object.getOwnPropertyDescriptor(AbortSignal.prototype, 'aborted')!.get!
const signalReason = Object.getOwnPropertyDescriptor(AbortSignal.prototype, 'reason')!.get!

function dispatchSignal(signal?: AbortSignal): AbortSignal | undefined {
  if (signal === undefined) return undefined
  if (types.isProxy(signal)) throw new TypeError('Expected an AbortSignal, not a proxy.')
  // Node may accept a signal-shaped object in any(). Brand-check without rejecting a real abort.
  signalAborted.call(signal)
  return isolateInvocationSignal(signal)
}

export type DispatchResult<Response> = Selection<Response>

/** A host ingress for one selected registry entry. Closing it joins admitted invocations. */
export interface CallbackIngress<Request, Response> {
  invoke(input: Request, signal?: AbortSignal): Promise<DispatchResult<Response>>
  close(): Promise<void>
}

/** An opt-in host receipt at an absolute prefix of the ordinary lifecycle trace. */
export type CallbackIngressTraceEvent = { readonly before: number; readonly ingress: number } & (
  | {
      readonly kind: 'capture'
      readonly realm?: number
      readonly service: number
      readonly position: number
      readonly provider: number
      readonly owner: number
      readonly registration: number
    }
  | { readonly kind: 'dispatch'; readonly request: number }
  | { readonly kind: 'close' }
  | { readonly kind: 'drained' }
)

type CallbackSelection<
  Protocol extends AnyServiceProtocol,
  Member extends keyof ProtocolCallbacks<Protocol>,
> = ProtocolCallbacks<Protocol>[Member] extends {
  readonly keys: infer Keys extends readonly RegistryKey[]
  readonly input: infer Request
  readonly output: infer Response
}
  ? { readonly keys: Readonly<Keys>; readonly ingress: CallbackIngress<Request, Response> }
  : never

export interface LifecycleOptions {
  readonly roots: readonly (Component | RealmPlacement)[]
  readonly traceInvocations?: boolean
  readonly traceStartup?: boolean
  readonly traceLifecycle?: boolean
  readonly traceIngress?: boolean
  readonly traceReactive?: boolean
  readonly traceChronological?: boolean
  /** Includes cleanup enqueues, pump boundaries and live drain completions. */
  readonly traceRetirementScheduling?: boolean
}

export interface InstallOptions {
  readonly instance?: number
  readonly realm?: Realm
}

export interface DispatchOptions {
  readonly signal?: AbortSignal
  readonly realm?: Realm
}

export interface RealmAdmission {
  readonly realm: Realm
  readonly roots: readonly Component[]
}

type Callback = RegisteredHandler

interface Binding {
  readonly service: EffectService
  readonly lane: Lane
  readonly episode: Episode
  readonly priority: number | undefined
  operations: ProviderOperationTable
  published?: ReadonlyMap<string, JsonValue>
  readonly registry: CallbackRegistry<Episode, Callback>
  publication?: ReactiveWatch
  data?: DataCatalog<Episode>
}

interface InvocationEnvironment {
  readonly owner: Episode
  readonly anchor: Episode
  readonly view: InvocationView
  readonly path?: ProviderPath
  readonly own?: number
}

interface PreparedInvocation {
  readonly environment: InvocationEnvironment
  readonly pins: ReadonlySet<Episode>
  readonly ancestors: readonly number[]
}

interface InvocationExecution {
  readonly call?: number
  readonly signal?: AbortSignal
  readonly deferBody?: boolean
  readonly pins?: ReadonlySet<Episode>
  readonly ancestors?: readonly number[]
  readonly reportCleanupFailure?: InvocationOptions['reportCleanupFailure']
}

const activationWork = new AsyncLocalStorage<true>()
type ProviderPath = ReadonlySet<symbol>
let activationDepth = 0

interface Instance {
  readonly id: number
  readonly scope: ScopePath
  readonly definition: ComponentMetadata
  readonly realm: Realm
  readonly config: unknown
  readonly parent: Episode | undefined
  readonly subject?: Binding
  readonly retired: Promise<void>
  readonly resolveRetired: () => void
  wanted: boolean
  episode?: Episode
  failure?: { readonly error: unknown; readonly view: View }
}

interface PendingStartup {
  readonly controller: AbortController
  readonly legacyTrace: boolean
  nextTicket: number
  pending: boolean
}

type StartupJob =
  | { readonly mode: 'legacy'; readonly lease: StartupTicket }
  | {
      readonly mode: 'scope'
      run(startup: PendingStartup, current: () => boolean, job: number): Promise<boolean>
    }

interface ReactiveSubscription {
  readonly bindings: ReadonlySet<Binding>
  readonly watch: ReactiveWatch
}

interface Episode {
  readonly id: number
  readonly instance: Instance
  readonly view: View
  readonly holds: ReadonlySet<Episode>
  readonly provided: Map<EffectService, Binding>
  readonly children: Set<Instance>
  subjectEffects?: Set<Instance>
  readonly undo: Undo[]
  readonly stop: AbortController
  derivations?: ReactiveSubscription[]
  dataUpdates?: Set<Binding>
  armTimers?: (() => void)[]
  phase: Phase
  startup?: PendingStartup
  legacyStartupProjection: boolean
  dependents: number
  calls: number
  published: boolean
  cleaning: boolean
}

export interface LifecycleInspection {
  readonly instances: readonly {
    readonly instance: number
    readonly scope: ScopePath
    readonly parent: number | undefined
    readonly component: string
    readonly generation: number | undefined
    readonly phase: 'waiting' | 'failed' | Phase
    readonly callsAndDependents: number
    readonly dependencies: readonly { readonly service: string; readonly generation: number }[]
    readonly failure?: unknown
    readonly derivationFailures?: readonly DerivationFailure[]
  }[]
  readonly timerFailures?: readonly {
    readonly instance: number
    readonly generation: number
    readonly error: unknown
  }[]
  readonly cleanupFailures: readonly {
    readonly instance: number
    readonly generation: number
    readonly error: unknown
  }[]
}

export interface LifecycleRuntime {
  admit(admission: RealmAdmission): void
  install<Config>(
    component: ComponentRef<Config>,
    config: NoInfer<Config>,
    options?: InstallOptions,
  ): ComponentHandle
  react<Config>(
    owner: ComponentHandle,
    component: ComponentRef<Config>,
    subject: ComponentHandle,
    config: NoInfer<Config>,
  ): ComponentHandle
  /** Requests retirement synchronously. Call dispose from the host to wait for completion. */
  requestDispose(handle: ComponentHandle): void
  dispose(handle: ComponentHandle): Promise<void>
  restart(handle: ComponentHandle): Promise<void>
  settle(): Promise<void>
  /** Waits for current lifecycle work and all obsolete draft cleanup. */
  drainRetired(): Promise<void>
  dispatch<Request, Response, Key extends RegistryKey>(
    service: RegistryService<Request, Response, Key>,
    key: NoInfer<Key>,
    input: NoInfer<Request>,
    options?: DispatchOptions,
  ): Promise<DispatchResult<Response>>
  dispatchCallback<
    Request,
    Response,
    Methods extends CallbackProjectors,
    Method extends keyof Methods & string,
  >(
    service: CallbackService<Request, Response, Methods>,
    method: Method,
    args: Readonly<Parameters<Methods[NoInfer<Method>]>>,
    input: NoInfer<Request>,
    options?: DispatchOptions,
  ): Promise<DispatchResult<Response>>
  emit<Events extends object, Topic extends keyof Events & string>(
    service: EventService<Events>,
    topic: Topic,
    input: NoInfer<Events[Topic]>,
    options?: DispatchOptions,
  ): Promise<EmissionResult>
  bind<Projection extends AnyCapabilityProjection>(
    reference: Projection,
    options?: DispatchOptions,
  ): ProjectionHost<Projection>
  bind<Protocol extends AnyServiceProtocol>(
    service: Protocol,
    options?: DispatchOptions,
  ): HostOf<Protocol>
  captureCallback<
    Protocol extends AnyServiceProtocol,
    Member extends keyof ProtocolCallbacks<Protocol> & string,
  >(
    service: Protocol,
    member: Member,
    keys: NoInfer<CallbackSelection<Protocol, Member>['keys']>,
    options?: Pick<DispatchOptions, 'realm'>,
  ): DispatchResult<CallbackSelection<Protocol, Member>['ingress']>
  inspect(): LifecycleInspection
  takeInvocationTrace(): readonly InvocationTraceEvent[]
  takeStartupTrace(): readonly StartupTraceEvent[]
  /** Reads an already-issued trace ordinal using the original references. */
  lifecycleTraceIdentity(probe: LifecycleTraceIdentityProbe): number | undefined
  takeLifecycleTrace(): readonly LifecycleTraceEvent[]
  takeIngressTrace(): readonly CallbackIngressTraceEvent[]
  takeReactiveTrace(): readonly ReactiveTraceEvent[]
  takeChronologicalTrace(): readonly ChronologicalTraceEvent[]
}

function sameView(left: View, right: View): boolean {
  return (
    left.size === right.size && [...left].every(([service, binding]) => right.get(service) === binding)
  )
}

function thenable(value: unknown): value is PromiseLike<unknown> {
  return (
    ((typeof value === 'object' && value !== null) || typeof value === 'function') &&
    typeof (value as { then?: unknown }).then === 'function'
  )
}

class DirectRuntime implements LifecycleRuntime {
  #admissions: ReturnType<typeof admitRealms>
  readonly #trace?: InvocationTrace
  readonly #lifecycle?: LifecycleTrace
  #ingressTrace?: CallbackIngressTraceEvent[]
  #nextIngress = 0
  readonly #chronological?: ChronologicalTrace
  readonly #retirementScheduling?: ChronologicalTrace
  #startupTrace?: StartupTraceEvent[]
  #reactiveTrace?: ReactiveTraceEvent[]
  #reactiveWatches?: Map<Binding, Set<ReactiveSubscription>>
  #reactiveVisibilityTasks?: (() => void)[]
  #reactiveLanes?: WeakMap<Lane, number>
  #nextReactiveLane = 0
  #nextWatch = 0
  readonly #instances = new Set<Instance>()
  readonly #handles = new WeakMap<ComponentHandle, Instance>()
  readonly #rootIds = new Set<number>()
  readonly #exports = new Map<Lane, Set<Binding>>()
  #waiters?: Set<() => void>
  #retirementWaiters?: Set<() => void>
  readonly #cleanupFailures: LifecycleInspection['cleanupFailures'][number][] = []
  #timerFailures?: NonNullable<LifecycleInspection['timerFailures']>[number][]
  #nextInstance = 0
  #nextRoot = 0
  #nextGeneration = 0
  #nextToken = 0
  #nextCall = 0
  #pumping = false
  #pumpRequested = false
  readonly #memberCalls: MemberCalls<Binding, ProviderPath> = {
    select: (binding, key, input, signal, request, path) =>
      this.#dispatch(binding, key, input, signal, request, path),
    emit: (binding, key, input, signal, request, path) =>
      this.#emit(binding, key, input, signal, request, path),
    ordered: (binding, key, input, signal, request, path) =>
      this.#ordered(binding, key, input, signal, request, path),
    priority: (binding, key) =>
      this.#catalog(binding).observePriority(key, (owner) => owner.phase === 'active'),
    multiset: (binding, key) =>
      this.#catalog(binding).observeMultiset(key, (owner) => owner.phase === 'active'),
    catalog: (binding, namespace) =>
      binding.registry.observeCatalog(namespace, this.#registrationEligibility(binding)),
  }

  #catalog(binding: Binding): DataCatalog<Episode> {
    return (binding.data ??= new DataCatalog())
  }

  constructor({
    roots,
    traceInvocations,
    traceStartup,
    traceLifecycle,
    traceIngress,
    traceReactive,
    traceChronological,
    traceRetirementScheduling,
  }: LifecycleOptions) {
    const placements = initialPlacements(roots)
    this.#admissions = admitRealms(placements)
    if (traceInvocations) this.#trace = new InvocationTrace()
    if (traceStartup) this.#startupTrace = []
    const chronological =
      traceChronological || traceRetirementScheduling ? new ChronologicalTrace() : undefined
    this.#chronological = chronological
    if (traceRetirementScheduling) this.#retirementScheduling = chronological
    if (traceReactive || chronological) this.#reactiveTrace = []
    if (traceIngress) this.#ingressTrace = []
    if (traceLifecycle || traceIngress || chronological) {
      this.#lifecycle = new LifecycleTrace(
        chronological && ((event) => chronological.emit({ kind: 'lifecycle', event })),
      )
      this.#lifecycle.admit(placements)
    }
  }

  takeIngressTrace(): readonly CallbackIngressTraceEvent[] {
    const events = this.#ingressTrace
    if (!events) return []
    this.#ingressTrace = []
    return events
  }

  takeInvocationTrace(): readonly InvocationTraceEvent[] {
    return this.#trace?.take() ?? []
  }

  lifecycleTraceIdentity(probe: LifecycleTraceIdentityProbe): number | undefined {
    this.#assertHostDispatch()
    const trace = this.#lifecycle
    if (!trace) return undefined
    const admission = new Admission()
    const row = admission.record(probe, [], ['kind', 'realm', 'component', 'service'])
    if (!row || admission.diagnostics.length) throw new TypeError(admission.diagnostics[0]?.message)
    const { kind } = row
    const fields = Object.keys(row).length
    if (
      !Object.hasOwn(row, 'realm') ||
      !(
        (kind === 'realm' && fields === 2) ||
        (kind === 'placement' && fields === 3 && Object.hasOwn(row, 'component')) ||
        (kind === 'lane' && fields === 3 && Object.hasOwn(row, 'service'))
      )
    ) {
      throw new TypeError('Expected an exact Realm, placement or owned lane identity probe.')
    }
    return trace.peekIdentity(row as unknown as LifecycleTraceIdentityProbe)
  }

  takeLifecycleTrace(): readonly LifecycleTraceEvent[] {
    return this.#lifecycle?.take() ?? []
  }

  takeChronologicalTrace(): readonly ChronologicalTraceEvent[] {
    this.#assertHostDispatch()
    if (isManagedRetirement())
      throw new TypeError('Chronological audit is a host operation outside managed retirement.')
    return this.#chronological?.take() ?? []
  }

  takeReactiveTrace(): readonly ReactiveTraceEvent[] {
    const trace = this.#reactiveTrace
    if (!trace) return []
    this.#reactiveTrace = []
    return trace
  }

  takeStartupTrace(): readonly StartupTraceEvent[] {
    const trace = this.#startupTrace
    if (!trace) return []
    this.#startupTrace = []
    return trace
  }

  admit(proposal: RealmAdmission): void {
    this.#assertHostDispatch()
    const admission = new Admission()
    const raw = admission.record(proposal, [], ['realm', 'roots'])
    const roots = admission.array(raw?.roots, ['roots'])
    if (!roots || admission.diagnostics.length) {
      throw new TypeError(admission.diagnostics[0]?.message ?? 'Expected a realm admission request.')
    }
    const realm = raw?.realm as Realm
    assertRealm(realm)
    const already = this.#admissions.roots.get(realm)
    const proposed = [...new Set(roots as Component[])]
      .filter((component) => !already?.has(component))
      .map((component) => ({ realm, component }))
    if (!proposed.length) return
    const previous = [...this.#admissions.roots.values()].flatMap((entries) => [...entries.values()])
    this.#admissions = admitRealms([...previous, ...proposed])
    this.#lifecycle?.admit(proposed)
  }

  install<Config>(
    component: ComponentRef<Config>,
    config: NoInfer<Config>,
    { instance, realm = defaultRealm }: InstallOptions = {},
  ): ComponentHandle {
    if (realm === defaultRealm) this.#assertOrchestration()
    else this.#assertHostDispatch()
    if (!this.#admissions.roots.get(realm)?.has(component))
      throw new TypeError('The component was not admitted as a root in this realm.')
    if (instance === undefined) {
      while (this.#rootIds.has(this.#nextRoot)) this.#nextRoot++
      instance = this.#nextRoot++
    }
    if (!Number.isSafeInteger(instance) || instance < 0) {
      throw new TypeError('Expected a nonnegative safe integer instance identifier.')
    }
    if (this.#rootIds.has(instance)) throw new TypeError(`Root instance ${instance} is already live.`)
    const root = this.#allocate(component, config, ['root', instance], realm)
    this.#rootIds.add(instance)
    const handle = Object.freeze(Object.create(null)) as ComponentHandle
    this.#handles.set(handle, root)
    this.#pump()
    return handle
  }

  react<Config>(
    owner: ComponentHandle,
    component: ComponentRef<Config>,
    subject: ComponentHandle,
    config: NoInfer<Config>,
  ): ComponentHandle {
    this.#assertHostDispatch()
    if (isManagedRetirement()) throw new TypeError('Invoke intersection reactions from the host.')
    const parent = this.#instance(owner).episode
    const target = this.#instance(subject).episode
    if (!parent || !target || !this.#activeLineage(parent) || !this.#activeLineage(target)) {
      throw new TypeError('A reaction requires two live endpoint generations.')
    }
    const declaration = parent.instance.definition.reactions.get(component)
    if (!declaration) throw new TypeError('The owner has no declared edge to that reaction component.')
    const realm = parent.instance.realm
    const binding = target.provided.get(physicalService(declaration.subject))
    if (
      !binding ||
      binding.priority === undefined ||
      binding.lane !== resolveLane(realm, declaration.subject)
    ) {
      throw new TypeError('The subject does not provide the exact declared reaction lane.')
    }
    if (!this.#reactionReady(parent, binding, componentMetadata(component))) {
      throw new TypeError('A reaction requires two live endpoints and all required captures.')
    }
    const effect = this.#allocate(
      component,
      config,
      ['reaction', declaration.index],
      realm,
      parent,
      binding,
    )
    const handle = Object.freeze(Object.create(null)) as ComponentHandle
    this.#handles.set(handle, effect)
    this.#pump()
    return handle
  }

  requestDispose(handle: ComponentHandle): void {
    this.#assertOrchestration()
    this.#requestDispose(handle)
  }

  dispose(handle: ComponentHandle): Promise<void> {
    this.#assertLifecycleWait()
    return this.#requestDispose(handle).retired
  }

  #requestDispose(handle: ComponentHandle): Instance {
    const instance = this.#instance(handle)
    if (instance.wanted)
      this.#lifecycle?.emit({ kind: 'request', instance: instance.id, action: 'dispose' })
    instance.wanted = false
    if (instance.episode) this.#close(instance.episode)
    this.#pump()
    return instance
  }

  restart(handle: ComponentHandle): Promise<void> {
    this.#assertLifecycleWait()
    const instance = this.#instance(handle)
    if (!instance.wanted) throw new TypeError('Cannot restart a disposed instance.')
    this.#lifecycle?.emit({ kind: 'request', instance: instance.id, action: 'restart' })
    delete instance.failure
    if (instance.episode) this.#close(instance.episode)
    return this.settle()
  }

  settle(): Promise<void> {
    this.#assertLifecycleWait()
    this.#pump()
    if (!this.#unsettled()) return Promise.resolve()
    return new Promise((resolve) => (this.#waiters ??= new Set()).add(resolve))
  }

  drainRetired(): Promise<void> {
    this.#assertLifecycleWait()
    if (isManagedRetirement()) {
      throw new TypeError('Retirement drain is a host operation outside managed retirement.')
    }
    this.#pump()
    if (!this.#pumping && !this.#unsettled(true)) {
      this.#retirementScheduling?.emit({ kind: 'retirement-drained' })
      return Promise.resolve()
    }
    return new Promise((resolve) => (this.#retirementWaiters ??= new Set()).add(resolve))
  }

  async dispatch<Request, Response, Key extends RegistryKey>(
    service: RegistryService<Request, Response, Key>,
    key: NoInfer<Key>,
    input: NoInfer<Request>,
    options: DispatchOptions = {},
  ): Promise<DispatchResult<Response>> {
    this.#assertHostDispatch()
    if (serviceMetadata(service).registration !== 'selection')
      throw new TypeError('Expected a registry service.')
    const { signal, realm = defaultRealm } = options
    const lane = resolveLane(realm, service)
    const selected = this.#selectExport(lane)
    const request = this.#traceHostRoute(lane, 'selection', selected, realm)
    if (selected.kind !== 'value') return selected
    return this.#dispatch(selected.value, rawRegistryPosition(key), input, signal, request) as Promise<
      DispatchResult<Response>
    >
  }

  async dispatchCallback<
    Request,
    Response,
    Methods extends CallbackProjectors,
    Method extends keyof Methods & string,
  >(
    service: CallbackService<Request, Response, Methods>,
    method: Method,
    args: Readonly<Parameters<Methods[NoInfer<Method>]>>,
    input: NoInfer<Request>,
    options?: DispatchOptions,
  ): Promise<DispatchResult<Response>> {
    this.#assertHostDispatch()
    const member = serviceMetadata(service).projectors?.get(method)
    if (!member) throw new TypeError(`Unknown callback method ${method}.`)
    const realm = options?.realm ?? defaultRealm
    const lane = resolveLane(realm, service)
    const selected = this.#selectExport(lane)
    const request = this.#traceHostRoute(lane, 'selection', selected, realm)
    if (selected.kind !== 'value') return selected
    try {
      return this.#dispatch(
        selected.value,
        callbackPosition(member, args).key,
        input,
        options?.signal,
        request,
      ) as Promise<DispatchResult<Response>>
    } catch (error) {
      this.#endRoute(request, false)
      throw error
    }
  }

  async emit<Events extends object, Topic extends keyof Events & string>(
    service: EventService<Events>,
    topic: Topic,
    input: NoInfer<Events[Topic]>,
    { signal, realm = defaultRealm }: DispatchOptions = {},
  ): Promise<EmissionResult> {
    this.#assertHostDispatch()
    if (serviceMetadata(service).registration !== 'broadcast')
      throw new TypeError('Expected an event service.')
    const lane = resolveLane(realm, service)
    const selected = this.#selectExport(lane)
    const request = this.#traceHostRoute(lane, 'broadcast', selected, realm)
    return selected.kind === 'value'
      ? this.#emit(selected.value, topic, input, signal, request)
      : selected
  }

  bind<Projection extends AnyCapabilityProjection>(
    reference: Projection,
    options?: DispatchOptions,
  ): ProjectionHost<Projection>
  bind<Protocol extends AnyServiceProtocol>(
    service: Protocol,
    options?: DispatchOptions,
  ): HostOf<Protocol>
  bind(
    reference: AnyServiceProtocol | AnyCapabilityProjection,
    { signal, realm = defaultRealm }: DispatchOptions = {},
  ): object {
    this.#assertHostDispatch()
    const projection = projectionMetadata(reference)
    const service = projection?.service ?? (reference as AnyServiceProtocol)
    const protocol = protocolMetadata(service)
    if (!protocol) throw new TypeError('Expected a service protocol or projection.')
    const lane = resolveLane(realm, reference)
    const facade: Record<string, (...args: unknown[]) => unknown> = Object.create(null)
    const trace = this.#lifecycle
    for (const [name, member] of memberAlgebras(protocol)) {
      if (projection && !projection.invoke.has(name)) continue
      facade[name] = async (...args) => {
        this.#assertHostDispatch()
        const selected = this.#selectExport(lane)
        const realmId = trace?.realm(realm)
        const authority = projection && trace?.authority(reference, name, lane)
        const request =
          member.routing && this.#traceHostRoute(lane, member.routing, selected, realm, authority)
        if (trace && (authority || realmId !== undefined) && !member.routing) {
          trace.emit({
            kind: 'projection-observe',
            ...(authority && { authority }),
            ...(realmId !== undefined && { realm: realmId }),
            service: trace.service(lane),
            result: selected.kind,
            ...(selected.kind === 'value' && { generation: selected.value.episode.id }),
          })
        }
        if (selected.kind !== 'value') return selected
        return this.#callMember(member, selected.value, args, signal, request)
      }
    }
    return Object.freeze(facade)
  }

  captureCallback<
    Protocol extends AnyServiceProtocol,
    Member extends keyof ProtocolCallbacks<Protocol> & string,
  >(
    service: Protocol,
    member: Member,
    keys: NoInfer<CallbackSelection<Protocol, Member>['keys']>,
    options?: Pick<DispatchOptions, 'realm'>,
  ): DispatchResult<CallbackSelection<Protocol, Member>['ingress']>
  captureCallback(
    service: AnyServiceProtocol,
    memberName: string,
    keys: readonly RegistryKey[],
    { realm = defaultRealm }: Pick<DispatchOptions, 'realm'> = {},
  ): DispatchResult<CallbackIngress<unknown, unknown>> {
    this.#assertHostDispatch()
    const member = protocolMetadata(service)?.members.get(memberName)
    if (member?.kind !== 'callback') throw new TypeError('Expected a callback member.')
    const lane = resolveLane(realm, service)
    const key = callbackPosition(member, keys).key
    const selected = this.#selectExport(lane)
    if (selected.kind !== 'value') return selected
    const { registry } = selected.value
    const position = registry.position(key)
    const entry = registry.selectAt(position, this.#registrationEligibility(selected.value))
    if (entry.kind !== 'value') return entry

    const trace = this.#ingressTrace && this.#lifecycle
    const ingressId = trace ? this.#nextIngress++ : 0
    if (trace) {
      const tracedRealm = trace.realm(realm)
      const service = trace.service(lane)
      this.#ingressTrace?.push({
        kind: 'capture',
        before: trace.recorded,
        ingress: ingressId,
        ...(tracedRealm !== undefined && { realm: tracedRealm }),
        service,
        position: trace.position(registry, position),
        provider: selected.value.episode.id,
        owner: entry.value.owner.id,
        registration: entry.value.registration!,
      })
    }
    const traceClose = (kind: 'close' | 'drained') => {
      if (trace) this.#ingressTrace?.push({ kind, before: trace.recorded, ingress: ingressId })
    }

    // A cached host callback must not keep a retired generation or handler alive.
    const provider = new WeakRef(selected.value)
    const registration = new WeakRef(entry.value)
    let pending = 0
    let finishClose: (() => void) | undefined
    let closing: Promise<void> | undefined
    const ingress: CallbackIngress<unknown, unknown> = {
      invoke: async (input, signal) => {
        this.#assertHostDispatch()
        if (closing) return { kind: 'absent' }
        // Signal normalization may synchronously read an own accessor in the host.
        if (signal !== undefined && signalAborted.call(signal)) throw signalReason.call(signal)
        signal = dispatchSignal(signal)
        if (closing) return { kind: 'absent' }
        const current = this.#selectExport(lane)
        if (current.kind !== 'value' || current.value !== provider.deref()) return { kind: 'absent' }
        const binding = current.value
        const eligible = binding.registry.selectAt(position, this.#registrationEligibility(binding))
        if (eligible.kind !== 'value' || eligible.value !== registration.deref())
          return { kind: 'absent' }
        if (signal && signalAborted.call(signal)) throw signalReason.call(signal)

        pending++
        try {
          const request = this.#traceHostRoute(lane, 'selection', current, realm)
          if (trace && request !== undefined) {
            this.#ingressTrace?.push({
              kind: 'dispatch',
              before: trace.recorded,
              ingress: ingressId,
              request,
            })
          }
          return await this.#dispatchSelection(
            binding,
            eligible,
            input,
            signal,
            request,
            this.#lifecycle?.position(binding.registry, position),
          )
        } finally {
          if (--pending === 0) finishClose?.()
        }
      },
      close: async () => {
        this.#assertLifecycleWait()
        if (!closing) {
          traceClose('close')
          if (pending === 0) {
            closing = Promise.resolve()
            traceClose('drained')
          } else {
            closing = new Promise<void>((resolve) => {
              finishClose = () => {
                traceClose('drained')
                resolve()
              }
            })
          }
        }
        await closing
      },
    }
    return { kind: 'value', value: Object.freeze(ingress) }
  }

  #invocationOperations(
    reference: ServiceAccess,
    binding: Binding,
    signal: AbortSignal,
    caller: number | undefined,
    path?: ProviderPath,
  ): InvocationOperationTable {
    const { service, lane } = binding
    const lifecycle = this.#lifecycle
    const projection = projectionMetadata(reference)
    const methods = new Map<string, InvocationOperation>()
    for (const [member, operation] of binding.operations) {
      if (projection && !projection.invoke.has(member)) continue
      const authority = projection && lifecycle?.authority(reference, member, lane)
      if (typeof operation !== 'function') {
        methods.set(member, {
          authority,
          run: (work, args) =>
            this.#invokeProvider(binding, operation, args, signal, caller, work, path),
        })
      } else {
        methods.set(
          member,
          authority ? { authority, run: (_work, args) => operation(...args) } : operation,
        )
      }
    }
    const protocol = protocolMetadata(service)
    if (!protocol) return methods
    for (const [name, member] of memberAlgebras(protocol)) {
      if (projection && !projection.invoke.has(name)) continue
      const mode = member.routing
      const authority = projection && lifecycle?.authority(reference, name, lane)
      if (lifecycle && mode) {
        methods.set(name, {
          authority,
          run: (work, args) => {
            const request = lifecycle.route(
              lane,
              mode,
              'value',
              binding.episode.id,
              {
                caller: caller!,
                work,
              },
              authority,
            )
            return this.#callMember(member, binding, args, signal, request, path)
          },
        })
      } else {
        const invoke = (...args: unknown[]) =>
          this.#callMember(member, binding, args, signal, undefined, path)
        methods.set(name, authority ? { authority, run: (_work, args) => invoke(...args) } : invoke)
      }
    }
    return methods
  }

  #callMember(
    member: MemberAlgebra,
    binding: Binding,
    args: unknown[],
    signal?: AbortSignal,
    request?: number,
    path?: ProviderPath,
  ): Promise<Selection<unknown> | EmissionResult> {
    if (request === undefined)
      return member.call(this.#memberCalls, binding, args, signal, request, path)
    try {
      return member.call(this.#memberCalls, binding, args, signal, request, path)
    } catch (error) {
      this.#endRoute(request, false)
      throw error
    }
  }

  #traceHostRoute(
    lane: Lane,
    mode: LifecycleTraceDispatchMode,
    selected: Selection<Binding>,
    realm: Realm,
    authority?: LifecycleProjectionAuthority,
  ): number | undefined {
    const trace = this.#lifecycle
    return trace?.route(
      lane,
      mode,
      selected.kind,
      selected.kind === 'value' ? selected.value.episode.id : undefined,
      undefined,
      authority,
      trace.realm(realm),
    )
  }

  #endRoute(request: number | undefined, successful: boolean): void {
    if (request !== undefined) this.#lifecycle?.emit({ kind: 'route-end', request, successful })
  }

  inspect(): LifecycleInspection {
    const instances: LifecycleInspection['instances'] = [...this.#instances].map((instance) => {
      const { episode, parent, definition, failure } = instance
      const derivationFailures = episode?.derivations?.flatMap(({ watch }) => watch.failure ?? [])
      return {
        instance: instance.id,
        scope: instance.scope,
        parent: parent?.instance.id,
        component: definition.name,
        generation: episode?.id,
        phase: episode?.phase ?? (failure ? 'failed' : 'waiting'),
        callsAndDependents: episode ? episode.calls + episode.dependents : 0,
        dependencies: [...(episode?.view ?? [])].map(([service, binding]) => ({
          service: serviceMetadata(service).name,
          generation: binding.episode.id,
        })),
        ...(failure && { failure: failure.error }),
        ...(derivationFailures?.length && { derivationFailures }),
      }
    })
    return {
      instances,
      cleanupFailures: this.#cleanupFailures.map((failure) => ({ ...failure })),
      ...(this.#timerFailures && {
        timerFailures: this.#timerFailures.map((failure) => ({ ...failure })),
      }),
    }
  }

  #activeLineage(episode: Episode): boolean {
    for (let current: Episode | undefined = episode; current; current = current.instance.parent) {
      if (current.phase !== 'active') return false
    }
    return true
  }

  #activeView(owner: Episode): boolean {
    if (!this.#activeLineage(owner)) return false
    for (const [service, binding] of owner.view) {
      if (owner.provided.get(service)?.lane !== binding.lane && !this.#activeLineage(binding.episode)) {
        return false
      }
    }
    return true
  }

  #registrationEligibility(binding: Binding): (owner: Episode) => boolean {
    const available = this.#activeLineage(binding.episode)
    return (owner) => available && this.#activeView(owner)
  }

  async #dispatch(
    binding: Binding,
    key: RegistryKey,
    input: unknown,
    signal?: AbortSignal,
    request?: number,
    path?: ProviderPath,
  ): Promise<DispatchResult<unknown>> {
    const trace = this.#lifecycle
    const isEligible = this.#registrationEligibility(binding)
    let position: number | undefined
    let entry: Selection<RegistryEntry<Episode, Callback>>
    try {
      entry = binding.registry.select(
        key,
        isEligible,
        trace &&
          ((canonical) => {
            position = trace.position(binding.registry, canonical)
          }),
      )
      if (entry.kind === 'value') signal = dispatchSignal(signal)
    } catch (error) {
      this.#endRoute(request, false)
      throw error
    }
    return this.#dispatchSelection(binding, entry, input, signal, request, position, path)
  }

  #dispatchSelection(
    binding: Binding,
    entry: Selection<RegistryEntry<Episode, Callback>>,
    input: unknown,
    signal?: AbortSignal,
    request?: number,
    position?: number,
    path?: ProviderPath,
  ): DispatchResult<unknown> | Promise<DispatchResult<unknown>> {
    const trace = this.#lifecycle
    if (trace && request !== undefined) {
      trace.emit({
        kind: 'select',
        request,
        position: position!,
        result: entry.kind,
        registrations: entry.kind === 'value' ? [entry.value.registration!] : [],
      })
    }
    if (entry.kind === 'value')
      return this.#invoke(binding, entry.value, input, signal, false, request, path)
    this.#endRoute(request, true)
    return entry
  }

  async #emit(
    binding: Binding,
    topic: RegistryKey,
    input: unknown,
    signal?: AbortSignal,
    request?: number,
    path?: ProviderPath,
  ): Promise<EmissionResult> {
    const trace = this.#lifecycle
    const isEligible = this.#registrationEligibility(binding)
    let position: number | undefined
    let listeners: readonly RegistryEntry<Episode, Callback>[]
    try {
      listeners = binding.registry.activeEntries(
        topic,
        isEligible,
        trace &&
          ((canonical) => {
            position = trace.position(binding.registry, canonical)
          }),
      )
      if (listeners.length !== 0) signal = dispatchSignal(signal)
    } catch (error) {
      this.#endRoute(request, false)
      throw error
    }
    if (trace && request !== undefined) {
      trace.emit({
        kind: 'select',
        request,
        position: position!,
        result: listeners.length === 0 ? 'absent' : 'value',
        registrations: listeners.map(({ registration }) => registration!),
      })
    }
    // Every call acquires its pins before any listener body can run.
    const batch = listeners.map((entry) =>
      this.#invoke(binding, entry, input, signal, true, request, path),
    )
    this.#endRoute(request, true)
    const deliveries = await Promise.allSettled(batch)
    let fulfilled = 0
    const rejected: unknown[] = []
    for (const delivery of deliveries) {
      if (delivery.status === 'rejected') rejected.push(delivery.reason)
      else if (delivery.value.kind === 'value') fulfilled++
    }
    if (fulfilled === 0 && rejected.length === 0) return { kind: 'absent' }
    return { kind: 'delivered', fulfilled, rejected }
  }

  async #invoke(
    binding: Binding,
    { owner, handler, registration }: RegistryEntry<Episode, Callback>,
    input: unknown,
    signal?: AbortSignal,
    deferBody = false,
    request?: number,
    path?: ProviderPath,
  ): Promise<DispatchResult<unknown>> {
    const invocation = this.#prepareInvocation(owner, binding.episode, path)
    if (!invocation) {
      if (!deferBody) this.#endRoute(request, true)
      return { kind: 'absent' }
    }
    const call = this.#recordCall(invocation, registration, request)
    if (!deferBody) this.#endRoute(request, true)
    const value = await this.#runInvocation(
      invocation.environment,
      { pins: invocation.pins, ancestors: invocation.ancestors, call, signal, deferBody },
      (facade) => handler(input, facade as CallScope),
    )
    return { kind: 'value', value }
  }

  #prepareInvocation(
    owner: Episode,
    anchor: Episode,
    path?: ProviderPath,
  ): PreparedInvocation | undefined {
    const view = this.#captureInvocationView(owner)
    const retention = this.#pinInvocation(owner, anchor, view)
    return retention && { ...retention, environment: { owner, anchor, view, path } }
  }

  #releaseInvocation(pins: ReadonlySet<Episode>, view: InvocationView): boolean {
    view.clear()
    let cleanupMayProgress = false
    for (const episode of pins) {
      episode.calls--
      cleanupMayProgress ||= episode.calls === 0 && episode.phase === 'draining'
    }
    return cleanupMayProgress
  }

  #recordCall(
    { environment, pins }: PreparedInvocation,
    registration: number | undefined,
    request: number | undefined,
  ): number | undefined {
    const trace = this.#lifecycle
    if (!trace) return undefined
    const call = this.#nextCall++
    trace.emit({
      kind: 'call',
      request: request!,
      call,
      owner: environment.owner.id,
      registry: environment.anchor.id,
      registration: registration!,
      pins: [...pins].map(({ id }) => id),
    })
    return call
  }

  async #ordered(
    binding: Binding,
    key: RegistryKey,
    input: unknown,
    signal?: AbortSignal,
    request?: number,
    path?: ProviderPath,
  ): Promise<Selection<unknown>> {
    const trace = this.#lifecycle
    let position: number | undefined
    let selection: ReturnType<typeof orderExecutables<Episode, Callback>>
    try {
      if (signal !== undefined) {
        // Some Node versions accept an AbortSignal-shaped object in any().
        if (types.isProxy(signal)) throw new TypeError('Expected an AbortSignal, not a proxy.')
        AbortSignal.prototype.throwIfAborted.call(signal)
        signal = isolateInvocationSignal(signal)
      }
      const isEligible = this.#registrationEligibility(binding)
      const eligible = binding.registry.activeEntries(
        key,
        isEligible,
        trace &&
          ((canonical) => {
            position = trace.position(binding.registry, canonical)
          }),
      )
      selection = orderExecutables(eligible)
    } catch (error) {
      this.#endRoute(request, false)
      throw error
    }

    const plans: { prepared: PreparedInvocation; entry: RegistryEntry<Episode, Callback> }[] = []
    if (selection.kind === 'value') {
      for (const entry of selection.value) {
        const prepared = this.#prepareInvocation(entry.owner, binding.episode, path)
        if (!prepared) {
          this.#endRoute(request, false)
          for (const item of plans) {
            this.#releaseInvocation(item.prepared.pins, item.prepared.environment.view)
          }
          return { kind: 'absent' }
        }
        plans.push({ prepared, entry })
      }
    }
    if (trace && request !== undefined) {
      trace.emit({
        kind: 'select',
        request,
        position: position!,
        result: selection.kind,
        registrations: plans.map(({ entry }) => entry.registration!),
      })
    }

    const failures = new Set<CleanupFailure>()
    const ordered = plans.map(({ prepared, entry }) => {
      const execution: InvocationExecution = {
        call: this.#recordCall(prepared, entry.registration, request),
        pins: prepared.pins,
        ancestors: prepared.ancestors,
        signal,
        reportCleanupFailure: (failure) => failures.add(failure),
      }
      return {
        environment: prepared.environment,
        execution,
        scope: this.#createInvocation(prepared.environment, execution),
        handler: entry.handler,
        unopened: true,
      }
    })
    this.#endRoute(request, true)
    if (selection.kind !== 'value') return selection

    const discard = async (index: number): Promise<void> => {
      const item = ordered[index]
      if (!item?.unopened) return
      item.unopened = false
      trace?.emit({ kind: 'ordered-discard', request: request!, index, call: item.execution.call! })
      try {
        await item.scope.discard()
      } finally {
        this.#endInvocation(item.environment, item.execution)
      }
    }
    const enter = async (
      index: number,
      input: unknown,
      currentSignal?: AbortSignal,
    ): Promise<Selection<unknown>> => {
      const item = ordered[index]
      if (!item) return { kind: 'absent' }
      if (currentSignal?.aborted) {
        await discard(index)
        throw currentSignal.reason
      }
      item.unopened = false
      trace?.emit({ kind: 'ordered-enter', request: request!, index, call: item.execution.call! })
      try {
        const raw = await item.scope.run((scope) => {
          const { environment, execution } = item
          return item.handler(
            input,
            this.#callFacade(scope, environment, execution.call) as CallScope,
            continueOnce(
              scope,
              input,
              (forwarded, abort) => enter(index + 1, forwarded, abort),
              trace &&
                ((kind, work) => {
                  const event = { kind, request: request!, index, call: execution.call!, work }
                  // A refused attempt observes an existing ticket in the physical trace.
                  if (kind === 'ordered-next-refused') trace.record(event)
                  else trace.emit(event)
                }),
            ),
          )
        })
        return executableResult(raw)
      } finally {
        this.#endInvocation(item.environment, item.execution)
      }
    }
    try {
      const result = await enter(0, input, signal)
      if (failures.size) {
        throw new AggregateError(
          [...failures].map(({ cause }) => cause),
          'Executable cleanup failed.',
        )
      }
      return result
    } finally {
      for (let index = 0; index < ordered.length; index++) {
        await discard(index)
      }
    }
  }

  #captureInvocationView(owner: Episode): InvocationView {
    const view: InvocationView = new Map()
    for (const binding of owner.view.values()) view.set(binding.lane, binding)
    for (const binding of owner.provided.values()) view.set(binding.lane, binding)
    return view
  }

  #lookupInvocation(
    { owner, view }: InvocationEnvironment,
    reference: ServiceAccess,
  ): Binding | undefined {
    const { definition, realm } = owner.instance
    const service = physicalService(reference)
    if (definition.provisions.has(reference as EffectService)) {
      return view.get(ownLane(realm, service))
    }
    if (!definition.grants.has(reference)) return undefined
    const captured = owner.view.get(service)
    return captured && view.get(captured.lane)
  }

  #pinInvocation(owner: Episode, anchor: Episode, view: InvocationView) {
    const pins = new Set([owner, anchor, ...[...view.values()].map(({ episode }) => episode)])
    const ancestors: number[] = []
    for (const episode of pins) {
      const parent = episode.instance.parent
      if (parent && !pins.has(parent)) {
        pins.add(parent)
        if (this.#trace || this.#lifecycle) ancestors.push(parent.id)
      }
    }
    for (const episode of pins) if (episode.phase !== 'active') return
    for (const episode of pins) episode.calls++
    return { pins, ancestors }
  }

  #createInvocation(
    environment: InvocationEnvironment,
    { pins, ancestors, call, signal, reportCleanupFailure }: InvocationExecution,
  ): InvocationScope {
    const { owner, path } = environment
    const trace = this.#traceAdmission(environment, pins !== undefined, ancestors, call)
    const invocation: InvocationScope = new InvocationScope(
      (reference) => {
        const access = reference as ServiceAccess
        const found = this.#lookupInvocation(environment, access)
        if (!found || serviceMetadata(found.service).registration) return undefined
        return this.#invocationOperations(access, found, invocation.signal, call, path)
      },
      {
        signal,
        trace,
        reportCleanupFailure,
        forkScope: (work, body, reportCleanupFailure) => {
          const lifecycle = this.#lifecycle
          const child = lifecycle ? this.#nextCall++ : undefined
          lifecycle?.emit({ kind: 'local-scope', parent: call!, work, call: child! })
          return this.#runInvocation(
            environment,
            { call: child, signal: invocation.signal, reportCleanupFailure },
            body,
          )
        },
        resourceOf: (reference) => {
          const service = reference as EffectService
          if (!owner.instance.definition.resources.has(service)) return undefined
          return (raw) => operationTable(service, raw)
        },
      },
    )
    return invocation
  }

  #endInvocation({ view }: InvocationEnvironment, { pins, call }: InvocationExecution): void {
    const cleanupMayProgress = pins && this.#releaseInvocation(pins, view)
    if (call !== undefined) this.#lifecycle?.emit({ kind: 'ack', call })
    // Only the last call on a draining episode can newly enable cleanup.
    if (cleanupMayProgress) this.#pump()
  }

  async #runInvocation<T>(
    environment: InvocationEnvironment,
    execution: InvocationExecution,
    body: (facade: object) => T | PromiseLike<T>,
  ): Promise<T> {
    try {
      const invocation = this.#createInvocation(environment, execution)
      if (execution.deferBody) await Promise.resolve()
      return await invocation.run((scope) => body(this.#callFacade(scope, environment, execution.call)))
    } finally {
      this.#endInvocation(environment, execution)
    }
  }

  #withPublication(
    scope: InvocationScope,
    parent: number | undefined,
    reference: ServiceAccess,
    binding: Binding,
    body: (operations: InvocationOperations) => unknown,
  ): Promise<unknown> {
    scope.assertOpen()
    if (!scope.ownsExecution()) {
      throw new TypeError('The invocation scope belongs to another actor.')
    }
    if (typeof body !== 'function' || types.isProxy(body) || types.isGeneratorFunction(body)) {
      throw new TypeError('Expected a callable publication body.')
    }
    const watch = binding.publication
    if (!watch) throw new TypeError('This service binding does not have a derived publication.')
    const projection = projectionMetadata(reference)
    const members = [...binding.operations.keys()].filter(
      (name) => !projection || projection.invoke.has(name),
    )
    if (members.length === 0) throw new TypeError('The publication has no granted methods.')

    const lifecycle = this.#lifecycle
    const chronological = this.#chronological
    const lane = lifecycle?.service(binding.lane)
    const provider = binding.episode.id
    const lease = watch.retain(true)
    const operations = new Map(
      members.map((name) => [name, async (...args: never[]) => lease.invoke(name, args)]),
    )
    let child: number | undefined
    return scope.trackContinuation(
      async () => {
        const trace =
          lifecycle &&
          invocationTraceScope(
            [
              {
                service: () => lane!,
                emit: (action) =>
                  lifecycle.invocation(child!, action, undefined, action.kind !== 'ack'),
              },
            ],
            () => provider,
          )
        const invocation = new InvocationScope(() => undefined, { signal: scope.signal, trace })
        try {
          return await invocation.run((owned) =>
            body(
              owned.ownedOperations(operations, (name, work) => {
                if (!lifecycle) return
                const authority = projection && lifecycle.authority(reference, name, binding.lane)
                lifecycle.invocation(
                  child!,
                  { kind: 'call-start', ticket: work, provider: [lane!, provider] },
                  authority,
                  false,
                )
                chronological?.emit({
                  kind: 'publication-member-start',
                  ...lease.receipt!,
                  scope: child!,
                  work,
                  lane: lane!,
                  provider,
                  member: authority?.member ?? lifecycle.member(binding.lane, name),
                })
              }),
            ),
          )
        } finally {
          lifecycle?.record({ kind: 'ack', call: child! })
          chronological?.emit({ kind: 'publication-close', ...lease.receipt!, scope: child! })
          lease.release()
        }
      },
      (work) => {
        if (!lifecycle) return
        child = this.#nextCall++
        const authority = projection && lifecycle.authority(reference, members[0], binding.lane)
        lifecycle.record({ kind: 'local-scope', parent: parent!, work, call: child })
        chronological?.emit({
          kind: 'publication-open',
          ...lease.receipt!,
          scope: child,
          parent: parent!,
          work,
          lane: lane!,
          provider,
          ...(authority && { projection: authority.projection }),
        })
      },
    )
  }

  #callFacade(
    scope: InvocationScope,
    environment: InvocationEnvironment,
    call: number | undefined,
  ): object {
    const { own, path, owner } = environment
    const available = (reference: ServiceAccess) => {
      const destination = this.#lookupInvocation(environment, reference)
      if (destination && destination.episode.id !== own) return destination
      throw new TypeError('Service is outside this invocation’s pinned bindings.')
    }
    return Object.freeze({
      signal: scope.signal,
      withScope: (body: (facade: object) => unknown) => {
        if (typeof body !== 'function' || types.isProxy(body) || types.isGeneratorFunction(body)) {
          throw new TypeError('Expected a callable scope body.')
        }
        return scope.fork(body)
      },
      withPublication: (service: ServiceAccess, body: (operations: InvocationOperations) => unknown) =>
        this.#withPublication(scope, call, service, available(service), body),
      use: (service: ServiceAccess) => {
        available(service)
        return scope.use(service)
      },
      acquire: scope.acquire.bind(scope),
      ...(own !== undefined && {
        self: (service: EffectService) => {
          if (
            !owner.instance.definition.provisions.has(service) ||
            this.#lookupInvocation(environment, service)?.episode.id !== own
          ) {
            throw new TypeError('Service is outside this provider’s own provisions.')
          }
          return scope.use(service)
        },
      }),
      dispatch: (service: EffectService, target: RegistryKey, request: unknown) => {
        scope.assertOpen()
        const destination = available(service)
        if (serviceMetadata(service).registration !== 'selection') {
          throw new TypeError('Expected a registry service.')
        }
        return scope.track((work) => {
          const route = this.#lifecycle?.route(
            destination.lane,
            'selection',
            'value',
            destination.episode.id,
            {
              caller: call!,
              work,
            },
          )
          return this.#dispatch(
            destination,
            rawRegistryPosition(target),
            request,
            scope.signal,
            route,
            path,
          )
        }, service)
      },
      emit: (service: EffectService, topic: string, payload: unknown) => {
        scope.assertOpen()
        const destination = available(service)
        if (serviceMetadata(service).registration !== 'broadcast') {
          throw new TypeError('Expected an event service.')
        }
        return scope.track((work) => {
          const route = this.#lifecycle?.route(
            destination.lane,
            'broadcast',
            'value',
            destination.episode.id,
            {
              caller: call!,
              work,
            },
          )
          return this.#emit(destination, topic, payload, scope.signal, route, path)
        }, service)
      },
    })
  }

  async #invokeProvider(
    binding: Binding,
    operation: ScopedOperation,
    args: never[],
    signal: AbortSignal,
    parent: number | undefined,
    work: number,
    path?: ProviderPath,
  ): Promise<unknown> {
    if (path?.has(operation.identity)) {
      throw new TypeError('A scoped provider operation cannot reenter itself.')
    }
    const owner = binding.episode
    const view = this.#captureInvocationView(owner)
    const invocationPins = this.#pinInvocation(owner, owner, view)
    if (!invocationPins) throw new TypeError('The provider’s invocation view is closed.')
    const lifecycle = this.#lifecycle
    const call = lifecycle ? this.#nextCall++ : undefined
    lifecycle?.emit({
      kind: 'provider-call',
      parent: parent!,
      work,
      call: call!,
      service: lifecycle.service(binding.lane),
      generation: owner.id,
      pins: [...invocationPins.pins].map(({ id }) => id),
    })
    const nested = new Set(path).add(operation.identity)
    return this.#runInvocation(
      { owner, anchor: owner, view, path: nested, own: owner.id },
      { ...invocationPins, call, signal },
      (facade) => {
        const result = operation.run(facade, args)
        if (!types.isPromise(result)) {
          throw new TypeError('A scoped provider operation must return a promise.')
        }
        return result
      },
    )
  }

  #traceAdmission(
    environment: InvocationEnvironment,
    recordLegacy: boolean,
    ancestors: readonly number[] | undefined,
    call: number | undefined,
  ): InvocationTraceScope | undefined {
    if (!this.#lifecycle && (!recordLegacy || !this.#trace)) return
    const { owner, anchor, view } = environment
    const targets: InvocationTraceTarget[] = []
    const { realm } = owner.instance
    const identity = (reference: object, resource: boolean) => {
      const service = physicalService(reference as ServiceAccess)
      return resource
        ? ownLane(realm, service)
        : this.#lookupInvocation(environment, reference as ServiceAccess)!.lane
    }
    // Standalone traces treat a local scope as one held parent work item.
    const legacy = recordLegacy && this.#trace
    if (legacy) {
      const providers = [...view.values()].map((binding): TracedProvider => [
        legacy.service(binding.lane),
        binding.episode.id,
      ])
      const invocation = legacy.admit({
        owner: owner.id,
        registry: anchor.id,
        providers,
        ancestors: ancestors!,
        resources: [...owner.instance.definition.resources].map((service) =>
          legacy.service(ownLane(realm, service)),
        ),
      })
      targets.push({
        legacy: true,
        service: (reference, resource) => legacy.service(identity(reference, resource)),
        emit: (action) => legacy.emit({ invocation, ...action }),
      })
    }
    const lifecycle = this.#lifecycle
    if (lifecycle) {
      targets.push({
        service: (reference, resource) => lifecycle.service(identity(reference, resource)),
        emit: (action, authority) => lifecycle.invocation(call!, action, authority),
      })
    }
    return invocationTraceScope(
      targets,
      (reference) => this.#lookupInvocation(environment, reference as ServiceAccess)?.episode.id,
    )
  }

  #assertHostDispatch(): void {
    this.#assertOrchestration()
    if (isBusinessInvocation())
      throw new TypeError('Use the invocation scope for calls from a business callback.')
  }

  #assertLifecycleWait(): void {
    this.#assertOrchestration()
    if (isBusinessInvocation()) {
      throw new TypeError(
        'Lifecycle waiting is unavailable in business callbacks. Use requestDispose to request retirement without waiting.',
      )
    }
    if (isManagedRelease())
      throw new TypeError('Lifecycle waiting is unavailable during managed resource release.')
  }

  #assertOrchestration(): void {
    if (activationDepth !== 0 || activationWork.getStore()) {
      throw new TypeError('Use the activation scope during component activation.')
    }
    if (startupWork.getStore())
      throw new TypeError('Startup drivers cannot orchestrate or dispatch through a lifecycle runtime.')
  }

  #instance(handle: ComponentHandle): Instance {
    const instance = this.#handles.get(handle)
    if (!instance) throw new TypeError('Expected a component handle owned by this runtime.')
    return instance
  }

  #allocate(
    ref: Component,
    config: unknown,
    segment:
      readonly [kind: 'root' | 'spawn', index: number] | readonly [kind: 'reaction', edge: number],
    realm: Realm,
    parent?: Episode,
    subject?: Binding,
  ): Instance {
    let resolveRetired!: () => void
    const retired = new Promise<void>((resolve) => {
      resolveRetired = resolve
    })
    const definition = componentMetadata(ref)
    // Native Promise allocation can reenter before this instance is indexed.
    if (subject && (!parent || !this.#reactionReady(parent, subject, definition))) {
      throw new TypeError('The reaction no longer has two live endpoints and all required captures.')
    }
    const id = this.#nextInstance++
    const scopeSegment: ScopeSegment =
      segment[0] === 'reaction' ? ['reaction', segment[1], id] : segment
    const instance: Instance = {
      id,
      scope: Object.freeze([Object.freeze(scopeSegment), ...(parent?.instance.scope ?? [])]),
      definition,
      realm,
      config,
      parent,
      subject,
      retired,
      resolveRetired,
      wanted: true,
    }
    this.#instances.add(instance)
    parent?.children.add(instance)
    if (subject) (subject.episode.subjectEffects ??= new Set()).add(instance)
    const trace = this.#lifecycle
    if (trace) {
      const component = trace.component(ref, realm)
      const realmId = trace.realm(realm)
      if (parent && subject) {
        trace.emit({
          kind: 'attach-reaction',
          owner: parent.id,
          subject: subject.episode.id,
          service: trace.service(subject.lane),
          edge: segment[1],
          component,
          instance: id,
        })
      } else if (parent) {
        trace.emit({ kind: 'spawn', generation: parent.id, instance: id, component, slot: segment[1] })
      } else {
        trace.emit({
          kind: 'root',
          instance: id,
          component,
          root: segment[1],
          ...(realmId !== undefined && { realm: realmId }),
        })
      }
    }
    return instance
  }

  #selectExport(lane: Lane): Selection<Binding> {
    return selectByPriority(this.#exports.get(lane) ?? [], (binding) =>
      binding.episode.phase === 'active' ? (binding.priority ?? -1) : -1,
    )
  }

  #local(instance: Pick<Instance, 'parent'>, service: EffectService): Binding | undefined {
    for (let owner = instance.parent; owner; owner = owner.instance.parent) {
      const binding = owner.provided.get(service)
      if (binding && binding.priority === undefined) return binding
    }
    return undefined
  }

  #reactionReady(parent: Episode, subject: Binding, definition: ComponentMetadata): boolean {
    return (
      this.#activeLineage(parent) &&
      this.#current(parent) &&
      this.#activeLineage(subject.episode) &&
      this.#current(subject.episode) &&
      this.#view({ parent, subject, definition, realm: parent.instance.realm }) !== undefined
    )
  }

  #view(instance: Pick<Instance, 'parent' | 'definition' | 'realm' | 'subject'>): View | undefined {
    const { parent, definition, realm, subject } = instance
    if (parent && parent.phase !== 'active') return undefined
    if (subject && subject.episode.phase !== 'active') return undefined
    const view = new Map<EffectService, Binding>()
    for (const { service, local, optional } of definition.dependencies) {
      let binding: Binding | undefined
      if (subject?.service === service) binding = subject
      else if (local) binding = this.#local(instance, service)
      else if (parent) binding = parent.view.get(service)
      else {
        const selected = this.#selectExport(dependencyLane(realm, service))
        if (selected.kind === 'value') binding = selected.value
      }
      if (binding?.episode.phase === 'active') view.set(service, binding)
      else if (!optional) return undefined
    }
    return view
  }

  #inheritedGlobalsFresh(instance: Instance): boolean {
    const { parent, subject, definition } = instance
    if (!parent) return true
    for (const { service, local, optional } of definition.dependencies) {
      if (local || subject?.service === service) continue
      const captured = parent.view.get(service)
      if (!captured) {
        if (!optional) return false
        continue
      }
      if (captured.episode.phase !== 'active') return false
      // An explicit reaction subject remains pinned in descendants that inherit it.
      let owner: Episode | undefined = parent
      while (owner?.view.get(service) === captured && owner.instance.subject !== captured) {
        owner = owner.instance.parent
      }
      if (owner?.view.get(service) === captured && owner.instance.subject === captured) continue
      const selected = this.#selectExport(captured.lane)
      if (selected.kind !== 'value' || selected.value !== captured) return false
    }
    return true
  }

  #current(episode: Episode): boolean {
    if (!episode.instance.wanted) return false
    const view = this.#view(episode.instance)
    return view !== undefined && sameView(view, episode.view)
  }

  #stale(episode: Episode | undefined): episode is Episode {
    return (episode?.phase === 'active' || episode?.phase === 'starting') && !this.#current(episode)
  }

  #startupBinding(episode: Episode, reference: ServiceAccess): Binding {
    if (!episode.instance.definition.grants.has(reference)) {
      throw new TypeError('Service is outside this startup’s declared dependencies.')
    }
    const binding = episode.view.get(physicalService(reference))
    if (!binding || binding.episode.phase !== 'active' || !binding.published) {
      throw new TypeError('The captured dependency has no active published startup data.')
    }
    return binding
  }

  #recordPublished(binding: Binding): void {
    const trace = this.#lifecycle
    if (!trace || !binding.published) return
    const { lane, episode } = binding
    for (const [name, value] of binding.published) {
      trace.emit({
        kind: 'snapshot-seal',
        generation: episode.id,
        service: trace.service(lane),
        member: trace.member(lane, name),
        value: canonicalJson(value),
      })
    }
  }

  #unsettled(includeRetirements = false): boolean {
    for (const { episode } of this.#instances) {
      if (episode?.phase === 'starting' || episode?.phase === 'draining') return true
      if (
        episode?.derivations?.some(
          ({ watch }) => watch.pending || (includeRetirements && watch.retirementPending),
        )
      )
        return true
    }
    return false
  }

  #own(
    episode: Episode,
    run: UndoAction,
    resource: LifecycleTraceResource,
    binding?: Binding,
    token = this.#lifecycle ? this.#nextToken++ : undefined,
    registration?: { readonly position: number; readonly priority: number; readonly orderKey?: string },
    authority?: LifecycleProjectionAuthority,
    data?: TraceDataOwnership,
    timer?: LifecycleTraceTimer,
  ): void {
    const trace = this.#lifecycle
    const undo =
      resource === 'sync-resource' ? () => runManagedRelease(() => Promise.resolve(run())) : run
    if (!trace || token === undefined) {
      episode.undo.push(undo)
      return
    }
    episode.undo.push({ run: undo, token })
    const ownership = {
      kind: 'own' as const,
      generation: episode.id,
      token,
      resource,
      ...(binding && { binding: [trace.service(binding.lane), binding.episode.id] as const }),
      ...registration,
      ...(authority && { authority }),
      ...(timer && { timer }),
    }
    if (data) trace.emit(ownership, { data })
    else trace.emit(ownership)
  }

  #registerTimer(
    episode: Episode,
    mode: LifecycleTraceTimer['mode'],
    delay: number,
    body: TimerBody,
    options: ManagedTimerOptions | undefined,
  ): void {
    const token = this.#lifecycle ? this.#nextToken++ : undefined
    let reported = false
    const reportFailure = (error: unknown) => {
      if (reported) return
      reported = true
      const failures = (this.#timerFailures ??= [])
      failures.push({ instance: episode.instance.id, generation: episode.id, error })
    }
    const timer = managedTimer(
      mode,
      delay,
      body,
      options,
      () => episode.phase === 'active',
      (callback) => this.#runTimer(episode, token, callback, reportFailure),
    )
    this.#own(
      episode,
      timer.release,
      'sync-resource',
      undefined,
      token,
      undefined,
      undefined,
      undefined,
      token === undefined ? undefined : { mode, delay },
    )
    const timers = (episode.armTimers ??= [])
    timers.push(timer.arm)
  }

  async #runTimer(
    episode: Episode,
    timer: number | undefined,
    body: TimerBody,
    reportFailure: (error: unknown) => void,
  ): Promise<void> {
    const invocation = this.#prepareInvocation(episode, episode)
    if (!invocation) return
    const { environment, pins, ancestors } = invocation
    const lifecycle = this.#lifecycle
    const call = lifecycle ? this.#nextCall++ : undefined
    if (lifecycle) {
      lifecycle.emit({
        kind: 'timer-call',
        timer: timer!,
        call: call!,
        owner: episode.id,
        registry: episode.id,
        pins: [...pins].map(({ id }) => id),
        providers: [...environment.view.values()].map((binding) => [
          lifecycle.service(binding.lane),
          binding.episode.id,
        ]),
        ancestors,
        resources: [...episode.instance.definition.resources].map((service) =>
          lifecycle.service(ownLane(episode.instance.realm, service)),
        ),
      })
    }
    const signal = episode.stop.signal
    try {
      await this.#runInvocation(environment, { pins, ancestors, call, signal }, (facade) =>
        body(facade as CallScope),
      )
    } catch (error) {
      if (!signalAborted.call(signal) || error !== signalReason.call(signal)) {
        reportFailure(error)
      }
    }
  }

  #publish(episode: Episode): void {
    episode.phase = 'active'
    episode.published = true
    for (const binding of episode.provided.values()) {
      if (binding.priority === undefined) continue
      let providers = this.#exports.get(binding.lane)
      if (!providers) this.#exports.set(binding.lane, (providers = new Set()))
      providers.add(binding)
    }
    this.#lifecycle?.emit({ kind: 'publish', generation: episode.id })
    if (episode.startup?.legacyTrace)
      this.#startupTrace?.push({ kind: 'publish', generation: episode.id })
    this.#trace?.emit({ kind: 'publish', generation: episode.id })
    this.#chronological?.emit({ kind: 'visibility-cut', action: 'publish', generations: [episode.id] })
    this.#completeVisibility(
      episode.derivations || (episode.dataUpdates && this.#reactiveWatches?.size)
        ? () => {
            if (episode.derivations) {
              const index = (this.#reactiveWatches ??= new Map())
              for (const subscription of episode.derivations) {
                for (const binding of subscription.bindings) {
                  let entries = index.get(binding)
                  if (!entries) index.set(binding, (entries = new Set()))
                  entries.add(subscription)
                }
                subscription.watch.open()
              }
            }
            if (episode.dataUpdates) {
              this.#refreshReactive(
                episode.dataUpdates,
                episode.derivations && new Set(episode.derivations),
              )
            }
          }
        : undefined,
    )
    const timers = episode.armTimers
    delete episode.armTimers
    for (const arm of timers ?? []) arm()
  }

  #completeVisibility(updateWatches?: () => void): void {
    if (!updateWatches) {
      this.#chronological?.emit({ kind: 'visibility-end' })
      return
    }
    const tasks: (() => void)[] = []
    this.#reactiveVisibilityTasks = tasks
    try {
      updateWatches()
    } finally {
      this.#reactiveVisibilityTasks = undefined
      this.#chronological?.emit({ kind: 'visibility-end' })
      // A native async hook can reenter synchronously as each microtask is submitted.
      for (const task of tasks) queueMicrotask(task)
    }
  }

  #scheduleReactive(task: () => void): void {
    if (this.#reactiveVisibilityTasks) this.#reactiveVisibilityTasks.push(task)
    else queueMicrotask(task)
  }

  #reactiveLane(lane: Lane): number {
    if (this.#lifecycle) return this.#lifecycle.service(lane)
    const lanes = (this.#reactiveLanes ??= new WeakMap())
    const known = lanes.get(lane)
    if (known !== undefined) return known
    const id = this.#nextReactiveLane++
    lanes.set(lane, id)
    return id
  }

  #unsubscribeReactive(
    subscription: ReactiveSubscription,
    index: Map<Binding, Set<ReactiveSubscription>>,
  ): void {
    for (const binding of subscription.bindings) {
      const entries = index.get(binding)
      entries?.delete(subscription)
      if (!entries?.size) index.delete(binding)
    }
  }

  #refreshReactive(bindings: Iterable<Binding>, opened?: ReadonlySet<ReactiveSubscription>): void {
    const index = this.#reactiveWatches
    if (!index?.size) return
    const affected = new Set<ReactiveSubscription>()
    for (const binding of bindings) {
      for (const subscription of index.get(binding) ?? []) {
        if (!opened?.has(subscription)) affected.add(subscription)
      }
    }
    for (const subscription of affected) {
      subscription.watch.refresh()
      if (subscription.watch.closed) this.#unsubscribeReactive(subscription, index)
    }
  }

  async #runStartup(
    episode: Episode,
    jobs: readonly StartupJob[],
    startup: PendingStartup,
  ): Promise<void> {
    const current = () => episode.phase === 'starting' && this.#current(episode)
    let ready = false
    try {
      for (const [job, scheduled] of jobs.entries()) {
        if (!current()) return
        this.#lifecycle?.emit({ kind: 'startup-job-start', generation: episode.id, job })
        let prepared = false
        try {
          prepared =
            scheduled.mode === 'scope'
              ? await scheduled.run(startup, current, job)
              : await this.#runStartupLease(episode, startup, job, scheduled.lease, current)
          prepared = prepared && current()
        } finally {
          this.#lifecycle?.emit({
            kind: 'startup-job-end',
            generation: episode.id,
            job,
            successful: prepared,
          })
        }
        if (!prepared) {
          if (current()) throw new TypeError('The current startup job did not finish preparation.')
          return
        }
      }
      if (episode.provided.size !== episode.instance.definition.provisions.size) {
        throw new TypeError(`${episode.instance.definition.name} omitted a provision.`)
      }
      ready = true
    } catch (error) {
      if (current()) {
        episode.instance.failure = { error, view: episode.view }
        this.#lifecycle?.emit({ kind: 'fault', generation: episode.id })
        this.#close(episode)
      }
    } finally {
      // A stale worker joins the same sweep as any other stale generation.
      if (episode.phase === 'starting' && !current()) this.#pump()
      startup.pending = false
      this.#lifecycle?.emit({ kind: 'startup-done', generation: episode.id })
      if (ready && current()) this.#publish(episode)
      this.#pump()
    }
  }

  #runStartupLease(
    episode: Episode,
    startup: PendingStartup,
    job: number,
    lease: StartupTicket,
    current: () => boolean,
  ): Promise<boolean> {
    const ticket = startup.nextTicket++
    const emit = this.#startupTicketTrace(episode, ticket)
    const run = () => startupWork.run({ episode }, () => lease.undo(emit))
    const lifecycle = this.#lifecycle
    if (lifecycle) {
      const token = this.#nextToken++
      episode.undo.push({ run, token })
      lifecycle.emit({ kind: 'startup-lease', generation: episode.id, job, ticket, token })
    } else {
      episode.undo.push(run)
    }
    return startupWork.run({ episode }, () => lease.run(startup.controller.signal, current, emit))
  }

  #startupTicketTrace(
    episode: Episode,
    ticket: number,
  ): ((kind: StartupTicketAction) => void) | undefined {
    const lifecycle = this.#lifecycle
    const legacy = episode.startup?.legacyTrace
    if ((!this.#startupTrace || !legacy) && !lifecycle) return undefined
    const generation = episode.id
    return (action) => {
      if (legacy) this.#startupTrace?.push({ kind: action, generation, ticket })
      lifecycle?.emit({ kind: 'startup', generation, ticket, action })
    }
  }

  #activate(instance: Instance, view: View): void {
    const { definition } = instance
    const holds = new Set([...view.values()].map(({ episode }) => episode))
    const episode: Episode = {
      id: this.#nextGeneration++,
      instance,
      view,
      holds,
      provided: new Map(),
      children: new Set(),
      undo: [],
      stop: new AbortController(),
      phase: 'activating',
      dependents: 0,
      calls: 0,
      published: false,
      cleaning: false,
      legacyStartupProjection:
        this.#startupTrace !== undefined &&
        (!instance.parent || instance.parent.legacyStartupProjection) &&
        [...holds].every((provider) => provider.legacyStartupProjection),
    }
    instance.episode = episode
    for (const provider of holds) provider.dependents++
    const trace = this.#lifecycle
    if (trace) {
      trace.emit({
        kind: 'begin',
        instance: instance.id,
        generation: episode.id,
        view: [...view.values()].map((binding) => [trace.service(binding.lane), binding.episode.id]),
      })
    }
    const jobs: StartupJob[] = []
    const schedule = (job: StartupJob) => {
      const index = jobs.length
      jobs.push(job)
      trace?.emit({ kind: 'startup-job', generation: episode.id, job: index, mode: job.mode })
    }
    const reserve = (lease: StartupTicket) => schedule({ mode: 'legacy', lease })
    let remaining = definition.maxEffects
    let fault: { error: unknown } | undefined
    const guarded = <T>(operation: () => T): T => {
      if (episode.phase !== 'activating') throw new TypeError('The activation scope is closed.')
      if (fault) throw fault.error
      try {
        return operation()
      } catch (error) {
        fault = { error }
        throw error
      }
    }
    const effect = <T>(operation: () => T): T =>
      guarded(() => {
        if (remaining === 0)
          throw new RangeError(`${definition.name} exceeded its activation effect bound.`)
        remaining--
        if (!trace) return operation()
        trace.emit({ kind: 'effect', generation: episode.id })
        let successful = false
        try {
          const result = operation()
          successful = true
          return result
        } finally {
          trace.emit({ kind: 'effect-end', generation: episode.id, successful })
        }
      })
    const bindingOf = (reference: ServiceAccess) => {
      const service = physicalService(reference)
      const meta = serviceMetadata(service)
      const owned = definition.provisions.has(reference as EffectService)
      const granted = definition.grants.has(reference)
      if (!owned && !granted)
        throw new TypeError(`${definition.name} has no capability for ${meta.name}.`)
      const provision = owned ? episode.provided.get(service) : undefined
      return provision ?? (granted ? view.get(service) : undefined)
    }
    const capability = (reference: ServiceAccess, binding: Binding | undefined) => {
      if (!binding) throw new TypeError('The construction capability is unavailable.')
      const projection = projectionMetadata(reference)
      const authority =
        projection && trace && ((member: string) => trace.authority(reference, member, binding.lane))
      const commit = (
        key: RegistryKey,
        handler: Callback,
        priority?: number,
        orderKey?: string,
        member?: string,
        metadata?: RegistrationMetadata,
      ) => {
        if (typeof handler !== 'function') throw new TypeError('Expected a registration callback.')
        const registration = trace ? this.#nextToken++ : undefined
        const rank = priorityOf(priority)
        let position: number | undefined
        const undo = binding.registry.register(
          key,
          episode,
          handler,
          rank,
          registration,
          trace &&
            ((canonical) => {
              position = trace.position(binding.registry, canonical)
            }),
          orderKey,
          metadata,
        )
        this.#own(
          episode,
          undo,
          'registry',
          binding,
          registration,
          position === undefined
            ? undefined
            : { position, priority: rank, ...(orderKey !== undefined && { orderKey }) },
          member === undefined ? undefined : authority?.(member),
        )
      }
      const { protocol, registration, projectors } = serviceMetadata(binding.service)
      if (protocol) {
        return protocolActivation(
          protocol,
          {
            register: (member, key, handler, priority, orderKey, metadata) =>
              commit(key, handler, priority, orderKey, member, metadata),
            contribute: (member, key, value, priority) => {
              const token = trace ? this.#nextToken++ : undefined
              const catalog = this.#catalog(binding)
              let data: TraceDataOwnership | undefined
              const undo = catalog.add(
                key,
                episode,
                value,
                priority,
                token,
                this.#chronological &&
                  ((canonical, rank, value) => {
                    data = { position: trace!.position(catalog, canonical), priority: rank, value }
                  }),
              )
              this.#own(episode, undo, 'data', binding, token, undefined, authority?.(member), data)
              const dataUpdates = (episode.dataUpdates ??= new Set())
              dataUpdates.add(binding)
            },
          },
          effect,
          projection?.activate,
        )
      }
      if (registration === 'broadcast') return eventCapability(commit, effect)
      if (registration === 'selection') return registryCapability(commit, effect, projectors)
      throw new TypeError('The construction capability is unavailable.')
    }
    const provision = (
      service: EffectService,
      implementation: unknown,
      asynchronous = false,
      job?: number,
      derive?: TraceDeriveProvision,
    ): Binding => {
      const { name } = serviceMetadata(service)
      if (!definition.provisions.has(service) || episode.provided.has(service)) {
        throw new TypeError(`Unexpected provision of ${name} by ${definition.name}.`)
      }
      const binding: Binding = {
        service,
        lane: ownLane(instance.realm, service),
        episode,
        priority: definition.provisions.get(service),
        operations: asynchronous ? new Map() : operationTable(service, implementation, episode),
        published: asynchronous ? undefined : publishedTable(service, implementation),
        registry: new CallbackRegistry(),
      }
      episode.provided.set(service, binding)
      if (trace) {
        const name = trace.service(binding.lane)
        if (job === undefined) {
          const receipt = {
            kind: 'provide' as const,
            generation: episode.id,
            service: name,
            asynchronous,
          }
          if (derive && 'sources' in derive) trace.emit({ ...receipt, derive })
          else if (derive) trace.emit(receipt, { derive })
          else trace.emit(receipt)
        } else {
          trace.emit({ kind: 'startup-provide', generation: episode.id, service: name, job })
        }
        this.#recordPublished(binding)
      }
      return binding
    }
    const chargeStartup = () => {
      if (remaining === 0) {
        throw new RangeError(`${definition.name} exceeded its startup effect bound.`)
      }
      remaining--
    }
    const reserveTask = (body: (...args: never[]) => unknown) => {
      episode.legacyStartupProjection = false
      schedule({
        mode: 'scope',
        run: (startup, current, job) =>
          runStartupTask(body, {
            episode,
            current,
            signal: startup.controller.signal,
            acquire: async <Lease>(driver: ResourceDriver<Lease>, canDeliver: () => boolean) => {
              let value!: Lease
              const lease = startupTicket(driver, (acquired) => {
                value = acquired
              })
              chargeStartup()
              if (!(await this.#runStartupLease(episode, startup, job, lease, canDeliver))) {
                throw new TypeError('The startup acquisition is no longer current.')
              }
              return value
            },
            provide: (service, implementation) => {
              chargeStartup()
              provision(service, implementation, false, job)
            },
            implement: (body) => describeScopedImplementation(episode, body),
            snapshotMembers: (reference) => {
              const binding = this.#startupBinding(episode, reference)
              const projection = projectionMetadata(reference)
              const names = [...binding.published!.keys()].filter(
                (name) => !projection || projection.startup.has(name),
              )
              if (!names.length) throw new TypeError('No published member is authorized for startup.')
              return names
            },
            snapshotValue: (reference, name) => {
              const binding = this.#startupBinding(episode, reference)
              const projection = projectionMetadata(reference)
              const value = binding.published!.get(name)
              if (value === undefined || (projection && !projection.startup.has(name))) {
                throw new TypeError('The published member is outside this startup’s authority.')
              }
              if (trace) {
                const { lane } = binding
                trace.emit({
                  kind: 'snapshot-read',
                  generation: episode.id,
                  job,
                  provider: binding.episode.id,
                  service: trace.service(lane),
                  member: trace.member(lane, name),
                  value: canonicalJson(value),
                  ...(projection && { authority: trace.authority(reference, name, lane) }),
                })
              }
              return value
            },
          }),
      })
    }
    const scope = Object.freeze({
      signal: episode.stop.signal,
      use: (service: ServiceAccess) => guarded(() => capability(service, bindingOf(service))),
      optional: (service: ServiceAccess) =>
        guarded(() => {
          const binding = bindingOf(service)
          return binding && capability(service, binding)
        }),
      has: (service: ServiceAccess) => guarded(() => bindingOf(service) !== undefined),
      implement: (body: unknown) => {
        const work = startupWork.getStore()
        if (
          episode.phase !== 'activating' &&
          (episode.phase !== 'starting' ||
            work?.episode !== episode ||
            !work.projection?.open ||
            !this.#current(episode))
        ) {
          throw new TypeError(
            'The provider implementation factory is outside its preparation lifetime.',
          )
        }
        return describeScopedImplementation(episode, body)
      },
      provide: (service: EffectService, implementation?: unknown) =>
        effect(() => {
          provision(service, implementation)
        }),
      derive: (input: unknown, output: EffectService, build: unknown) =>
        effect(() => {
          const admission = new Admission()
          const grouped = Array.isArray(input)
          const coordinates = grouped ? admission.array(input, []) : [input]
          if (!coordinates?.length || admission.diagnostics.length) {
            throw new TypeError(
              'A derivation requires a nonempty tuple of priority register observations.',
            )
          }
          const sources = coordinates.map((coordinate, index) => {
            const path = grouped ? [index] : []
            const cursor = admission.record(coordinate, path, ['service', 'member', 'keys'])
            const keys = admission.array(cursor?.keys, [...path, 'keys'])
            const reference = cursor?.service as ServiceAccess
            const member = cursor?.member
            if (
              !keys ||
              admission.diagnostics.length ||
              typeof member !== 'string' ||
              !definition.grants.has(reference)
            ) {
              throw new TypeError('Expected a declared priority register observation.')
            }
            const service = physicalService(reference)
            const binding = view.get(service)
            const descriptor = serviceMetadata(service).protocol?.members.get(member)
            const projection = projectionMetadata(reference)
            if (
              !binding ||
              descriptor?.kind !== 'data' ||
              descriptor.policy !== 'priority' ||
              (projection && !projection.invoke.has(member))
            ) {
              throw new TypeError('The priority register observation is unavailable.')
            }
            return {
              binding,
              key: dataPosition(descriptor.namespace, keys),
              reference,
              member,
              projection,
            }
          })
          const { name, protocol: target } = serviceMetadata(output)
          if (
            !target?.members.size ||
            [...target.members.values()].some(({ kind }) => kind !== 'operation')
          ) {
            throw new TypeError('A derivation requires an operational-only output protocol.')
          }
          if (typeof build !== 'function' || types.isProxy(build) || types.isGeneratorFunction(build)) {
            throw new TypeError('Expected a derivation builder function.')
          }
          const chronological = this.#chronological
          const coordinatesTrace = grouped || chronological ? trace : undefined
          const watchId = this.#reactiveTrace || coordinatesTrace ? this.#nextWatch++ : undefined
          const positions: TraceDeriveSource[] | undefined = coordinatesTrace ? [] : undefined
          const snapshots = sources.map(({ binding, key, reference, member, projection }) => {
            const catalog = this.#catalog(binding)
            return catalog.watchPriority(
              key,
              (owner) => owner.phase === 'active',
              coordinatesTrace &&
                ((canonical) => {
                  positions!.push({
                    service: coordinatesTrace.service(binding.lane),
                    provider: binding.episode.id,
                    position: coordinatesTrace.position(catalog, canonical),
                    ...(projection && {
                      authority: coordinatesTrace.authority(reference, member, binding.lane),
                    }),
                  })
                }),
            )
          })
          const bindings = new Set(sources.map(({ binding }) => binding))
          const watch = new ReactiveWatch({
            grouped,
            snapshots,
            current: () => episode.phase === 'active' && this.#current(episode),
            name,
            maxLeases: definition.maxEffects,
            build: (observation, scope) => Reflect.apply(build, undefined, [observation, scope]),
            normalize: (raw) => operationTable(output, raw),
            context: (body) => startupWork.run({ episode }, body),
            schedule: (task) => this.#scheduleReactive(task),
            change: () => this.#pump(),
            failure: (error) =>
              this.#cleanupFailures.push({
                instance: instance.id,
                generation: episode.id,
                error,
              }),
            trace: this.#reactiveTrace && {
              id: watchId!,
              owner: episode.id,
              ...(grouped
                ? {
                    sources: Object.freeze(
                      sources.map(({ binding }) =>
                        Object.freeze({
                          service: this.#reactiveLane(binding.lane),
                          provider: binding.episode.id,
                        }),
                      ),
                    ),
                  }
                : {
                    source: {
                      provider: sources[0]!.binding.episode.id,
                      service: trace?.service(sources[0]!.binding.lane),
                    },
                  }),
              emit: (event, observations, standaloneOnly) => {
                this.#reactiveTrace!.push(event)
                if (!chronological || standaloneOnly) return
                if (event.kind === 'attempt' && observations) {
                  const encoded = observations.map((observation) =>
                    observation.kind === 'value'
                      ? { kind: 'value' as const, value: canonicalJson(observation.value) }
                      : { kind: observation.kind },
                  )
                  chronological.emit({
                    kind: 'reactive',
                    event: grouped
                      ? { ...event, observations: encoded }
                      : { ...event, observation: encoded[0]! },
                  })
                } else {
                  chronological.emit({ kind: 'reactive', event })
                }
              },
            },
          })
          const implementation: Record<string, (...args: never[]) => Promise<unknown>> =
            Object.create(null)
          for (const name of target.members.keys()) {
            implementation[name] = (...args) => watch.call(name, args)
          }
          const intent =
            positions &&
            (grouped ? { watch: watchId!, sources: positions } : { watch: watchId!, ...positions[0]! })
          const binding = provision(output, implementation, false, undefined, intent)
          binding.publication = watch
          chronological?.emit({
            kind: 'publication-declare',
            watch: watchId!,
            lane: trace!.service(binding.lane),
            provider: episode.id,
            members: [...target.members.keys()].map((name) => trace!.member(binding.lane, name)),
          })
          const derivations = (episode.derivations ??= [])
          derivations.push({ bindings, watch })
        }),
      provideAsync: <Lease>(service: EffectService, driver: StartupProviderDriver<Lease, object>) =>
        effect(() => {
          const metadata = serviceMetadata(service)
          if (metadata.methods.length === 0 && !metadata.published?.length) {
            throw new TypeError('An async provision requires operations or published data.')
          }
          const operations = startupOperations(driver)
          const binding = provision(service, undefined, true)
          reserve(
            startupTicket(driver, (lease) => {
              const projection = { open: true }
              const implementation = startupWork.run({ episode, projection }, () => {
                try {
                  return operations(lease)
                } finally {
                  projection.open = false
                }
              })
              if (thenable(implementation)) {
                const invalid = () => {
                  throw new TypeError('Startup operations must be projected synchronously.')
                }
                return Promise.resolve(implementation).then(invalid, invalid)
              }
              const prepared = operationTable(service, implementation, episode)
              const sealed = publishedTable(service, implementation)
              binding.operations = prepared
              binding.published = sealed
              this.#recordPublished(binding)
            }),
          )
        }),
      start: <Value>(work: ResourceDriver<Value> | ((...args: never[]) => unknown)) =>
        effect(() =>
          isStartupBody(work)
            ? reserveTask(work)
            : reserve(startupTicket(work as ResourceDriver<Value>)),
        ),
      spawn: (component: Component, config: unknown) =>
        effect(() => {
          if (!definition.children.has(component))
            throw new TypeError(`${definition.name} has no declared edge to that child.`)
          this.#allocate(component, config, ['spawn', episode.children.size], instance.realm, episode)
        }),
      timeout: (delay: number, body: TimerBody, options?: ManagedTimerOptions) =>
        effect(() => this.#registerTimer(episode, 'timeout', delay, body, options)),
      interval: (delay: number, body: TimerBody, options?: ManagedTimerOptions) =>
        effect(() => this.#registerTimer(episode, 'interval', delay, body, options)),
      acquire: <Value>(driver: ActivationResourceDriver<Value>) =>
        effect(() => {
          const acquire = driverMethod(driver, 'acquire')
          const release = driverMethod(driver, 'release')
          if (!acquire || !release) throw new TypeError('Expected a resource driver.')
          const value = Reflect.apply(acquire, driver, [episode.stop.signal])
          let undo = () => Reflect.apply(release, driver, [value])
          // Looking up then can throw after the driver returned a raw lease.
          // Own that lease before inspecting its completion shape.
          this.#own(episode, () => undo(), 'sync-resource')
          if (thenable(value)) {
            const pending = Promise.resolve(value).then(
              (result) => ({ result }),
              (error: unknown) => ({ error }),
            )
            undo = async () => {
              const late = await pending
              if ('result' in late) await Reflect.apply(release, driver, [late.result as Value])
            }
            throw new TypeError('An activation resource must be acquired synchronously.')
          }
          return value
        }),
    })

    activationDepth++
    try {
      activationWork.run(true, () => {
        const result = definition.activate(scope, instance.config)
        if (thenable(result)) void Promise.resolve(result).catch(() => {})
        if (fault) throw fault.error
        if (result !== undefined) {
          throw new TypeError('A component activation must finish synchronously and return undefined.')
        }
      })
      if (
        !jobs.some((job) => job.mode === 'scope') &&
        episode.provided.size !== definition.provisions.size
      )
        throw new TypeError(`${definition.name} omitted a provision.`)
      if (jobs.length === 0) {
        this.#publish(episode)
      } else {
        const startup: PendingStartup = {
          controller: new AbortController(),
          legacyTrace: episode.legacyStartupProjection,
          pending: true,
          nextTicket: 0,
        }
        episode.startup = startup
        episode.phase = 'starting'
        trace?.emit({ kind: 'starting', generation: episode.id })
        if (this.#startupTrace && startup.legacyTrace) {
          const dependencies = new Set([...holds].map(({ id }) => id))
          if (instance.parent) dependencies.add(instance.parent.id)
          this.#startupTrace.push({
            kind: 'begin',
            generation: episode.id,
            dependencies: [...dependencies],
          })
          for (const ticket of jobs.keys()) {
            this.#startupTrace.push({ kind: 'reserve', generation: episode.id, ticket })
          }
        }
        void Promise.resolve().then(() => this.#runStartup(episode, jobs, startup))
      }
    } catch (error) {
      instance.failure = { error, view }
      trace?.emit({ kind: 'fault', generation: episode.id })
      this.#close(episode)
    } finally {
      activationDepth--
    }
  }

  #close(episode: Episode): void {
    this.#notifyClosed(this.#markClosed(episode))
  }

  #markClosed(episode: Episode): readonly Episode[] {
    const queued = [episode]
    const closed: Episode[] = []
    for (const current of queued) {
      if (current.phase === 'draining') continue
      current.phase = 'draining'
      if (current.published) this.#trace?.emit({ kind: 'close', generation: current.id })
      if (current.startup?.legacyTrace)
        this.#startupTrace?.push({ kind: 'close', generation: current.id })
      closed.push(current)
      const attached = current.subjectEffects
      const dependants = attached?.size ? new Set([...current.children, ...attached]) : current.children
      for (const child of dependants) {
        child.wanted = false
        if (child.episode) queued.push(child.episode)
      }
    }
    if (closed.length !== 0) {
      this.#lifecycle?.emit({
        kind: 'close',
        generation: episode.id,
        generations: closed.map(({ id }) => id),
      })
    }
    return closed
  }

  #notifyClosed(closed: readonly Episode[]): void {
    if (!closed.length) return
    this.#chronological?.emit({
      kind: 'visibility-cut',
      action: 'close',
      generations: closed.map(({ id }) => id),
    })
    const index = this.#reactiveWatches
    this.#completeVisibility(
      index?.size
        ? () => {
            const changed = new Set<Binding>()
            for (const episode of closed) {
              for (const subscription of episode.derivations ?? []) {
                subscription.watch.close()
                this.#unsubscribeReactive(subscription, index)
              }
              for (const binding of episode.provided.values()) {
                if (index.has(binding)) changed.add(binding)
              }
              for (const binding of episode.dataUpdates ?? []) {
                if (index.has(binding)) changed.add(binding)
              }
            }
            this.#refreshReactive(changed)
          }
        : undefined,
    )
    runRetirement(() => {
      for (const current of closed) {
        const controller = current.startup?.controller
        if (controller) startupWork.run({ episode: current }, () => controller.abort())
        current.stop.abort()
      }
    })
  }

  async #clean(episode: Episode): Promise<void> {
    const { instance } = episode
    const trace = this.#lifecycle
    trace?.emit({ kind: 'clean', generation: episode.id })
    while (episode.undo.length) {
      const undo = episode.undo.pop()!
      const run = typeof undo === 'function' ? undo : undo.run
      const token = typeof undo === 'function' ? undefined : undo.token
      if (token !== undefined) trace?.emit({ kind: 'claim', generation: episode.id, token })
      try {
        await run()
      } catch (error) {
        this.#cleanupFailures.push({ instance: instance.id, generation: episode.id, error })
      } finally {
        if (token !== undefined) trace?.emit({ kind: 'undo', generation: episode.id, token })
      }
    }
    for (const binding of episode.provided.values()) {
      const providers = this.#exports.get(binding.lane)
      providers?.delete(binding)
      if (providers?.size === 0) this.#exports.delete(binding.lane)
    }
    episode.provided.clear()
    for (const provider of episode.holds) provider.dependents--
    if (episode.published) {
      this.#trace?.emit({
        kind: 'dispose',
        generation: episode.id,
        baseReady: episode.dependents === 0 && episode.children.size === 0,
      })
    }
    if (episode.startup?.legacyTrace)
      this.#startupTrace?.push({ kind: 'dispose', generation: episode.id })
    delete instance.episode
    trace?.emit({ kind: 'finish', generation: episode.id })
    this.#pump()
  }

  #pump(): void {
    if (this.#pumping) {
      this.#pumpRequested = true
      return
    }
    this.#pumping = true
    try {
      let changed = true
      while (changed || this.#pumpRequested) {
        this.#pumpRequested = false
        const stale: Episode[] = []
        let before: number
        do {
          before = stale.length
          for (const instance of this.#instances) {
            const episode = instance.episode
            if (this.#stale(episode)) {
              if (!stale.length) this.#chronological?.emit({ kind: 'close-origin', mode: 'sweep' })
              for (const closed of this.#markClosed(episode)) stale.push(closed)
            }
          }
        } while (stale.length !== before)
        changed = stale.length !== 0
        this.#notifyClosed(stale)
        // A notification can invalidate other providers. New roots resolve the global view,
        // while children still inherit bindings from their live lexical owner.
        const rootsReady = !changed || ![...this.#instances].some(({ episode }) => this.#stale(episode))
        for (const instance of this.#instances) {
          const episode = instance.episode
          if (
            episode?.phase === 'draining' &&
            !episode.cleaning &&
            !episode.startup?.pending &&
            !episode.derivations?.some(({ watch }) => !watch.drained) &&
            episode.dependents === 0 &&
            episode.calls === 0 &&
            episode.children.size === 0 &&
            !episode.subjectEffects?.size
          ) {
            episode.cleaning = true
            this.#retirementScheduling?.emit({ kind: 'cleanup-queued', generation: episode.id })
            void Promise.resolve().then(() => this.#clean(episode))
          }
          if (episode) continue
          if (!instance.wanted) {
            this.#instances.delete(instance)
            if (instance.parent) instance.parent.children.delete(instance)
            else this.#rootIds.delete(instance.scope[0][1])
            instance.subject?.episode.subjectEffects?.delete(instance)
            this.#lifecycle?.emit({ kind: 'remove', instance: instance.id })
            instance.resolveRetired()
            changed = true
          } else if ((instance.parent || rootsReady) && (!instance.subject || !this.#pumpRequested)) {
            // An attachment waits for a fresh sweep after a reentrant host action.
            const view = this.#view(instance)
            if (
              view &&
              this.#inheritedGlobalsFresh(instance) &&
              (!instance.failure || !sameView(view, instance.failure.view))
            ) {
              delete instance.failure
              this.#activate(instance, view)
              changed = true
              // Check stale views before beginning the next newly enabled activation.
              break
            }
          }
        }
      }
    } finally {
      this.#pumping = false
    }
    this.#retirementScheduling?.emit({ kind: 'retirement-pump-end' })
    // Promise resolution can synchronously reenter through a native host hook.
    const waiters = this.#waiters
    if (waiters?.size && !this.#unsettled()) {
      this.#waiters = undefined
      for (const resolve of waiters) resolve()
    }
    const retirementWaiters = this.#retirementWaiters
    if (retirementWaiters?.size && !this.#unsettled(true)) {
      this.#retirementWaiters = undefined
      this.#retirementScheduling?.emit({ kind: 'retirement-drained' })
      for (const resolve of retirementWaiters) resolve()
    }
  }
}

Object.freeze(DirectRuntime.prototype)

export function createLifecycleRuntime(options: LifecycleOptions): LifecycleRuntime {
  const runtime = new DirectRuntime(options)
  Object.freeze(runtime)
  return runtime
}
