import { AsyncLocalStorage } from 'node:async_hooks'
import { types } from 'node:util'
import { runRetirement } from './chronological-trace.js'
import type { JsonValue } from '../model/program.js'
import type { TracePublicationLease } from './chronological-trace.js'
import type { PriorityObservation } from './data-catalog.js'
import type { ResourceDriver } from './invocation.js'
import type { RegistryKey } from './key-space.js'
import type { MethodSignature } from './operational.js'
import type { AnyCapabilityProjection, CapabilityProjection } from './projection.js'
import type {
  AnyServiceProtocol,
  DataMemberDescriptor,
  ProtocolPriorities,
} from './service-protocol.js'
import { startupTicket, type StartupTicket, type StartupTicketAction } from './startup.js'

export interface ReactiveObservation<Value> {
  readonly revision: number
  readonly observation: PriorityObservation<Value>
}

export interface DerivationScope {
  readonly signal: AbortSignal
  acquire<Lease>(driver: ResourceDriver<Lease>): Promise<Lease>
}

type WatchMembers<Reference> =
  Reference extends CapabilityProjection<infer Protocol, infer Invoke, infer _Activate, infer _Startup>
    ? Pick<ProtocolPriorities<Protocol>, Extract<Invoke, keyof ProtocolPriorities<Protocol>>>
    : Reference extends AnyServiceProtocol
      ? ProtocolPriorities<Reference>
      : never

export type WatchMember<Reference> = Extract<keyof WatchMembers<Reference>, string>

type InputOf<Reference, Member extends WatchMember<Reference>> =
  WatchMembers<Reference>[Member] extends DataMemberDescriptor<infer Keys, infer Value, 'priority'>
    ? { keys: Readonly<Keys>; value: Value }
    : never

export interface ReactiveSource<Reference, Member extends WatchMember<Reference>> {
  readonly service: Reference
  readonly member: Member
  readonly keys: InputOf<Reference, Member>['keys']
}

export type ObservationOf<Reference, Member extends WatchMember<Reference>> = ReactiveObservation<
  InputOf<Reference, Member>['value']
>

type Reference = AnyServiceProtocol | AnyCapabilityProjection

export interface ReactiveCoordinate {
  readonly service: Reference
  readonly member: string
  readonly keys: readonly RegistryKey[]
}

export type ReactiveCoordinates = readonly [ReactiveCoordinate, ...ReactiveCoordinate[]]

type InvalidMember<Ref extends Reference, Member, Keys> =
  Member extends WatchMember<Ref>
    ? Keys extends ReactiveSource<Ref, Member>['keys']
      ? never
      : Member
    : Member

type InvalidReference<Ref, Member, Keys> = Ref extends Reference
  ? InvalidMember<Ref, Member, Keys>
  : Ref

type ValidateSource<Available, Source> = Source extends {
  readonly service: infer Ref extends Available
  readonly member: infer Member
  readonly keys: infer Keys
}
  ? [InvalidReference<Ref, Member, Keys>] extends [never]
    ? Source
    : never
  : never

export type ValidateReactiveCoordinates<Available, Sources extends ReactiveCoordinates> = {
  readonly [Index in keyof Sources]: ValidateSource<Available, Sources[Index]>
}

type SourceObservation<Ref, Member> = Ref extends Reference
  ? Member extends WatchMember<Ref>
    ? ObservationOf<Ref, Member>['observation']
    : never
  : never

export interface ReactiveObservations<Sources extends ReactiveCoordinates> {
  readonly revision: number
  readonly observations: {
    readonly [Index in keyof Sources]: SourceObservation<
      Sources[Index]['service'],
      Sources[Index]['member']
    >
  }
}

interface GroupTraceSource {
  readonly service: number
  readonly provider: number
}

type ReactiveAction =
  | {
      readonly kind: 'watch'
      readonly owner: number
      readonly provider: number
      readonly service?: number
      readonly tokens: readonly number[]
    }
  | {
      readonly kind: 'watch-group'
      readonly owner: number
      readonly sources: readonly GroupTraceSource[]
      readonly tokens: readonly (readonly number[])[]
    }
  | { readonly kind: 'revision'; readonly revision: number; readonly tokens: readonly number[] }
  | {
      readonly kind: 'revision-group'
      readonly revision: number
      readonly tokens: readonly (readonly number[])[]
    }
  | { readonly kind: 'attempt'; readonly revision: number; readonly draft: number }
  | { readonly kind: 'publish'; readonly revision: number; readonly draft: number }
  | {
      readonly kind: 'lease'
      readonly draft: number
      readonly ticket: number
      readonly action: StartupTicketAction
    }
  | { readonly kind: 'attempt-end'; readonly draft: number; readonly successful: boolean }
  | { readonly kind: 'retire' | 'finish'; readonly draft: number }
  | { readonly kind: 'call' | 'ack'; readonly draft: number; readonly call: number }
  | { readonly kind: 'close' }

export type ReactiveTraceEvent = ReactiveAction & { readonly watch: number }

export interface DerivationFailure {
  readonly service: string
  readonly revision: number
  readonly error: unknown
}

interface Snapshot {
  readonly tokens: readonly number[]
  readonly observation: PriorityObservation<JsonValue>
}
type Table = ReadonlyMap<string, MethodSignature>
type Observations = readonly PriorityObservation<JsonValue>[]
type BuildInput =
  ReactiveObservation<JsonValue> | { readonly revision: number; readonly observations: Observations }
type WatchTrace = {
  readonly id: number
  readonly owner: number
  readonly emit: (
    event: ReactiveTraceEvent,
    observations?: Observations,
    standaloneOnly?: boolean,
  ) => void
} & (
  | {
      readonly source: { readonly provider: number; readonly service?: number }
      readonly sources?: never
    }
  | { readonly sources: readonly GroupTraceSource[]; readonly source?: never }
)

interface WatchOptions {
  readonly grouped: boolean
  readonly snapshots: readonly (() => Snapshot)[]
  readonly current: () => boolean
  readonly name: string
  readonly maxLeases: number
  readonly build: (input: BuildInput, scope: DerivationScope) => unknown
  readonly normalize: (raw: unknown) => Table
  readonly context: <Result>(body: () => Result) => Result
  readonly schedule: (task: () => void) => void
  readonly change: () => void
  readonly failure: (error: unknown) => void
  readonly trace?: WatchTrace
}

interface Draft {
  readonly id: number
  readonly revision: number
  readonly controller: AbortController
  leases?: StartupTicket[]
  table?: Table
  retired: boolean
  calls: number
}

const attemptWork = new AsyncLocalStorage<Draft>()

/** Owns all drafts of a single subscription within one fixed pair of physical generations. */
export class ReactiveWatch {
  readonly #unfinished = new Set<Draft>()
  #open = false
  #snapshot?: readonly Snapshot[]
  #published?: Draft
  #latest?: Draft
  #failure?: DerivationFailure
  #revision = 0
  #nextDraft = 0
  #nextCall = 0

  constructor(readonly options: WatchOptions) {}

  get failure(): DerivationFailure | undefined {
    return this.#failure
  }
  get closed(): boolean {
    return !this.#open
  }
  get pending(): boolean {
    return this.#open && this.#latest !== undefined
  }
  get drained(): boolean {
    return this.#unfinished.size === 0
  }
  get retirementPending(): boolean {
    return this.#unfinished.size > (this.#published ? 1 : 0)
  }

  #emit(event: ReactiveAction, observations?: Observations, standaloneOnly?: boolean): void {
    if (this.options.trace)
      this.options.trace.emit({ ...event, watch: this.options.trace.id }, observations, standaloneOnly)
  }

  #observe(): readonly Snapshot[] {
    return this.options.snapshots.map((read) => read())
  }

  open(): void {
    this.#snapshot = this.#observe()
    this.#open = true
    const trace = this.options.trace
    if (trace?.sources) {
      this.#emit({
        kind: 'watch-group',
        owner: trace.owner,
        sources: trace.sources,
        tokens: Object.freeze(this.#snapshot.map(({ tokens }) => tokens)),
      })
    } else if (trace) {
      const { service, provider } = trace.source
      this.#emit({
        kind: 'watch',
        owner: trace.owner,
        provider,
        ...(service !== undefined && { service }),
        tokens: this.#snapshot[0]!.tokens,
      })
    }
    this.#schedule()
  }

  refresh(): void {
    if (!this.#open) return
    if (!this.options.current()) {
      this.close()
      return
    }
    const next = this.#observe()
    const previous = this.#snapshot!
    if (
      next.every(({ tokens }, i) => {
        const current = previous[i]!.tokens
        return (
          tokens.length === current.length && tokens.every((token, index) => token === current[index])
        )
      })
    )
      return
    this.#snapshot = next
    this.#failure = undefined
    this.#revision++
    if (this.options.trace) {
      if (this.options.grouped) {
        this.#emit({
          kind: 'revision-group',
          revision: this.#revision,
          tokens: Object.freeze(next.map(({ tokens }) => tokens)),
        })
      } else {
        this.#emit({ kind: 'revision', revision: this.#revision, tokens: next[0]!.tokens })
      }
    }
    this.#invalidate()
    this.#schedule()
  }

  close(): void {
    if (!this.#open) return
    this.#open = false
    this.#failure = undefined
    this.#emit({ kind: 'close' })
    this.#invalidate()
    const published = this.#published
    this.#published = undefined
    if (published) this.#retire(published)
  }

  #invalidate(): void {
    const draft = this.#latest
    this.#latest = undefined
    if (draft)
      this.options.schedule(() =>
        this.options.context(() => runRetirement(() => draft.controller.abort())),
      )
  }

  #schedule(): void {
    const draft: Draft = {
      id: this.#nextDraft++,
      revision: this.#revision,
      controller: new AbortController(),
      retired: false,
      calls: 0,
    }
    this.#latest = draft
    const observations = this.#snapshot!.map(({ observation }) => observation)
    this.options.schedule(() => {
      if (!this.#current(draft)) return
      void this.#run(draft, observations)
    })
  }

  #current(draft: Draft): boolean {
    return this.#open && this.#latest === draft && this.options.current()
  }

  async #run(draft: Draft, observations: Observations): Promise<void> {
    this.#unfinished.add(draft)
    this.#emit({ kind: 'attempt', draft: draft.id, revision: draft.revision }, observations)
    let scopeOpen = true
    let failure: { error: unknown } | undefined
    let acquisition: Promise<unknown> | undefined
    const scope: DerivationScope = Object.freeze({
      signal: draft.controller.signal,
      acquire: <Lease>(driver: ResourceDriver<Lease>): Promise<Lease> => {
        if (!scopeOpen || !this.#current(draft) || attemptWork.getStore() !== draft) {
          return handledRejection(new TypeError('The derivation acquisition scope is closed.'))
        }
        if (failure) return handledRejection(failure.error)
        if (acquisition) {
          const error = new TypeError(
            'Await the pending derivation acquisition before starting another.',
          )
          failure = { error }
          return handledRejection(error)
        }
        const ticket = draft.leases?.length ?? 0
        if (ticket === this.options.maxLeases) {
          const error = new RangeError('The derivation attempt exceeded its lease limit.')
          failure = { error }
          return handledRejection(error)
        }
        let value!: Lease
        let lease: StartupTicket
        try {
          lease = startupTicket(driver, (acquired) => {
            value = acquired
          })
        } catch (error) {
          failure = { error }
          return handledRejection(error)
        }
        const journal = (draft.leases ??= [])
        journal.push(lease)
        const work = lease
          .run(
            scope.signal,
            () => scopeOpen && !failure && this.#current(draft),
            this.#leaseTrace(draft, ticket),
          )
          .then((prepared) => {
            if (!prepared || !scopeOpen || failure || !this.#current(draft)) {
              throw new TypeError('The derivation acquisition is no longer current.')
            }
            return value
          })
          .catch((error: unknown) => {
            failure ??= { error }
            throw error
          })
          .finally(() => {
            acquisition = undefined
          })
        acquisition = work
        void work.catch(() => {})
        return work
      },
    })
    let table: Table | undefined
    try {
      const input = this.options.grouped
        ? { revision: draft.revision, observations: Object.freeze(observations) }
        : { revision: draft.revision, observation: observations[0]! }
      const result = this.options.context(() =>
        attemptWork.run(draft, () => this.options.build(Object.freeze(input), scope)),
      )
      // A synchronous builder closes in the same turn. An asynchronous builder owns the scope
      // until its result settles, including any work it actually awaited.
      const observed = this.options.context(() =>
        attemptWork.run(draft, () => observeSettlement(result)),
      )
      const raw = observed ? await observed : result
      scopeOpen = false
      if (this.#current(draft)) table = this.options.normalize(raw)
    } catch (error) {
      failure ??= { error }
    } finally {
      scopeOpen = false
    }
    try {
      if (acquisition) await acquisition
    } catch (error) {
      failure ??= { error }
    }
    const current = this.#current(draft)
    const successful = table !== undefined && failure === undefined && current
    if (current && failure)
      this.#failure = Object.freeze({
        service: this.options.name,
        revision: draft.revision,
        error: failure.error,
      })
    this.#emit({ kind: 'attempt-end', draft: draft.id, successful })
    if (this.#latest === draft) this.#latest = undefined
    if (successful) {
      draft.table = table
      const old = this.#published
      this.#published = draft
      this.#emit({ kind: 'publish', draft: draft.id, revision: draft.revision })
      if (old) this.#retire(old)
    } else {
      this.#retire(draft)
    }
    this.options.change()
  }

  #retire(draft: Draft): void {
    draft.retired = true
    this.#emit({ kind: 'retire', draft: draft.id })
    if (!draft.calls) this.#cleanup(draft)
  }

  #leaseTrace(draft: Draft, ticket: number): ((action: StartupTicketAction) => void) | undefined {
    return (
      this.options.trace && ((action) => this.#emit({ kind: 'lease', draft: draft.id, ticket, action }))
    )
  }

  #cleanup(draft: Draft): void {
    this.options.schedule(async () => {
      try {
        const leases = draft.leases
        if (leases) {
          for (let ticket = leases.length - 1; ticket >= 0; ticket--) {
            try {
              await this.options.context(() => leases[ticket]!.undo(this.#leaseTrace(draft, ticket)))
            } catch (error) {
              this.options.failure(error)
            }
          }
        }
      } finally {
        this.#unfinished.delete(draft)
        this.#emit({ kind: 'finish', draft: draft.id })
        this.options.change()
      }
    })
  }

  retain(standaloneOnly = false): {
    readonly invoke: (member: string, args: readonly never[]) => unknown
    readonly receipt?: TracePublicationLease
    release(): void
  } {
    const draft = this.#published
    if (!this.#open || !draft || !this.options.current()) {
      throw new TypeError('No current derivation has published an implementation.')
    }
    const lease = this.#nextCall++
    const trace = this.options.trace
    const table = draft.table!
    draft.calls++
    this.#emit({ kind: 'call', draft: draft.id, call: lease }, undefined, standaloneOnly)
    let live = true
    return {
      receipt: trace && { watch: trace.id, draft: draft.id, lease },
      invoke: (member, args) => {
        if (!live) throw new TypeError('The publication lease is closed.')
        return Reflect.apply(table.get(member)!, undefined, args)
      },
      release: () => {
        if (!live) return
        live = false
        draft.calls--
        this.#emit({ kind: 'ack', draft: draft.id, call: lease }, undefined, standaloneOnly)
        if (draft.retired && !draft.calls) this.#cleanup(draft)
      },
    }
  }

  async call(member: string, args: readonly never[]): Promise<unknown> {
    const lease = this.retain()
    try {
      return await lease.invoke(member, args)
    } finally {
      lease.release()
    }
  }
}

function handledRejection(error: unknown): Promise<never> {
  const rejected = Promise.reject(error)
  void rejected.catch(() => {})
  return rejected
}

function observeSettlement(value: unknown): Promise<unknown> | undefined {
  if (types.isPromise(value)) return Promise.resolve(value)
  if ((typeof value !== 'object' || value === null) && typeof value !== 'function') return
  const then: unknown = Reflect.get(value, 'then')
  if (typeof then !== 'function') return
  // Adopt a custom thenable through the captured method, keeping user getters single-read.
  return Promise.resolve({
    then(resolve: (result: unknown) => void, reject: (error: unknown) => void) {
      Reflect.apply(then, value, [resolve, reject])
    },
  } as PromiseLike<unknown>)
}
