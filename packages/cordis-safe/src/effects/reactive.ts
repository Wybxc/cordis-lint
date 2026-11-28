import { AsyncLocalStorage } from 'node:async_hooks'
import { types } from 'node:util'
import { runRetirement } from './chronological-trace.js'
import type { JsonValue } from '../model/program.js'
import type { PriorityObservation } from './data-catalog.js'
import type { ResourceDriver } from './invocation.js'
import type { RegistryKey } from './key-space.js'
import type { MethodSignature } from './operational.js'
import type { CapabilityProjection } from './projection.js'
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

type ReactiveAction =
  | {
      readonly kind: 'watch'
      readonly owner: number
      readonly provider: number
      readonly service?: number
      readonly tokens: readonly number[]
    }
  | { readonly kind: 'revision'; readonly revision: number; readonly tokens: readonly number[] }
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

interface WatchOptions {
  readonly snapshot: () => Snapshot
  readonly current: () => boolean
  readonly name: string
  readonly maxLeases: number
  readonly build: (input: ReactiveObservation<JsonValue>, scope: DerivationScope) => unknown
  readonly normalize: (raw: unknown) => Table
  readonly context: <Result>(body: () => Result) => Result
  readonly change: () => void
  readonly failure: (error: unknown) => void
  readonly trace?: {
    readonly id: number
    readonly owner: number
    readonly provider: number
    readonly service?: number
    readonly emit: (event: ReactiveTraceEvent, observation?: PriorityObservation<JsonValue>) => void
  }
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
  #snapshot?: Snapshot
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

  #emit(event: ReactiveAction, observation?: PriorityObservation<JsonValue>): void {
    if (this.options.trace)
      this.options.trace.emit({ ...event, watch: this.options.trace.id }, observation)
  }

  open(): void {
    this.#snapshot = this.options.snapshot()
    this.#open = true
    const { owner, provider, service } = this.options.trace ?? {}
    if (owner !== undefined && provider !== undefined) {
      this.#emit({
        kind: 'watch',
        owner,
        provider,
        ...(service !== undefined && { service }),
        tokens: this.#snapshot.tokens,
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
    const next = this.options.snapshot()
    const current = this.#snapshot!.tokens
    if (next.tokens.length === current.length && next.tokens.every((token, i) => token === current[i]))
      return
    this.#snapshot = next
    this.#failure = undefined
    this.#revision++
    this.#emit({ kind: 'revision', revision: this.#revision, tokens: next.tokens })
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
      queueMicrotask(() => this.options.context(() => runRetirement(() => draft.controller.abort())))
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
    const observation = this.#snapshot!.observation
    queueMicrotask(() => {
      if (!this.#current(draft)) return
      void this.#run(draft, observation)
    })
  }

  #current(draft: Draft): boolean {
    return this.#open && this.#latest === draft && this.options.current()
  }

  async #run(draft: Draft, observation: PriorityObservation<JsonValue>): Promise<void> {
    this.#unfinished.add(draft)
    this.#emit({ kind: 'attempt', draft: draft.id, revision: draft.revision }, observation)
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
      const result = this.options.context(() =>
        attemptWork.run(draft, () =>
          this.options.build(Object.freeze({ revision: draft.revision, observation }), scope),
        ),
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
    queueMicrotask(async () => {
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

  async call(member: string, args: readonly never[]): Promise<unknown> {
    const draft = this.#published
    if (!this.#open || !draft || !this.options.current()) {
      throw new TypeError('No current derivation has published an implementation.')
    }
    const call = this.#nextCall++
    draft.calls++
    this.#emit({ kind: 'call', draft: draft.id, call })
    try {
      return await Reflect.apply(draft.table!.get(member)!, undefined, args)
    } finally {
      draft.calls--
      this.#emit({ kind: 'ack', draft: draft.id, call })
      if (draft.retired && !draft.calls) this.#cleanup(draft)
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
