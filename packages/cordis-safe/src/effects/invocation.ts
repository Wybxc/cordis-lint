import { AsyncLocalStorage } from 'node:async_hooks'
import { addAbortListener } from 'node:events'
import type { LifecycleProjectionAuthority } from './lifecycle-trace.js'
import { driverMethod } from './resource-driver.js'
import type { CleanupReason, InvocationTraceScope, TracedProviders } from './trace.js'

const businessWork = new AsyncLocalStorage<true>()
let businessDepth = 0
const invocationWork = new AsyncLocalStorage<InvocationScope>()
let executingScope: InvocationScope | undefined

const scopeRevocation = new WeakMap<AbortSignal, AbortSignal>()
const signalAborted = Object.getOwnPropertyDescriptor(AbortSignal.prototype, 'aborted')!.get!

/** Preserve the managed parent signal when dispatch passes it to a child invocation. */
export function isolateInvocationSignal(signal: AbortSignal): AbortSignal {
  return scopeRevocation.has(signal) ? signal : AbortSignal.any([signal])
}

function runOwned<T>(scope: InvocationScope, work: () => T): T {
  const previous = executingScope
  executingScope = scope
  try {
    return invocationWork.run(scope, work)
  } finally {
    executingScope = previous
  }
}

export function isBusinessInvocation(): boolean {
  return businessDepth !== 0 || businessWork.getStore() === true
}

function runBusiness<T>(work: () => T): T {
  // An existing AsyncResource can restore its context during a synchronous operation.
  businessDepth++
  try {
    return businessWork.getStore() ? work() : businessWork.run(true, work)
  } finally {
    businessDepth--
  }
}

export interface ResourceDriver<T> {
  acquire(signal: AbortSignal): T | PromiseLike<T>
  release(value: T): void | PromiseLike<void>
}

export type Operation = (...args: never[]) => unknown

export type OperationTable = ReadonlyMap<string, Operation>

export type InvocationOperation =
  | Operation
  | {
      readonly run: (work: number, args: never[]) => unknown
      readonly authority?: LifecycleProjectionAuthority
    }

export type InvocationOperationTable = ReadonlyMap<string, InvocationOperation>
export type InvocationOperations = Readonly<Record<string, Operation>>

export interface InvocationOptions {
  readonly signal?: AbortSignal
  readonly trace?: InvocationTraceScope
  readonly reportCleanupFailure?: (failure: CleanupFailure) => void
  readonly forkScope?: (
    work: number,
    body: (facade: object) => unknown,
    reportCleanupFailure: (failure: CleanupFailure) => void,
  ) => Promise<unknown>
  /** Authorizes the service and projects a private driver result into its operation table. */
  readonly resourceOf?: (service: object) => ((resource: unknown) => OperationTable) | undefined
}

type Outcome<T> =
  { readonly ok: true; readonly value: T } | { readonly ok: false; readonly cause: unknown }

interface OwnedResource {
  readonly ticket: number
  release?: () => void | PromiseLike<void>
}

export interface CleanupFailure {
  readonly cause: unknown
}

const reportedCleanup = new WeakMap<object, ReadonlySet<CleanupFailure>>()

function promiseOf(value: unknown): Promise<unknown> | undefined {
  if (value === null || (typeof value !== 'object' && typeof value !== 'function')) return
  if (value instanceof Promise) return Promise.resolve(value)
  const then: unknown = Reflect.get(value, 'then')
  if (typeof then !== 'function') return
  return new Promise((resolve, reject) => {
    queueMicrotask(() => {
      try {
        Reflect.apply(then, value, [resolve, reject])
      } catch (cause) {
        reject(cause)
      }
    })
  })
}

/** A detached operation still participates in drain. Its caller can observe the original rejection. */
function handled<T>(promise: Promise<T>): Promise<T> {
  void promise.catch(() => {})
  return promise
}

export class InvocationScope {
  readonly #controller = new AbortController()
  readonly #signal: AbortSignal
  readonly #revocation: AbortSignal
  #bindingOf?: (service: object) => InvocationOperationTable | undefined
  #resourceOf: InvocationOptions['resourceOf']
  #trace?: InvocationTraceScope
  #reportCleanupFailure?: InvocationOptions['reportCleanupFailure']
  #forkScope?: InvocationOptions['forkScope']
  readonly #external?: AbortSignal
  #abortListener?: ReturnType<typeof addAbortListener>
  readonly #capabilities = new WeakMap<object, InvocationOperations>()
  readonly #operations = new Map<number, InvocationOperation>()
  #nextOperation = 0
  #ownedOperationStart?: (member: string, work: number) => void
  #nextWorkTicket = 0
  readonly #pending = new Set<Promise<void>>()
  readonly #resources: OwnedResource[] = []
  readonly #cleanupFailures = new Set<CleanupFailure>()
  #state: 'idle' | 'running' | 'draining' | 'closed' = 'idle'

  constructor(
    bindingOf: (service: object) => InvocationOperationTable | undefined,
    { signal, resourceOf, trace, reportCleanupFailure, forkScope }: InvocationOptions = {},
  ) {
    this.#bindingOf = bindingOf
    this.#resourceOf = resourceOf
    this.#external = signal
    const inherited = signal && scopeRevocation.get(signal)
    // Native revocation covers the entire tree before any host abort listener can reenter.
    this.#revocation = AbortSignal.any(
      signal ? [this.#controller.signal, inherited ?? signal] : [this.#controller.signal],
    )
    // Deliver external cancellation through the managed controller. Descendants share
    // that delivery context and are marked aborted before their parent's listeners run.
    this.#signal =
      signal && inherited ? AbortSignal.any([this.#controller.signal, signal]) : this.#controller.signal
    scopeRevocation.set(this.#signal, this.#revocation)
    this.#trace = trace
    this.#reportCleanupFailure = reportCleanupFailure
    this.#forkScope = forkScope
  }

  ownsExecution(): boolean {
    return (executingScope ?? invocationWork.getStore()) === this
  }

  get signal(): AbortSignal {
    return this.#signal
  }

  /** Cancellation revokes authority. The body and tracked work still own their pins until drain. */
  cancel(reason?: unknown): void {
    if (this.#state === 'closed' || signalAborted.call(this.#controller.signal)) return
    this.#trace?.emit({ kind: 'signal' })
    runBusiness(() => this.#controller.abort(reason))
  }

  use(service: object): InvocationOperations {
    this.#requireOpen()
    const cached = this.#capabilities.get(service)
    if (cached) return cached
    const operations = this.#bindingOf?.(service)
    if (!operations) throw new TypeError('Service is outside this invocation’s pinned bindings.')
    const capability = this.#facade(operations, this.#trace?.providers(service))
    this.#requireOpen()
    this.#capabilities.set(service, capability)
    return capability
  }

  ownedOperations(
    operations: OperationTable,
    start: (member: string, work: number) => void,
  ): InvocationOperations {
    this.#requireOpen()
    this.#ownedOperationStart = start
    return this.#facade(operations, undefined, true)
  }

  assertOpen(): void {
    this.#requireOpen()
  }

  track<T>(operation: (work: number) => T, service?: object): T {
    const providers = service && this.#trace?.providers(service)
    return this.#call({ run: operation }, [], providers) as T
  }

  trackContinuation<T>(operation: () => T, start: (work: number) => void): T {
    return this.#call(operation, [], undefined, start) as T
  }

  discard(): Promise<void> {
    if (this.#state !== 'idle') return Promise.reject(new TypeError('Invocation already entered.'))
    return this.#finish({ ok: true, value: undefined }, false)
  }

  fork(body: (facade: object) => unknown): Promise<unknown> {
    this.#requireOpen()
    const start = this.#forkScope
    if (!start) throw new TypeError('This invocation does not support nested scopes.')
    const trace = this.#trace
    const ticket = trace ? this.#nextWorkTicket++ : 0
    trace?.startNestedWork(ticket)
    const settle = this.#reserve(trace && (() => trace.emit({ kind: 'operation-finish', ticket })))
    try {
      return handled(
        start(ticket, body, (failure) => this.#recordCleanupFailure(failure)).finally(settle),
      )
    } catch (cause) {
      settle()
      throw cause
    }
  }

  acquire<T>(service: object, driver: ResourceDriver<T>): Promise<InvocationOperations> {
    return runBusiness(() => handled(this.#acquire(service, driver)))
  }

  run<T>(body: (scope: InvocationScope) => T | PromiseLike<T>): Promise<T> {
    if (this.#state !== 'idle') return Promise.reject(new TypeError('Invocation already started.'))
    this.#state = 'running'
    return runBusiness(() => {
      try {
        if (this.#revocation.aborted) this.cancel(this.#revocation.reason)
        else if (this.#external) {
          this.#abortListener = addAbortListener(this.#external, () =>
            this.cancel(this.#revocation.reason),
          )
        }
        this.#requireOpen()
        const { result, promise } = runOwned(this, () => {
          const result = body(this)
          return { result, promise: promiseOf(result) }
        })
        if (promise) {
          return promise.then(
            (value) => this.#finish<T>({ ok: true, value: value as T }),
            (cause: unknown) => this.#finish<T>({ ok: false, cause }),
          )
        }
        return this.#finish({ ok: true, value: result as T })
      } catch (cause) {
        return this.#finish<T>({ ok: false, cause })
      }
    })
  }

  #requireOpen(): void {
    this.#revocation.throwIfAborted()
    if (this.#state !== 'running') throw new TypeError('Invocation scope is closed.')
  }

  #reserve(onFinish?: () => void): () => void {
    let settle!: () => void
    const pending = new Promise<void>((resolve) => {
      settle = resolve
    })
    this.#pending.add(pending)
    return () => {
      if (this.#pending.delete(pending)) {
        onFinish?.()
        settle()
      }
    }
  }

  #facade(
    operations: InvocationOperationTable,
    providers?: TracedProviders,
    ownerOnly = false,
  ): InvocationOperations {
    const facade: Record<string, Operation> = Object.create(null)
    for (const [name, operation] of operations) {
      if (
        typeof name !== 'string' ||
        name === 'then' ||
        (typeof operation !== 'function' && typeof operation?.run !== 'function')
      ) {
        throw new TypeError('Expected a named operation; “then” is reserved by the invocation facade.')
      }
      const reference = this.#nextOperation++
      this.#operations.set(reference, operation)
      facade[name] = (...args: never[]) => {
        if (ownerOnly && !this.ownsExecution()) {
          throw new TypeError('The publication operation belongs to another invocation scope.')
        }
        const start = ownerOnly ? this.#ownedOperationStart : undefined
        return this.#call(
          this.#operations.get(reference),
          args,
          providers,
          start && ((work) => start(name, work)),
        )
      }
    }
    return Object.freeze(facade)
  }

  #call(
    operation: InvocationOperation | undefined,
    args: never[],
    providers?: TracedProviders,
    start?: (work: number) => void,
  ): unknown {
    this.#requireOpen()
    const trace = this.#trace
    const ticket = trace ? this.#nextWorkTicket++ : 0
    const settle = this.#reserve(trace && (() => trace.emit({ kind: 'operation-finish', ticket })))
    return runBusiness(() => {
      let pending = false
      try {
        if (start) {
          trace?.startNestedWork(ticket)
          start(ticket)
        } else {
          trace?.startWork(
            ticket,
            providers,
            typeof operation === 'object' ? operation.authority : undefined,
          )
        }
        const result =
          typeof operation === 'function' ? operation(...args) : operation!.run(ticket, args)
        const promise = promiseOf(result)
        if (!promise) {
          this.#requireOpen()
          return result
        }

        const completion = promise.then(
          (value) => {
            settle()
            this.#requireOpen()
            return value
          },
          (cause: unknown) => {
            settle()
            this.#requireOpen()
            throw cause
          },
        )
        pending = true
        return handled(completion)
      } finally {
        if (!pending) settle()
      }
    })
  }

  async #acquire<T>(service: object, driver: ResourceDriver<T>): Promise<InvocationOperations> {
    this.#requireOpen()
    const project = this.#resourceOf?.(service)
    if (!project) throw new TypeError('Resource is outside this invocation’s declarations.')
    const acquire = driverMethod(driver, 'acquire')
    const release = driverMethod(driver, 'release')
    if (!acquire || !release) throw new TypeError('A resource driver requires acquire and release.')
    this.#requireOpen()

    const ticket = this.#resources.length
    const trace = this.#trace
    const resource: OwnedResource = { ticket }
    this.#resources.push(resource)
    trace?.reserve(ticket, service)
    const settle = this.#reserve()
    try {
      let value: T
      try {
        value = await Reflect.apply(acquire, driver, [this.signal])
      } catch (cause) {
        trace?.emit({ kind: 'refused', ticket })
        throw cause
      }
      resource.release = () => Reflect.apply(release, driver, [value])
      trace?.emit({ kind: 'acquired', ticket })
      try {
        this.#requireOpen()
        const facade = this.#facade(project(value))
        this.#requireOpen()
        return facade
      } catch (cause) {
        const reason = this.#revocation.aborted
          ? 'signal'
          : this.#state === 'draining'
            ? 'body'
            : 'projection'
        await this.#release(resource, reason)
        throw cause
      }
    } finally {
      settle()
    }
  }

  async #release(resource: OwnedResource, reason: CleanupReason): Promise<void> {
    const release = resource.release
    resource.release = undefined
    if (!release) return
    const { ticket } = resource
    this.#trace?.emit({ kind: 'claim', ticket, reason })
    try {
      await runBusiness(() => Promise.resolve(release()))
      this.#trace?.emit({ kind: 'released', ticket })
    } catch (cause) {
      this.#recordCleanupFailure({ cause })
      this.#trace?.emit({ kind: 'leaked', ticket })
    }
  }

  #recordCleanupFailure(failure: CleanupFailure): void {
    this.#cleanupFailures.add(failure)
    this.#reportCleanupFailure?.(failure)
  }

  async #finish<T>(outcome: Outcome<T>, honorAbort = true): Promise<T> {
    // This transition runs before the first await, including for a synchronous handler.
    this.#state = 'draining'
    this.#trace?.emit({ kind: 'body-end' })
    try {
      await Promise.all(this.#pending)
      for (let index = this.#resources.length - 1; index >= 0; index--) {
        await this.#release(this.#resources[index], 'body')
      }

      const result =
        honorAbort && this.#revocation.aborted
          ? { ok: false as const, cause: this.#revocation.reason }
          : outcome
      if (this.#cleanupFailures.size) {
        const accounted =
          !result.ok && typeof result.cause === 'object' && result.cause !== null
            ? reportedCleanup.get(result.cause)
            : undefined
        const additional = [...this.#cleanupFailures].filter((receipt) => !accounted?.has(receipt))
        if (additional.length) {
          const causes = additional.map(({ cause }) => cause)
          if (!result.ok) causes.unshift(result.cause)
          const failure = new AggregateError(causes, 'Invocation resource cleanup failed.')
          reportedCleanup.set(failure, new Set([...this.#cleanupFailures, ...(accounted ?? [])]))
          throw failure
        }
      }
      if (!result.ok) throw result.cause
      return result.value
    } finally {
      this.#resources.length = 0
      this.#operations.clear()
      this.#ownedOperationStart = undefined
      this.#bindingOf = undefined
      this.#resourceOf = undefined
      this.#cleanupFailures.clear()
      this.#reportCleanupFailure = undefined
      this.#forkScope = undefined
      try {
        this.#abortListener?.[Symbol.dispose]()
      } finally {
        this.#abortListener = undefined
        this.#state = 'closed'
        this.#trace?.emit({ kind: 'ack' })
        this.#trace = undefined
      }
    }
  }
}
