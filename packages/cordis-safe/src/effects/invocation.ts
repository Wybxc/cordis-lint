import { AsyncLocalStorage } from 'node:async_hooks'
import type { CleanupReason, InvocationTraceScope, TracedProviders } from './trace.js'

const businessWork = new AsyncLocalStorage<true>()
let businessDepth = 0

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

export type InvocationOperation = Operation | { readonly run: (work: number, args: never[]) => unknown }

export type InvocationOperationTable = ReadonlyMap<string, InvocationOperation>
export type InvocationOperations = Readonly<Record<string, Operation>>

export interface InvocationOptions {
  readonly signal?: AbortSignal
  readonly trace?: InvocationTraceScope
  /** Authorizes the service and projects a private driver result into its operation table. */
  readonly resourceOf?: (service: object) => ((resource: unknown) => OperationTable) | undefined
}

type Outcome<T> =
  { readonly ok: true; readonly value: T } | { readonly ok: false; readonly cause: unknown }

interface OwnedResource {
  readonly ticket: number
  release?: () => void | PromiseLike<void>
}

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
  #bindingOf?: (service: object) => InvocationOperationTable | undefined
  #resourceOf: InvocationOptions['resourceOf']
  #trace?: InvocationTraceScope
  readonly #external?: AbortSignal
  readonly #forwardAbort = () => this.cancel(this.#external?.reason)
  readonly #capabilities = new WeakMap<object, InvocationOperations>()
  readonly #operations = new Map<number, InvocationOperation>()
  #nextOperation = 0
  #nextWorkTicket = 0
  readonly #pending = new Set<Promise<void>>()
  readonly #resources: OwnedResource[] = []
  readonly #cleanupFailures: unknown[] = []
  #state: 'idle' | 'running' | 'draining' | 'closed' = 'idle'

  constructor(
    bindingOf: (service: object) => InvocationOperationTable | undefined,
    { signal, resourceOf, trace }: InvocationOptions = {},
  ) {
    this.#bindingOf = bindingOf
    this.#resourceOf = resourceOf
    this.#external = signal
    this.#trace = trace
  }

  get signal(): AbortSignal {
    return this.#controller.signal
  }

  /** Cancellation revokes authority. The body and tracked work still own their pins until drain. */
  cancel(reason?: unknown): void {
    if (this.#state === 'closed' || this.signal.aborted) return
    this.#trace?.emit({ kind: 'signal' })
    this.#controller.abort(reason)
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

  track<T>(operation: (work: number) => T, service?: object): T {
    const providers = service && this.#trace?.providers(service)
    return this.#call({ run: operation }, [], providers) as T
  }

  acquire<T>(service: object, driver: ResourceDriver<T>): Promise<InvocationOperations> {
    return runBusiness(() => handled(this.#acquire(service, driver)))
  }

  run<T>(body: (scope: InvocationScope) => T | PromiseLike<T>): Promise<T> {
    if (this.#state !== 'idle') return Promise.reject(new TypeError('Invocation already started.'))
    this.#state = 'running'
    return runBusiness(() => {
      try {
        if (this.#external?.aborted) this.cancel(this.#external.reason)
        else this.#external?.addEventListener('abort', this.#forwardAbort, { once: true })
        this.#requireOpen()
        const result = body(this)
        const promise = promiseOf(result)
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
    this.signal.throwIfAborted()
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

  #facade(operations: InvocationOperationTable, providers?: TracedProviders): InvocationOperations {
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
      facade[name] = (...args: never[]) => this.#call(this.#operations.get(reference), args, providers)
    }
    return Object.freeze(facade)
  }

  #call(
    operation: InvocationOperation | undefined,
    args: never[],
    providers?: TracedProviders,
  ): unknown {
    this.#requireOpen()
    const trace = this.#trace
    const ticket = trace ? this.#nextWorkTicket++ : 0
    trace?.startWork(ticket, providers)
    const settle = this.#reserve(trace && (() => trace.emit({ kind: 'operation-finish', ticket })))
    return runBusiness(() => {
      let pending = false
      try {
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
    const { acquire, release } = driver
    if (typeof acquire !== 'function' || typeof release !== 'function') {
      throw new TypeError('A resource driver requires acquire and release.')
    }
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
        value = await acquire.call(driver, this.signal)
      } catch (cause) {
        trace?.emit({ kind: 'refused', ticket })
        throw cause
      }
      resource.release = () => release.call(driver, value)
      trace?.emit({ kind: 'acquired', ticket })
      try {
        this.#requireOpen()
        const facade = this.#facade(project(value))
        this.#requireOpen()
        return facade
      } catch (cause) {
        const reason = this.signal.aborted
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
      this.#cleanupFailures.push(cause)
      this.#trace?.emit({ kind: 'leaked', ticket })
    }
  }

  async #finish<T>(outcome: Outcome<T>): Promise<T> {
    // This transition runs before the first await, including for a synchronous handler.
    this.#state = 'draining'
    this.#trace?.emit({ kind: 'body-end' })
    try {
      await Promise.all(this.#pending)
      for (let index = this.#resources.length - 1; index >= 0; index--) {
        await this.#release(this.#resources[index], 'body')
      }

      const result = this.signal.aborted ? { ok: false as const, cause: this.signal.reason } : outcome
      if (this.#cleanupFailures.length) {
        const failures = result.ok ? this.#cleanupFailures : [result.cause, ...this.#cleanupFailures]
        throw new AggregateError(failures, 'Invocation resource cleanup failed.')
      }
      if (!result.ok) throw result.cause
      return result.value
    } finally {
      this.#resources.length = 0
      this.#operations.clear()
      this.#bindingOf = undefined
      this.#resourceOf = undefined
      try {
        this.#external?.removeEventListener('abort', this.#forwardAbort)
      } finally {
        this.#state = 'closed'
        this.#trace?.emit({ kind: 'ack' })
        this.#trace = undefined
      }
    }
  }
}
