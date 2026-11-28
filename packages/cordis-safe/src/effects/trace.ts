import type { StartupTicketAction } from './startup.js'

export type TracedProvider = readonly [service: number, generation: number]
export type CleanupReason = 'body' | 'signal' | 'projection'

export type InvocationAction =
  | { readonly kind: 'call-start'; readonly ticket: number; readonly provider: TracedProvider }
  | { readonly kind: 'operation-start' | 'operation-finish'; readonly ticket: number }
  | { readonly kind: 'reserve'; readonly resource: number; readonly ticket: number }
  | { readonly kind: 'acquired' | 'refused' | 'released' | 'leaked'; readonly ticket: number }
  | { readonly kind: 'claim'; readonly ticket: number; readonly reason: CleanupReason }
  | { readonly kind: 'signal' | 'body-end' | 'ack' }

export type InvocationTraceEvent =
  | { readonly kind: 'publish' | 'close'; readonly generation: number }
  | { readonly kind: 'dispose'; readonly generation: number; readonly baseReady: boolean }
  | {
      readonly kind: 'admit'
      readonly invocation: number
      readonly owner: number
      readonly registry: number
      readonly providers: readonly TracedProvider[]
      readonly ancestors: readonly number[]
      readonly resources: readonly number[]
    }
  | (InvocationAction & { readonly invocation: number })

export type StartupTraceEvent =
  | {
      readonly kind: 'begin'
      readonly generation: number
      readonly dependencies: readonly number[]
    }
  | {
      readonly kind: 'reserve' | StartupTicketAction
      readonly generation: number
      readonly ticket: number
    }
  | { readonly kind: 'publish' | 'close' | 'dispose'; readonly generation: number }

export interface InvocationTraceScope {
  emit(action: InvocationAction): void
  provider(service: object): TracedProvider | undefined
  resource(service: object): number
}

/** Records numeric ownership facts only. Delivery is pull-based to avoid reentrancy. */
export class InvocationTrace {
  readonly #services = new WeakMap<object, number>()
  #nextService = 0
  #nextInvocation = 0
  #events: InvocationTraceEvent[] = []

  service(service: object): number {
    const existing = this.#services.get(service)
    if (existing !== undefined) return existing
    const id = this.#nextService++
    this.#services.set(service, id)
    return id
  }

  emit(event: InvocationTraceEvent): void {
    this.#events.push(event)
  }

  admit(
    snapshot: Omit<Extract<InvocationTraceEvent, { kind: 'admit' }>, 'kind' | 'invocation'>,
  ): number {
    const invocation = this.#nextInvocation++
    this.emit({ kind: 'admit', invocation, ...snapshot })
    return invocation
  }

  take(): readonly InvocationTraceEvent[] {
    const events = this.#events
    this.#events = []
    return events
  }
}
