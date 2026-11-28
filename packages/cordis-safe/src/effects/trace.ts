import type { LifecycleProjectionAuthority } from './lifecycle-trace.js'
import type { StartupTicketAction } from './startup.js'

export type TracedProvider = readonly [service: number, generation: number]
export type CleanupReason = 'body' | 'signal' | 'projection'

export type InvocationAction =
  | { readonly kind: 'call-start'; readonly ticket: number; readonly provider: TracedProvider }
  | { readonly kind: 'operation-start' | 'operation-finish'; readonly ticket: number }
  | { readonly kind: 'reserve'; readonly resource: number; readonly ticket: number }
  | { readonly kind: 'acquired' | 'refused' | 'released' | 'leaked'; readonly ticket: number }
  | { readonly kind: 'claim'; readonly ticket: number; readonly reason: CleanupReason }
  | { readonly kind: 'signal' | 'body-end' }
  | { readonly kind: 'ack' }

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

export type TracedProviders = readonly TracedProvider[]

export interface InvocationTraceScope {
  emit(action: Exclude<InvocationAction, { kind: 'call-start' | 'reserve' }>): void
  providers(service: object): TracedProviders | undefined
  startWork(ticket: number, providers?: TracedProviders, authority?: LifecycleProjectionAuthority): void
  startNestedWork(ticket: number): void
  reserve(ticket: number, resource: object): void
}

export interface InvocationTraceTarget {
  readonly legacy?: boolean
  service(reference: object, resource: boolean): number
  emit(action: InvocationAction, authority?: LifecycleProjectionAuthority): void
}

export function invocationTraceScope(
  targets: readonly InvocationTraceTarget[],
  generationOf: (service: object) => number | undefined,
): InvocationTraceScope {
  return {
    emit(action) {
      for (const target of targets) target.emit(action)
    },
    providers(service) {
      const generation = generationOf(service)
      return generation === undefined
        ? undefined
        : targets.map((target) => [target.service(service, false), generation])
    },
    startWork(ticket, providers, authority) {
      for (const [index, target] of targets.entries()) {
        const provider = providers?.[index]
        target.emit(
          provider
            ? { kind: 'call-start', ticket, provider: [provider[0], provider[1]] }
            : { kind: 'operation-start', ticket },
          authority,
        )
      }
    },
    startNestedWork(ticket) {
      for (const target of targets) {
        if (target.legacy) target.emit({ kind: 'operation-start', ticket })
      }
    },
    reserve(ticket, resource) {
      for (const target of targets) {
        target.emit({ kind: 'reserve', ticket, resource: target.service(resource, true) })
      }
    },
  }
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
