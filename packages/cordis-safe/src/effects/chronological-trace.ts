import { AsyncLocalStorage } from 'node:async_hooks'
import type { LifecycleProjectionAuthority, LifecycleTraceEvent } from './lifecycle-trace.js'
import type { ReactiveTraceEvent } from './reactive.js'

const cloneReceipt = structuredClone
const retirementWork = new AsyncLocalStorage<true>()
let retirementDepth = 0

export function isManagedRetirement(): boolean {
  return retirementDepth !== 0 || retirementWork.getStore() === true
}

/** Restricts audit authority without changing host routing during retirement. */
export function runRetirement<Result>(body: () => Result): Result {
  retirementDepth++
  try {
    return retirementWork.getStore() ? body() : retirementWork.run(true, body)
  } finally {
    retirementDepth--
  }
}

export interface TraceDataOwnership {
  readonly position: number
  readonly priority: number
  readonly value: string
}

export interface TraceDeriveProvision {
  readonly watch: number
  readonly service: number
  readonly provider: number
  readonly position: number
  readonly authority?: LifecycleProjectionAuthority
}

export type TracePriorityObservation =
  { readonly kind: 'absent' | 'conflict' } | { readonly kind: 'value'; readonly value: string }

export type ChronologicalLifecycleEvent =
  | Exclude<LifecycleTraceEvent, { readonly kind: 'own' | 'provide' }>
  | (Extract<LifecycleTraceEvent, { kind: 'own' }> & { readonly data?: TraceDataOwnership })
  | (Extract<LifecycleTraceEvent, { kind: 'provide' }> & { readonly derive?: TraceDeriveProvision })

export type ChronologicalReactiveEvent =
  | Exclude<ReactiveTraceEvent, { kind: 'attempt' }>
  | (Extract<ReactiveTraceEvent, { kind: 'attempt' }> & {
      readonly observation?: TracePriorityObservation
    })

export type ChronologicalTraceEvent =
  | { readonly kind: 'lifecycle'; readonly event: ChronologicalLifecycleEvent }
  | { readonly kind: 'reactive'; readonly event: ChronologicalReactiveEvent }
  | { readonly kind: 'close-origin'; readonly mode: 'sweep' }
  | {
      readonly kind: 'visibility-cut'
      readonly action: 'publish' | 'close'
      readonly generations: readonly number[]
    }
  | { readonly kind: 'visibility-end' }

/** Emission-time join with its own drain, independent of the legacy trace buffers. */
export class ChronologicalTrace {
  #events: ChronologicalTraceEvent[] = []

  emit(event: ChronologicalTraceEvent): void {
    this.#events.push(cloneReceipt(event))
  }

  take(): readonly ChronologicalTraceEvent[] {
    const batch = this.#events
    this.#events = []
    return batch
  }
}
