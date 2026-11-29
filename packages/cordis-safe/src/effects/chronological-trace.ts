import { AsyncLocalStorage } from 'node:async_hooks'
import type { LifecycleProjectionAuthority, LifecycleTraceEvent } from './lifecycle-trace.js'
import type { ReactiveTraceEvent } from './reactive.js'

const cloneReceipt = structuredClone
type RetirementPhase = 'notification' | 'release'
const retirementWork = new AsyncLocalStorage<RetirementPhase>()
let retirementDepth = 0
let releaseDepth = 0

export function isManagedRetirement(): boolean {
  return retirementDepth !== 0 || retirementWork.getStore() !== undefined
}

export function isManagedRelease(): boolean {
  return releaseDepth !== 0 || retirementWork.getStore() === 'release'
}

function inRetirement<Result>(phase: RetirementPhase, body: () => Result): Result {
  retirementDepth++
  if (phase === 'release') releaseDepth++
  try {
    const current = retirementWork.getStore()
    return current === 'release' || current === phase ? body() : retirementWork.run(phase, body)
  } finally {
    if (phase === 'release') releaseDepth--
    retirementDepth--
  }
}

/** Managed abort notification does not await its listeners. */
export function runRetirement<Result>(body: () => Result): Result {
  return inRetirement('notification', body)
}

/** An awaited release cannot wait for lifecycle work retained by that release. */
export function runManagedRelease<Result>(body: () => Result): Result {
  return inRetirement('release', body)
}

export interface TraceDataOwnership {
  readonly position: number
  readonly priority: number
  readonly value: string
}

export interface TraceDeriveSource {
  readonly service: number
  readonly provider: number
  readonly position: number
  readonly authority?: LifecycleProjectionAuthority
}

export interface TraceGroupedDeriveProvision {
  readonly watch: number
  readonly sources: readonly TraceDeriveSource[]
}

export type TraceDeriveProvision =
  (TraceDeriveSource & { readonly watch: number }) | TraceGroupedDeriveProvision

export type TracePriorityObservation =
  { readonly kind: 'absent' | 'conflict' } | { readonly kind: 'value'; readonly value: string }

export type ChronologicalLifecycleEvent =
  | Exclude<LifecycleTraceEvent, { readonly kind: 'own' | 'provide' }>
  | (Extract<LifecycleTraceEvent, { kind: 'own' }> & { readonly data?: TraceDataOwnership })
  | (Omit<Extract<LifecycleTraceEvent, { kind: 'provide' }>, 'derive'> & {
      readonly derive?: TraceDeriveProvision
    })

export type ChronologicalReactiveEvent =
  | Exclude<ReactiveTraceEvent, { kind: 'attempt' }>
  | (Extract<ReactiveTraceEvent, { kind: 'attempt' }> & {
      readonly observation?: TracePriorityObservation
      readonly observations?: readonly TracePriorityObservation[]
    })

export interface TracePublicationLease {
  readonly watch: number
  readonly draft: number
  readonly lease: number
}

export type ChronologicalTraceEvent =
  | {
      readonly kind: 'publication-declare'
      readonly watch: number
      readonly lane: number
      readonly provider: number
      readonly members: readonly number[]
    }
  | (TracePublicationLease & {
      readonly kind: 'publication-open'
      readonly parent: number
      readonly work: number
      readonly scope: number
      readonly lane: number
      readonly provider: number
      readonly projection?: number
    })
  | (TracePublicationLease & {
      readonly kind: 'publication-member-start'
      readonly scope: number
      readonly work: number
      readonly lane: number
      readonly provider: number
      readonly member: number
    })
  | (TracePublicationLease & { readonly kind: 'publication-close'; readonly scope: number })
  | { readonly kind: 'lifecycle'; readonly event: ChronologicalLifecycleEvent }
  | { readonly kind: 'reactive'; readonly event: ChronologicalReactiveEvent }
  | { readonly kind: 'close-origin'; readonly mode: 'sweep' }
  | { readonly kind: 'cleanup-queued'; readonly generation: number }
  | { readonly kind: 'retirement-pump-end' }
  | { readonly kind: 'retirement-drained' }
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
