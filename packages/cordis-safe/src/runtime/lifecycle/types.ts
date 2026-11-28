import type { JsonObject, JsonValue } from '../../model/index.js'

declare const fiberBrand: unique symbol
export type FiberId = number & { readonly [fiberBrand]: true }
export type Failure = 'user' | 'unresolved' | 'conflict' | 'operation'
export type Status = 'inactive' | 'loading' | 'active' | 'unloading'

export type LifecycleKind =
  | 'begin'
  | 'step'
  | 'divert'
  | 'leave'
  | 'undo'
  | 'retire-child'
  | 'unloaded'
  | 'remove'
  | 'clear-failure'
export interface LifecycleLabel {
  readonly kind: LifecycleKind
  readonly fiber: FiberId
}

export type Undo =
  | { readonly kind: 'put'; readonly key: string; readonly provision: number; readonly token: number }
  | { readonly kind: 'provide'; readonly key: string; readonly provision: number }
  | { readonly kind: 'child'; readonly child: FiberId }

export type LifecycleEvent =
  | { readonly kind: 'status'; readonly status: Status; readonly failure?: Failure }
  | { readonly kind: 'put'; readonly key: string; readonly slot: string }
  | { readonly kind: 'provide'; readonly key: string }
  | { readonly kind: 'spawn'; readonly child: FiberId }
  | { readonly kind: 'undo'; readonly action: Undo }
  | { readonly kind: 'retire-child'; readonly child: FiberId }
  | { readonly kind: 'remove' }

export interface Transition {
  readonly label: LifecycleLabel
  readonly event: LifecycleEvent
}

export type Resolution =
  | { readonly kind: 'absent' }
  | { readonly kind: 'value'; readonly value: JsonValue }
  | { readonly kind: 'conflict' }

export interface FiberSnapshot {
  readonly id: FiberId
  readonly component: string
  readonly parent: FiberId | null
  readonly status: Status
  readonly disposed: boolean
  readonly failure?: Failure
}

export interface ViewEntry {
  readonly key: string
  readonly provision: number
}

export interface Contribution {
  readonly token: number
  readonly slot: string
  readonly value: JsonValue
  readonly priority: number
}

export interface BindingInspection {
  readonly key: string
  readonly owner: FiberId
  readonly provision: number
  readonly initial: JsonObject
  readonly entries: readonly Contribution[]
}

export interface Inspection {
  readonly next: number
  readonly fibers: readonly (FiberSnapshot & {
    readonly view: readonly ViewEntry[]
    readonly undo: readonly Undo[]
    readonly pc?: number
    readonly optional: readonly string[]
    readonly failureView?: readonly ViewEntry[]
  })[]
  readonly bindings: readonly BindingInspection[]
}

export interface Snapshot {
  readonly fibers: readonly FiberSnapshot[]
  readonly services: readonly {
    readonly key: string
    readonly owner: FiberId
    readonly slots: readonly { readonly slot: string; readonly resolution: Resolution }[]
  }[]
}

export class TransitionRejected extends Error {
  constructor(
    readonly code: 'unknown-component' | 'provision-conflict' | 'unknown-fiber' | 'disabled-input',
    message: string,
  ) {
    super(message)
    this.name = 'TransitionRejected'
  }
}

export type RuntimeProfile = 'core' | 'superseded' | 'view-scoped-failures' | 'confluent-failures'
export interface RuntimeOptions {
  readonly profile?: RuntimeProfile
}

export interface Runtime {
  install(component: string): FiberId
  dispose(id: FiberId): void
  reset(id: FiberId): void
  restart(id: FiberId): void
  react(id: FiberId, event: string, payload?: string): FiberId
  enabled(): readonly LifecycleLabel[]
  advance(label?: LifecycleLabel): Transition | undefined
  settle(): readonly Transition[]
  read(key: string, slot: string): Resolution
  snapshot(): Snapshot
  inspect(): Inspection
}
