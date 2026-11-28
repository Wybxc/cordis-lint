import {
  PlanRejected,
  componentsOf,
  type Component,
  type Diagnostic,
  type Plan,
} from '../../model/index.js'
import { spawnSourcePath } from '../../model/plan.js'
import {
  TransitionRejected,
  type FiberId,
  type LifecycleLabel,
  type Runtime,
  type Transition,
} from '../lifecycle/types.js'
import { createRuntime } from '../lifecycle/runtime.js'

declare const ticketBrand: unique symbol
export type AdmissionTicket = number & { readonly [ticketBrand]: true }

export interface QueueRequest {
  readonly ticket: AdmissionTicket
  readonly component: string
}

export interface Admission extends QueueRequest {
  readonly fiber: FiberId
}

interface AdmitLabel {
  readonly kind: 'admit'
}
export type QueueLabel = LifecycleLabel | AdmitLabel

export interface AdmissionTransition {
  readonly label: AdmitLabel
  readonly event: Admission & { readonly kind: 'admitted' }
}

export type QueueTransition = Transition | AdmissionTransition

export interface QueuedRuntime extends Pick<
  Runtime,
  'dispose' | 'reset' | 'restart' | 'react' | 'read' | 'snapshot' | 'inspect'
> {
  enqueue(component: string): AdmissionTicket
  cancel(ticket: AdmissionTicket): void
  admit(): Admission | undefined
  pending(): readonly QueueRequest[]
  enabled(): readonly QueueLabel[]
  advance(label?: QueueLabel): QueueTransition | undefined
  settle(): readonly QueueTransition[]
}

function queueDiagnostics(plan: Plan, components: ReadonlyMap<string, Component>): Diagnostic[] {
  const diagnostics: Diagnostic[] = []
  for (const [name, component] of components) {
    const path = ['components', name]
    if (component.optional?.length || component.variants?.length) {
      diagnostics.push({
        code: 'queue-optional',
        path,
        message: 'Queued admission uses core programs without optional dependencies or variants.',
      })
    }
    for (const op of component.program) {
      if (op.op === 'spawn' && components.get(op.component)!.provides.length) {
        diagnostics.push({
          code: 'queue-child-provision',
          path: spawnSourcePath(plan, op),
          message: `Queued admission requires spawned component ${op.component} to have no provisions.`,
        })
      }
    }
    for (const [event, reaction] of Object.entries(component.reactions ?? {})) {
      const site = [...path, 'reactions', event]
      if (typeof reaction !== 'string') {
        diagnostics.push({
          code: 'queue-payload',
          path: site,
          message: 'Queued admission uses static core reactions.',
        })
      } else if (components.get(reaction)!.provides.length) {
        diagnostics.push({
          code: 'queue-child-provision',
          path: site,
          message: `Queued admission requires reaction component ${reaction} to have no provisions.`,
        })
      }
    }
  }
  return diagnostics
}

interface Entry extends QueueRequest {
  readonly provides: readonly string[]
}

interface Reservation {
  readonly keys: readonly string[]
  retired: boolean
}

class QueuedLifecycle implements QueuedRuntime {
  readonly #core: Runtime
  readonly #components: ReadonlyMap<string, Component>
  readonly #queue = new Map<AdmissionTicket, Entry>()
  readonly #queuedKeys = new Set<string>()
  readonly #keyReservations = new Map<string, Reservation>()
  readonly #fiberReservations = new Map<FiberId, Reservation>()
  #nextTicket = 0

  constructor(plan: Plan) {
    this.#components = new Map(Object.entries(componentsOf(plan)))
    const diagnostics = queueDiagnostics(plan, this.#components)
    if (diagnostics.length) throw new PlanRejected(diagnostics)
    this.#core = createRuntime(plan)
  }

  enqueue(component: string): AdmissionTicket {
    const declaration = this.#components.get(component)
    if (!declaration)
      throw new TransitionRejected('unknown-component', `Unknown component ${component}.`)
    const { provides } = declaration
    const conflict = provides.find((key) => {
      const reservation = this.#keyReservations.get(key)
      return this.#queuedKeys.has(key) || reservation?.retired === false
    })
    if (conflict !== undefined) {
      throw new TransitionRejected(
        'provision-conflict',
        `A queued or live component already claims service ${conflict}.`,
      )
    }
    if (this.#nextTicket >= Number.MAX_SAFE_INTEGER)
      throw new RangeError('Cordis admission ticket space exhausted.')
    const ticket = this.#nextTicket++ as AdmissionTicket
    this.#queue.set(ticket, { ticket, component, provides })
    for (const key of provides) this.#queuedKeys.add(key)
    return ticket
  }

  #removeRequest(entry: Entry): void {
    this.#queue.delete(entry.ticket)
    for (const key of entry.provides) this.#queuedKeys.delete(key)
  }

  cancel(ticket: AdmissionTicket): void {
    const entry = this.#queue.get(ticket)
    if (!entry)
      throw new TransitionRejected('disabled-input', `Admission ticket ${ticket} is not queued.`)
    this.#removeRequest(entry)
  }

  // Retired roots hold their reservations until the core's remove step.
  #admissibleHead(): Entry | undefined {
    const head = this.#queue.values().next().value
    return head && head.provides.every((key) => !this.#keyReservations.has(key)) ? head : undefined
  }

  admit(): Admission | undefined {
    const head = this.#admissibleHead()
    if (!head) return
    const { ticket, component, provides } = head
    const fiber = this.#core.install(component)
    if (provides.length) {
      const reservation = { keys: provides, retired: false }
      this.#fiberReservations.set(fiber, reservation)
      for (const key of provides) this.#keyReservations.set(key, reservation)
    }
    this.#removeRequest(head)
    return { ticket, component, fiber }
  }

  pending(): readonly QueueRequest[] {
    return [...this.#queue.values()].map(({ ticket, component }) => ({ ticket, component }))
  }

  enabled(): readonly QueueLabel[] {
    const core = this.#core.enabled()
    return this.#admissibleHead() ? [{ kind: 'admit' }, ...core] : core
  }

  advance(label?: QueueLabel): QueueTransition | undefined {
    if (label === undefined || label.kind === 'admit') {
      const result = this.admit()
      if (result) return { label: { kind: 'admit' }, event: { kind: 'admitted', ...result } }
      if (label !== undefined) return
    }
    const transition = this.#core.advance(label)
    if (transition?.label.kind === 'remove') {
      const { fiber } = transition.label
      const reservation = this.#fiberReservations.get(fiber)
      for (const key of reservation?.keys ?? []) this.#keyReservations.delete(key)
      this.#fiberReservations.delete(fiber)
    }
    return transition
  }

  settle(): readonly QueueTransition[] {
    const transitions: QueueTransition[] = []
    for (let step = this.advance(); step; step = this.advance()) transitions.push(step)
    return transitions
  }

  dispose(id: FiberId): void {
    this.#core.dispose(id)
    const reservation = this.#fiberReservations.get(id)
    if (reservation) reservation.retired = true
  }

  reset(id: FiberId): void {
    this.#core.reset(id)
  }
  restart(id: FiberId): void {
    this.#core.restart(id)
  }
  react(id: FiberId, event: string, payload?: string): FiberId {
    return this.#core.react(id, event, payload)
  }
  read(key: string, slot: string): ReturnType<Runtime['read']> {
    return this.#core.read(key, slot)
  }
  snapshot(): ReturnType<Runtime['snapshot']> {
    return this.#core.snapshot()
  }
  inspect(): ReturnType<Runtime['inspect']> {
    return this.#core.inspect()
  }
}

export function createQueuedRuntime(plan: Plan): QueuedRuntime {
  return new QueuedLifecycle(plan)
}
