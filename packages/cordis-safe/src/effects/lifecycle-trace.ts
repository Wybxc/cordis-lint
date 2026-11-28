import { componentMetadata, type ComponentMetadata, type ComponentRef } from './definitions.js'
import type { StartupTicketAction } from './startup.js'
import type { InvocationAction } from './trace.js'

type Component = ComponentRef<never>

type TraceDependency = readonly [service: number, local: boolean, optional: boolean]
type TraceProvision = readonly [service: number, priority: number | null]

export type LifecycleTraceBinding = readonly [service: number, generation: number]

export type LifecycleTraceView = readonly LifecycleTraceBinding[]

export type LifecycleTraceResource = 'registry' | 'data' | 'sync-resource' | 'startup'

export type LifecycleTraceDispatchMode = 'selection' | 'broadcast' | 'ordered'

export type LifecycleTraceSelectionResult = 'value' | 'absent' | 'conflict'

export type LifecycleTraceInvocationAction =
  Exclude<InvocationAction, { kind: 'ack' }> | { readonly kind: 'scope-closed' }

interface RouteOrigin {
  readonly caller: number
  readonly work: number
}

export type LifecycleTraceEvent =
  | {
      readonly kind: 'declare'
      readonly component: number
      readonly budget: number
      readonly dependencies: readonly TraceDependency[]
      readonly provisions: readonly TraceProvision[]
      readonly children: readonly number[]
      readonly resources: readonly number[]
    }
  | {
      readonly kind: 'root'
      readonly instance: number
      readonly component: number
      readonly root: number
    }
  | {
      readonly kind: 'request'
      readonly instance: number
      readonly action: 'restart' | 'dispose'
    }
  | {
      readonly kind: 'begin'
      readonly instance: number
      readonly generation: number
      readonly view: LifecycleTraceView
    }
  | {
      readonly kind: 'startup-job'
      readonly generation: number
      readonly job: number
      readonly mode: 'legacy' | 'scope'
    }
  | { readonly kind: 'startup-job-start'; readonly generation: number; readonly job: number }
  | {
      readonly kind: 'startup-lease'
      readonly generation: number
      readonly job: number
      readonly ticket: number
      readonly token: number
    }
  | {
      readonly kind: 'startup-provide'
      readonly generation: number
      readonly job: number
      readonly service: number
    }
  | {
      readonly kind: 'startup-job-end'
      readonly generation: number
      readonly job: number
      readonly successful: boolean
    }
  | { readonly kind: 'effect'; readonly generation: number }
  | {
      readonly kind: 'effect-end'
      readonly generation: number
      readonly successful: boolean
    }
  | {
      readonly kind: 'provide'
      readonly generation: number
      readonly service: number
      readonly asynchronous: boolean
    }
  | {
      readonly kind: 'spawn'
      readonly generation: number
      readonly instance: number
      readonly component: number
      readonly slot: number
    }
  | {
      readonly kind: 'own'
      readonly generation: number
      readonly token: number
      readonly resource: LifecycleTraceResource
      readonly binding?: LifecycleTraceBinding
      readonly position?: number
      readonly priority?: number
      readonly orderKey?: string
    }
  | {
      readonly kind: 'fault' | 'starting' | 'startup-done' | 'publish' | 'clean' | 'finish'
      readonly generation: number
    }
  | {
      readonly kind: 'close'
      readonly generation: number
      readonly generations: readonly number[]
    }
  | {
      readonly kind: 'route'
      readonly request: number
      readonly caller: number | null
      readonly work: number | null
      readonly service: number
      readonly mode: LifecycleTraceDispatchMode
      readonly result: LifecycleTraceSelectionResult
      readonly generation?: number
    }
  | {
      readonly kind: 'select'
      readonly request: number
      readonly position: number
      readonly result: LifecycleTraceSelectionResult
      readonly registrations: readonly number[]
    }
  | { readonly kind: 'route-end'; readonly request: number; readonly successful: boolean }
  | {
      readonly kind: 'call'
      readonly request: number
      readonly call: number
      readonly owner: number
      readonly registry: number
      readonly registration: number
      readonly pins: readonly number[]
    }
  | {
      readonly kind: 'provider-call'
      readonly parent: number
      readonly work: number
      readonly call: number
      readonly service: number
      readonly generation: number
      readonly pins: readonly number[]
    }
  | {
      readonly kind: 'ordered-enter' | 'ordered-discard'
      readonly request: number
      readonly index: number
      readonly call: number
    }
  | {
      readonly kind: 'ordered-next'
      readonly request: number
      readonly index: number
      readonly call: number
      readonly work: number
    }
  | {
      readonly kind: 'local-scope'
      readonly parent: number
      readonly work: number
      readonly call: number
    }
  | {
      readonly kind: 'invocation'
      readonly call: number
      readonly action: LifecycleTraceInvocationAction
    }
  | {
      readonly kind: 'startup'
      readonly generation: number
      readonly ticket: number
      readonly action: StartupTicketAction
    }
  | { readonly kind: 'ack'; readonly call: number }
  | { readonly kind: 'claim' | 'undo'; readonly generation: number; readonly token: number }
  | { readonly kind: 'remove'; readonly instance: number }

type DeclarationFrame =
  | { readonly reference: Component }
  | { readonly component: number; readonly metadata: ComponentMetadata }

/** Captures scheduler facts by identity. Pulling a batch leaves subsequent identities intact. */
export class LifecycleTrace {
  readonly #components = new WeakMap<Component, number>()
  readonly #services = new WeakMap<object, number>()
  readonly #positions = new WeakMap<object, Map<string, number>>()
  #nextRequest = 0
  #nextComponent = 0
  #nextService = 0
  #events: LifecycleTraceEvent[] = []

  service(reference: object): number {
    const known = this.#services.get(reference)
    if (known !== undefined) return known
    const service = this.#nextService++
    this.#services.set(reference, service)
    return service
  }

  position(registry: object, canonical: string): number {
    let positions = this.#positions.get(registry)
    if (!positions) {
      positions = new Map()
      this.#positions.set(registry, positions)
    }
    const known = positions.get(canonical)
    if (known !== undefined) return known
    const position = positions.size
    positions.set(canonical, position)
    return position
  }

  route(
    service: object,
    mode: LifecycleTraceDispatchMode,
    result: LifecycleTraceSelectionResult,
    generation?: number,
    origin?: RouteOrigin,
  ): number {
    const request = this.#nextRequest++
    this.emit({
      kind: 'route',
      request,
      caller: origin?.caller ?? null,
      work: origin?.work ?? null,
      service: this.service(service),
      mode,
      result,
      ...(generation !== undefined && { generation }),
    })
    return request
  }

  invocation(call: number, action: InvocationAction): void {
    this.emit({
      kind: 'invocation',
      call,
      action: action.kind === 'ack' ? { kind: 'scope-closed' } : action,
    })
  }

  component(reference: Component): number {
    const known = this.#components.get(reference)
    if (known !== undefined) return known
    // Children are declared before the row that references them. The worklist
    // keeps a deep but admitted declaration graph off the host call stack.
    const pending: DeclarationFrame[] = [{ reference }]
    while (pending.length) {
      const frame = pending.pop()!
      if ('metadata' in frame) {
        const { component, metadata } = frame
        this.emit({
          kind: 'declare',
          component,
          budget: metadata.maxEffects,
          dependencies: metadata.dependencies.map(({ service, local, optional }) => [
            this.service(service),
            local,
            optional,
          ]),
          provisions: [...metadata.provisions].map(([service, priority]) => [
            this.service(service),
            priority ?? null,
          ]),
          children: [...metadata.children].map((child) => this.#components.get(child)!),
          resources: [...metadata.resources].map((service) => this.service(service)),
        })
      } else if (!this.#components.has(frame.reference)) {
        const metadata = componentMetadata(frame.reference)
        const component = this.#nextComponent++
        this.#components.set(frame.reference, component)
        pending.push({ component, metadata })
        const children = [...metadata.children]
        for (let index = children.length - 1; index >= 0; index--) {
          pending.push({ reference: children[index] })
        }
      }
    }
    return this.#components.get(reference)!
  }

  emit(event: LifecycleTraceEvent): void {
    this.#events.push(event)
  }

  take(): readonly LifecycleTraceEvent[] {
    const events = this.#events
    this.#events = []
    return events
  }
}
