import { componentMetadata, type ComponentMetadata, type ComponentRef } from './definitions.js'

type Component = ComponentRef<never>

type TraceDependency = readonly [service: number, local: boolean, optional: boolean]
type TraceProvision = readonly [service: number, priority: number | null]

export type LifecycleTraceBinding = readonly [service: number, generation: number]

export type LifecycleTraceView = readonly LifecycleTraceBinding[]

export type LifecycleTraceResource = 'registry' | 'data' | 'sync-resource' | 'startup'

export type LifecycleTraceEvent =
  | {
      readonly kind: 'declare'
      readonly component: number
      readonly budget: number
      readonly dependencies: readonly TraceDependency[]
      readonly provisions: readonly TraceProvision[]
      readonly children: readonly number[]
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
      readonly kind: 'call'
      readonly call: number
      readonly owner: number
      readonly registry: number
      readonly registration: number
      readonly pins: readonly number[]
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
