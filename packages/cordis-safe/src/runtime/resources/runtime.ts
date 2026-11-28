import { types } from 'node:util'
import {
  componentsOf,
  describePlan,
  PlanRejected,
  type Diagnostic,
  type Plan,
} from '../../model/index.js'
import { LifecycleRuntime, resourceMode } from '../lifecycle/runtime.js'
import type { FiberId, LifecycleLabel, Resolution, Snapshot } from '../lifecycle/types.js'
import type {
  ResourceDriver,
  ResourceDrivers,
  ResourceFailure,
  ResourceInspection,
  ResourceOutcome,
  ResourceRelease,
  ResourceRequest,
  ResourceRuntime,
  ResourceTransition,
} from './types.js'

interface HeldResource {
  readonly request: ResourceRequest
  readonly release: ResourceRelease
}

function driverFailure(
  phase: ResourceFailure['phase'],
  { driver, token, fiber }: ResourceRequest,
  cause: unknown,
): ResourceFailure {
  let message = 'Resource driver failed.'
  try {
    if (typeof cause === 'string') message = cause
    else if (cause instanceof Error && typeof cause.message === 'string') message = cause.message
  } catch {
    // Error reporting must survive broken accessors on host exceptions.
  }
  return Object.freeze({ phase, driver, token, fiber, message })
}

class ResourceMachine implements ResourceRuntime {
  readonly #core: LifecycleRuntime
  readonly #drivers = new Map<string, ResourceDriver>()
  readonly #held = new Map<number, HeldResource>()
  readonly #released: number[] = []
  readonly #leaked: number[] = []
  readonly #failures: ResourceFailure[] = []
  #tail: Promise<void> = Promise.resolve()

  constructor(plan: Plan, drivers: ResourceDrivers) {
    if (!drivers || typeof drivers !== 'object' || types.isProxy(drivers)) {
      throw new TypeError('Expected a resource driver table.')
    }
    const diagnostics: Diagnostic[] = []
    const components = componentsOf(plan)
    for (const [name, component] of Object.entries(components)) {
      const path = ['components', name]
      if (component.optional?.length || component.variants?.length) {
        diagnostics.push({
          code: 'resource-profile',
          path: [...path, component.optional?.length ? 'optional' : 'variants'],
          message: 'Resource accounting uses core startup programs.',
        })
      }
      for (const [event, reaction] of Object.entries(component.reactions ?? {})) {
        if (typeof reaction !== 'string') {
          diagnostics.push({
            code: 'resource-profile',
            path: [...path, 'reactions', event],
            message: 'Resource accounting supports core reactions with one static target.',
          })
        }
      }
    }
    for (const { path, driver } of describePlan(plan).resourceAcquisitions) {
      if (this.#drivers.has(driver)) continue
      const implementation: unknown = Object.getOwnPropertyDescriptor(drivers, driver)?.value
      if (typeof implementation !== 'function') {
        diagnostics.push({
          code: 'missing-resource-driver',
          path: [...path, 'driver'],
          message: `Resource driver ${JSON.stringify(driver)} is not installed.`,
        })
      } else {
        this.#drivers.set(driver, implementation as ResourceDriver)
      }
    }
    if (diagnostics.length) throw new PlanRejected(diagnostics)
    this.#core = new LifecycleRuntime({ plan, resources: resourceMode })
  }

  #serial<T>(action: () => T | Promise<T>): Promise<T> {
    const result = this.#tail.then(action)
    this.#tail = result.then(
      () => undefined,
      () => undefined,
    )
    return result
  }

  install(component: string): Promise<FiberId> {
    return this.#serial(() => this.#core.install(component))
  }

  dispose(id: FiberId): Promise<void> {
    return this.#serial(() => this.#core.dispose(id))
  }

  reset(id: FiberId): Promise<void> {
    return this.#serial(() => this.#core.reset(id))
  }

  restart(id: FiberId): Promise<void> {
    return this.#serial(() => this.#core.restart(id))
  }

  react(id: FiberId, event: string): Promise<FiberId> {
    return this.#serial(() => this.#core.react(id, event))
  }

  async #advance(label?: LifecycleLabel): Promise<ResourceTransition | undefined> {
    const prepared = this.#core.prepareResourceStep(label)
    if (!prepared) return

    if (prepared.acquisition) {
      const request = Object.freeze(prepared.acquisition)
      const { driver, token, fiber } = request
      let release: ResourceRelease
      try {
        release = await this.#drivers.get(driver)!(request)
        if (typeof release !== 'function')
          throw new TypeError('Acquire must return a release function.')
      } catch (cause) {
        const transition = this.#core.rejectAcquisition(prepared.label)
        const resource = driverFailure('acquire-failed', request, cause)
        this.#failures.push(resource)
        return { ...transition, resource }
      }
      const transition = this.#core.advance(prepared.label)!
      this.#held.set(token, { request, release })
      return { ...transition, resource: { phase: 'acquired', driver, token, fiber } }
    }

    if (prepared.withdrawal !== undefined) {
      const held = this.#held.get(prepared.withdrawal)
      if (held) {
        const { request, release } = held
        const { token, driver, fiber } = request
        let resource: ResourceOutcome
        try {
          await release()
          resource = { phase: 'released', driver, token, fiber }
        } catch (cause) {
          resource = driverFailure('leaked', request, cause)
        }
        const transition = this.#core.advance(prepared.label)!
        this.#held.delete(token)
        if (resource.phase === 'leaked') {
          this.#leaked.push(token)
          this.#failures.push(resource)
        } else {
          this.#released.push(token)
        }
        return { ...transition, resource }
      }
    }

    return this.#core.advance(prepared.label)
  }

  advance(label?: LifecycleLabel): Promise<ResourceTransition | undefined> {
    const selected = label && { kind: label.kind, fiber: label.fiber }
    return this.#serial(() => this.#advance(selected))
  }

  settle(): Promise<readonly ResourceTransition[]> {
    return this.#serial(async () => {
      const transitions: ResourceTransition[] = []
      for (let step = await this.#advance(); step; step = await this.#advance()) transitions.push(step)
      return transitions
    })
  }

  enabled(): readonly LifecycleLabel[] {
    return this.#core.enabled()
  }

  read(key: string, slot: string): Resolution {
    return this.#core.read(key, slot)
  }

  snapshot(): Snapshot {
    return this.#core.snapshot()
  }

  inspect(): ResourceInspection {
    return {
      ...this.#core.inspect(),
      held: [...this.#held.keys()].reverse(),
      released: this.#released.toReversed(),
      leaked: this.#leaked.toReversed(),
      resourceFailures: this.#failures.toReversed(),
    }
  }
}

export function createResourceRuntime(plan: Plan, drivers: ResourceDrivers): ResourceRuntime {
  return new ResourceMachine(plan, drivers)
}
