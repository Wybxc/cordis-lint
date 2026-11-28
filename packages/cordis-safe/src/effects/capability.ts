import { types } from 'node:util'
import {
  priorityOf,
  type CallbackProjector,
  type CallbackRegistration,
  type EventHandler,
  type RegistryHandler,
} from './definitions.js'

type Register = (key: string, callback: RegistryHandler<unknown, unknown>, priority?: number) => void

function validatedRegistration(key: unknown, priority?: unknown): CallbackRegistration {
  if (typeof key !== 'string' || key === '')
    throw new TypeError('Expected a nonempty registration key.')
  if (priority !== undefined && typeof priority !== 'number') {
    throw new TypeError('Expected a numeric registration priority.')
  }
  return { key, priority: priorityOf(priority) }
}

export function projectRegistration(
  project: CallbackProjector,
  args: readonly unknown[],
): CallbackRegistration {
  const projected = project(...(args as readonly never[]))
  if (typeof projected === 'string') return validatedRegistration(projected)
  if (!projected || typeof projected !== 'object' || types.isProxy(projected)) {
    throw new TypeError('Expected a registration key or descriptor.')
  }
  const key = Object.getOwnPropertyDescriptor(projected, 'key')
  const priority = Object.getOwnPropertyDescriptor(projected, 'priority')
  if (!key || !('value' in key) || (priority && !('value' in priority))) {
    throw new TypeError('Expected own registration key and priority values.')
  }
  return validatedRegistration(key.value, priority?.value)
}

/** Projects domain arguments to one registration in the runtime-owned registry. */
export function registryCapability(
  commit: Register,
  effect: (operation: () => void) => void,
  projectors?: ReadonlyMap<string, CallbackProjector>,
): object {
  if (!projectors) {
    const register: Register = (key, handler, priority) => effect(() => commit(key, handler, priority))
    return Object.freeze({ register })
  }
  const operations: Record<string, (...args: unknown[]) => void> = Object.create(null)
  for (const [method, project] of projectors) {
    operations[method] = (...args) =>
      effect(() => {
        const handler = args.pop()
        if (typeof handler !== 'function')
          throw new TypeError('Expected a callback as the last argument.')
        const { key, priority } = projectRegistration(project, args)
        commit(key, handler as RegistryHandler<unknown, unknown>, priority)
      })
  }
  return Object.freeze(operations)
}

export function eventCapability(commit: Register, effect: (operation: () => void) => void): object {
  const on = (topic: string, handler: EventHandler<unknown>) => effect(() => commit(topic, handler, 0))
  return Object.freeze({ on })
}
