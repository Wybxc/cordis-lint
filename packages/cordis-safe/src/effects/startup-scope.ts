import { AsyncLocalStorage } from 'node:async_hooks'
import { types } from 'node:util'
import type { JsonValue } from '../model/program.js'
import type { EffectService } from './definitions.js'
import type { ResourceDriver } from './invocation.js'
import type { ServiceAccess } from './projection.js'

export const startupWork = new AsyncLocalStorage<{
  readonly episode: object
  readonly projection?: { open: boolean }
  readonly task?: object
}>()

interface StartupTaskHooks {
  readonly episode: object
  readonly signal: AbortSignal
  readonly current: () => boolean
  acquire<Value>(driver: ResourceDriver<Value>, canDeliver: () => boolean): Promise<Value>
  provide(service: EffectService, implementation: unknown): void
  implement(body: unknown): unknown
  snapshotMembers(reference: ServiceAccess): readonly string[]
  snapshotValue(reference: ServiceAccess, member: string): JsonValue
}

/** Closing authority and waiting for admitted work are distinct lifecycle transitions. */
export async function runStartupTask(
  body: (...args: never[]) => unknown,
  hooks: StartupTaskHooks,
): Promise<boolean> {
  const { episode, signal, current } = hooks
  const task = {}
  let open = true
  let failure: { cause: unknown } | undefined
  let pending: Promise<void> | undefined
  const canDeliver = () => open && !failure && !signal.aborted && current()

  function guard(): void {
    signal.throwIfAborted()
    if (!open || !current() || startupWork.getStore()?.task !== task) {
      throw new TypeError('The startup scope is closed or belongs to another task.')
    }
    if (failure) throw failure.cause
  }
  function effect<T>(operation: () => T): T {
    guard()
    try {
      return operation()
    } catch (cause) {
      failure ??= { cause }
      throw cause
    }
  }

  const scope = Object.freeze({
    signal,
    acquire<Value>(driver: ResourceDriver<Value>): Promise<Value> {
      try {
        return effect(() => {
          if (pending)
            throw new TypeError('Await the current startup acquisition before starting another.')
          const result = hooks
            .acquire(driver, canDeliver)
            .then((value) => {
              guard()
              return value
            })
            .catch((cause: unknown) => {
              failure ??= { cause }
              throw cause
            })
            .finally(() => {
              pending = undefined
            })
          // Observe failure even when the task drops this promise.
          pending = result.then(
            () => {},
            () => {},
          )
          return result
        })
      } catch (cause) {
        const result = Promise.reject<Value>(cause)
        void result.catch(() => {})
        return result
      }
    },
    read(reference: ServiceAccess): object {
      return effect(() => {
        const facade = Object.create(null) as object
        for (const member of hooks.snapshotMembers(reference)) {
          Object.defineProperty(facade, member, {
            enumerable: true,
            get: () => effect(() => hooks.snapshotValue(reference, member)),
          })
        }
        return Object.freeze(facade)
      })
    },
    provide: (service: EffectService, implementation?: unknown) =>
      effect(() => hooks.provide(service, implementation)),
    implement: (provider: unknown) => effect(() => hooks.implement(provider)),
  })

  try {
    const returned: unknown = startupWork.run({ episode, task }, () => {
      const value: unknown = Reflect.apply(body, undefined, [scope])
      return value !== null &&
        (typeof value === 'object' || typeof value === 'function') &&
        typeof Reflect.get(value, 'then') === 'function'
        ? Promise.resolve(value)
        : value
    })
    const value: unknown = types.isPromise(returned) ? await returned : returned
    if (value !== undefined) throw new TypeError('A startup callback must resolve to undefined.')
  } catch (cause) {
    failure ??= { cause }
  } finally {
    open = false
  }

  await pending
  if (!current()) return false
  if (failure) throw failure.cause
  return true
}
