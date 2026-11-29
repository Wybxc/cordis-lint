import { types } from 'node:util'
import { runManagedRelease } from './chronological-trace.js'
import type { ResourceDriver } from './invocation.js'
import { driverMethod } from './resource-driver.js'

export interface StartupProviderDriver<Lease, Operations> extends ResourceDriver<Lease> {
  operations(lease: NoInfer<Lease>): Operations
}

export type StartupTicketAction =
  'start' | 'acquired' | 'refused' | 'prepared' | 'claim' | 'released' | 'leaked'

type Emit = (action: StartupTicketAction) => void

export interface StartupTicket {
  run(signal: AbortSignal, isCurrent: () => boolean, emit?: Emit): Promise<boolean>
  undo(emit?: Emit): Promise<void>
}

function startupDriverMethod<Driver extends object, Name extends keyof Driver>(
  driver: Driver,
  name: Name,
): Driver[Name] {
  const method = driverMethod(driver, name)
  if (!method) throw new TypeError(`A startup driver requires a ${String(name)} method.`)
  return method
}

/** A callable legacy driver remains a driver; an ordinary function schedules a task. */
export function isStartupBody(value: unknown): value is (...args: never[]) => unknown {
  if (typeof value !== 'function' || types.isProxy(value) || types.isGeneratorFunction(value)) {
    return false
  }
  for (let prototype: object | null = value; prototype; prototype = Object.getPrototypeOf(prototype)) {
    if (
      types.isProxy(prototype) ||
      Object.hasOwn(prototype, 'acquire') ||
      Object.hasOwn(prototype, 'release')
    )
      return false
  }
  return true
}

export function startupOperations<Lease, Operations>(
  driver: StartupProviderDriver<Lease, Operations>,
): (lease: Lease) => Operations {
  const operations = startupDriverMethod(driver, 'operations')
  if (
    types.isProxy(operations) ||
    types.isAsyncFunction(operations) ||
    types.isGeneratorFunction(operations)
  ) {
    throw new TypeError('A startup driver requires a synchronous operations method.')
  }
  return (lease) => Reflect.apply(operations, driver, [lease])
}

/** Reserves one lease and retains its cleanup even when preparation is skipped or fails. */
export function startupTicket<Value>(
  driver: ResourceDriver<Value>,
  prepare?: (value: Value) => void | PromiseLike<void>,
): StartupTicket {
  const acquire = startupDriverMethod(driver, 'acquire')
  const release = startupDriverMethod(driver, 'release')
  let running: Promise<boolean> | undefined
  let undoing: Promise<void> | undefined
  let withdraw: (() => void | PromiseLike<void>) | undefined

  async function undo(emit?: Emit): Promise<void> {
    await running?.catch(() => {})
    const owned = withdraw
    withdraw = undefined
    if (!owned) return
    emit?.('claim')
    try {
      await runManagedRelease(() => Promise.resolve(owned()))
    } catch (error) {
      emit?.('leaked')
      throw error
    }
    emit?.('released')
  }

  return {
    run(signal, isCurrent, emit) {
      return (running ??= Promise.resolve().then(async () => {
        if (undoing || signal.aborted || !isCurrent()) return false
        emit?.('start')
        let value: Value
        try {
          value = await Reflect.apply(acquire, driver, [signal])
        } catch (error) {
          emit?.('refused')
          throw error
        }
        withdraw = () => Reflect.apply(release, driver, [value])
        emit?.('acquired')
        if (undoing || signal.aborted || !isCurrent()) return false
        const preparation = prepare?.(value)
        if (preparation !== undefined) await preparation
        if (undoing || signal.aborted || !isCurrent()) return false
        emit?.('prepared')
        return true
      }))
    },
    undo(emit) {
      return (undoing ??= undo(emit))
    },
  }
}
