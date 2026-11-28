import { types } from 'node:util'
import {
  priorityOf,
  type CallbackMethodMetadata,
  type CallbackProjector,
  type CallbackRegistration,
  type EventHandler,
  type RegistryHandler,
} from './definitions.js'
import { defineIdentityKey, isIdentityKey, type RegistryKey } from './key-space.js'
import type { ServiceProtocolMetadata } from './service-protocol.js'

type Register = (
  key: RegistryKey,
  callback: RegistryHandler<unknown, unknown>,
  priority?: number,
) => void

const rawRegistry = defineIdentityKey('raw registry')

export function rawRegistryPosition(key: RegistryKey): RegistryKey {
  return [rawRegistry, key]
}

function validatedRegistration(key: unknown, priority?: unknown): CallbackRegistration {
  if (priority !== undefined && typeof priority !== 'number') {
    throw new TypeError('Expected a numeric registration priority.')
  }
  return { key: key as RegistryKey, priority: priorityOf(priority) }
}

export function projectRegistration(
  project: CallbackProjector,
  args: readonly unknown[],
): CallbackRegistration {
  const projected = project(...(args as readonly never[]))
  if (
    !projected ||
    typeof projected !== 'object' ||
    Array.isArray(projected) ||
    isIdentityKey(projected)
  ) {
    return validatedRegistration(projected)
  }
  if (types.isProxy(projected)) throw new TypeError('Expected a registration key or descriptor.')
  const descriptor = Object.getOwnPropertyDescriptor(projected, 'key')
  const priority = Object.getOwnPropertyDescriptor(projected, 'priority')
  if (
    !descriptor ||
    !Object.hasOwn(descriptor, 'value') ||
    (priority && !Object.hasOwn(priority, 'value'))
  ) {
    throw new TypeError('Expected own registration key and priority values.')
  }
  return validatedRegistration(descriptor.value, priority?.value)
}

export function callbackPosition(
  member: Pick<CallbackMethodMetadata, 'namespace'> & { readonly projector?: CallbackProjector },
  args: readonly unknown[],
): CallbackRegistration {
  const { key, priority } = member.projector
    ? projectRegistration(member.projector, args)
    : { key: args as readonly RegistryKey[], priority: undefined }
  return { key: [member.namespace, key], priority }
}

function lastHandler(args: unknown[]): RegistryHandler<unknown, unknown> {
  const handler = args.pop()
  if (typeof handler !== 'function') throw new TypeError('Expected a callback as the last argument.')
  return handler as RegistryHandler<unknown, unknown>
}

/** Projects domain arguments to one registration in the runtime-owned registry. */
export function registryCapability(
  commit: Register,
  effect: (operation: () => void) => void,
  projectors?: ReadonlyMap<string, CallbackMethodMetadata>,
): object {
  if (!projectors) {
    const register: Register = (key, handler, priority) =>
      effect(() => commit(rawRegistryPosition(key), handler, priority))
    return Object.freeze({ register })
  }
  const operations: Record<string, (...args: unknown[]) => void> = Object.create(null)
  for (const [method, projector] of projectors) {
    operations[method] = (...args) =>
      effect(() => {
        const handler = lastHandler(args)
        const { key, priority } = callbackPosition(projector, args)
        commit(key, handler, priority)
      })
  }
  return Object.freeze(operations)
}

export function eventCapability(commit: Register, effect: (operation: () => void) => void): object {
  const on = (topic: string, handler: EventHandler<unknown>) =>
    effect(() => {
      if (typeof topic !== 'string' || topic === '') throw new TypeError('Expected an event topic.')
      commit(topic, handler, 0)
    })
  return Object.freeze({ on })
}

export function protocolActivation(
  members: ServiceProtocolMetadata['members'],
  commit: Register,
  effect: (operation: () => void) => void,
): object {
  const activation: Record<string, (...args: unknown[]) => void> = Object.create(null)
  for (const [name, member] of members) {
    if (member.kind === 'operation') continue
    activation[name] = (...args) =>
      effect(() => {
        const handler = lastHandler(args)
        if (member.kind === 'multicast') {
          if (args.length !== 0) throw new TypeError('Expected one listener.')
          commit(member.namespace, handler)
        } else {
          const { key, priority } = callbackPosition(member, args)
          commit(key, handler, priority)
        }
      })
  }
  return Object.freeze(activation)
}
