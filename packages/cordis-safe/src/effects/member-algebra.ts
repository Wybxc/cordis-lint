import { types } from 'node:util'
import { callbackPosition, lastHandler, type Register } from './capability.js'
import type { EmissionResult } from './definitions.js'
import { executableOrder, type ExecutableHandler } from './executable.js'
import { canonicalJson, normalizeJson } from './json-data.js'
import type { IdentityKey, RegistryKey } from './key-space.js'
import type { LifecycleTraceDispatchMode } from './lifecycle-trace.js'
import type { RegistrationMetadata, Selection } from './registry.js'
import { ownData, type ProtocolMember, type ServiceProtocolMetadata } from './service-protocol.js'

interface ActivationEffects {
  register(member: string, ...args: [...Parameters<Register>, metadata?: RegistrationMetadata]): void
  contribute(member: string, key: RegistryKey, value: unknown, priority?: number): void
}

export interface MemberCalls<Binding, Context> {
  select(
    binding: Binding,
    key: RegistryKey,
    input: unknown,
    signal?: AbortSignal,
    request?: number,
    context?: Context,
  ): Promise<Selection<unknown>>
  emit(
    binding: Binding,
    key: RegistryKey,
    input: unknown,
    signal?: AbortSignal,
    request?: number,
    context?: Context,
  ): Promise<EmissionResult>
  ordered(
    binding: Binding,
    key: RegistryKey,
    input: unknown,
    signal?: AbortSignal,
    request?: number,
    context?: Context,
  ): Promise<Selection<unknown>>
  priority(binding: Binding, key: RegistryKey): Selection<unknown>
  multiset(binding: Binding, key: RegistryKey): Selection<unknown>
  catalog(binding: Binding, namespace: IdentityKey): Selection<unknown>
}

export interface MemberAlgebra {
  readonly routing?: LifecycleTraceDispatchMode
  activate?(effects: ActivationEffects, args: unknown[], member: string): void
  call<Binding, Context>(
    calls: MemberCalls<Binding, Context>,
    binding: Binding,
    args: unknown[],
    signal?: AbortSignal,
    request?: number,
    context?: Context,
  ): Promise<Selection<unknown> | EmissionResult>
}

type ManagedMember = Exclude<ProtocolMember, { kind: 'operation' | 'published' }>

export function dataPosition(namespace: IdentityKey, args: readonly unknown[]): RegistryKey {
  // RegistryKeySpace validates and snapshots the tuple before it reaches the store.
  return [namespace, args as readonly RegistryKey[]]
}

function priorityInput(input: unknown): { value: unknown; priority?: number } {
  if (typeof input !== 'object' || input === null || types.isProxy(input)) {
    throw new TypeError('Expected a priority contribution with a value.')
  }
  const prototype: unknown = Object.getPrototypeOf(input)
  if (prototype !== null && prototype !== Object.prototype) {
    throw new TypeError('Expected a plain priority contribution.')
  }
  const keys = Reflect.ownKeys(input)
  if (keys.some((key) => key !== 'value' && key !== 'priority')) {
    throw new TypeError('Expected only value and priority fields.')
  }
  const value = Object.getOwnPropertyDescriptor(input, 'value')
  const priority = Object.getOwnPropertyDescriptor(input, 'priority')
  if (
    !value?.enumerable ||
    !Object.hasOwn(value, 'value') ||
    (priority &&
      (!priority.enumerable ||
        !Object.hasOwn(priority, 'value') ||
        (priority.value !== undefined && typeof priority.value !== 'number')))
  ) {
    throw new TypeError('Expected a data value and an optional numeric priority.')
  }
  return { value: value.value, priority: priority?.value }
}

function callbackAlgebra(member: Extract<ManagedMember, { kind: 'callback' }>): MemberAlgebra {
  return {
    routing: 'selection',
    activate(effects, args, name) {
      if (member.cataloged) {
        const fields = ownData(args.pop(), 'callback contribution')
        if (!fields.has('value') || !fields.has('handle') || fields.size !== 2) {
          throw new TypeError('Expected a callback contribution with value and handle.')
        }
        const handler = lastHandler([fields.get('handle')])
        const value = normalizeJson(fields.get('value'))
        const { key, priority } = callbackPosition(member, args)
        effects.register(name, key, handler, priority, undefined, {
          namespace: member.namespace,
          value,
          code: canonicalJson(value),
        })
      } else {
        const handler = lastHandler(args)
        const { key, priority } = callbackPosition(member, args)
        effects.register(name, key, handler, priority)
      }
    },
    call(calls, binding, args, signal, request, context) {
      if (args.length === 0) throw new TypeError('Expected a callback request.')
      const input = args.pop()
      return calls.select(binding, callbackPosition(member, args).key, input, signal, request, context)
    },
  }
}

function multicastAlgebra(namespace: IdentityKey): MemberAlgebra {
  return {
    routing: 'broadcast',
    activate(effects, args, name) {
      const handler = lastHandler(args)
      if (args.length !== 0) throw new TypeError('Expected one listener.')
      effects.register(name, namespace, handler)
    },
    call(calls, binding, args, signal, request, context) {
      if (args.length !== 1) throw new TypeError('Expected one event payload.')
      return calls.emit(binding, namespace, args[0], signal, request, context)
    },
  }
}

function executableAlgebra(namespace: IdentityKey): MemberAlgebra {
  return {
    routing: 'ordered',
    activate(effects, args, name) {
      const layer = lastHandler(args) as unknown as ExecutableHandler<unknown, unknown>
      const { key, priority } = executableOrder(args.pop())
      effects.register(
        name,
        dataPosition(namespace, args),
        (input, scope, next) => {
          if (!next) throw new TypeError('Executable registration requires a continuation owner.')
          return layer(input, next, scope)
        },
        priority,
        key,
      )
    },
    call(calls, binding, args, signal, request, context) {
      if (args.length === 0) throw new TypeError('Expected an executable request.')
      const input = args.pop()
      return calls.ordered(binding, dataPosition(namespace, args), input, signal, request, context)
    },
  }
}

function dataAlgebra({ namespace, policy }: Extract<ManagedMember, { kind: 'data' }>): MemberAlgebra {
  return {
    activate(effects, args, name) {
      if (args.length === 0) throw new TypeError('Expected a data contribution.')
      const payload = args.pop()
      const { value, priority } = policy === 'priority' ? priorityInput(payload) : { value: payload }
      effects.contribute(name, dataPosition(namespace, args), value, priority)
    },
    async call(calls, binding, args, signal) {
      signal?.throwIfAborted()
      return calls[policy](binding, dataPosition(namespace, args))
    },
  }
}

function catalogAlgebra(namespace: IdentityKey): MemberAlgebra {
  return {
    async call(calls, binding, args, signal) {
      if (args.length !== 0) throw new TypeError('Expected a catalog observation with no arguments.')
      signal?.throwIfAborted()
      return calls.catalog(binding, namespace)
    },
  }
}

const compiled = new WeakMap<ServiceProtocolMetadata, ReadonlyMap<string, MemberAlgebra>>()

export function memberAlgebras(protocol: ServiceProtocolMetadata): ReadonlyMap<string, MemberAlgebra> {
  const previous = compiled.get(protocol)
  if (previous) return previous
  const members = new Map<string, MemberAlgebra>()
  for (const [name, member] of protocol.members) {
    switch (member.kind) {
      case 'operation':
      case 'published':
        break
      case 'callback':
        members.set(name, callbackAlgebra(member))
        break
      case 'multicast':
        members.set(name, multicastAlgebra(member.namespace))
        break
      case 'executable':
        members.set(name, executableAlgebra(member.namespace))
        break
      case 'data':
        members.set(name, dataAlgebra(member))
        break
      case 'catalog-entries':
        members.set(name, catalogAlgebra(member.namespace))
        break
    }
  }
  compiled.set(protocol, members)
  return members
}

export function protocolActivation(
  protocol: ServiceProtocolMetadata,
  effects: ActivationEffects,
  effect: (operation: () => void) => void,
  permissions?: ReadonlySet<string>,
): object {
  const activation: Record<string, (...args: unknown[]) => void> = Object.create(null)
  for (const [name, member] of memberAlgebras(protocol)) {
    const activate = member.activate
    if (!activate || (permissions && !permissions.has(name))) continue
    activation[name] = (...args) => effect(() => activate(effects, args, name))
  }
  return Object.freeze(activation)
}
