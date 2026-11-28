import { types } from 'node:util'
import type { Operation } from './invocation.js'

type AsyncOperation = (...args: never[]) => Promise<unknown>
declare const implementationSignature: unique symbol

export interface ScopedImplementation<Signature> {
  readonly [implementationSignature]: Signature
}

export type ProviderImplementation<Operations extends object> = {
  readonly [Name in keyof Operations]: Operations[Name] extends AsyncOperation
    ? Operations[Name] | ScopedImplementation<Operations[Name]>
    : Operations[Name]
}

export interface ScopedOperation {
  readonly identity: symbol
  readonly run: (scope: unknown, args: never[]) => unknown
}

export type ProviderOperationTable = ReadonlyMap<string, Operation | ScopedOperation>

const implementations = new WeakMap<
  object,
  {
    readonly owner: object
    readonly body: (scope: unknown, ...args: never[]) => unknown
  }
>()

export function describeScopedImplementation(owner: object, body: unknown): object {
  if (typeof body !== 'function' || types.isProxy(body) || types.isGeneratorFunction(body)) {
    throw new TypeError('Expected a callable asynchronous provider implementation.')
  }
  const descriptor = Object.freeze(Object.create(null)) as object
  implementations.set(descriptor, {
    owner,
    body: body as (scope: unknown, ...args: never[]) => unknown,
  })
  return descriptor
}

export function scopedOperation(owner: object, descriptor: unknown): ScopedOperation | undefined {
  if (typeof descriptor !== 'object' || descriptor === null) return
  const implementation = implementations.get(descriptor)
  if (!implementation || implementation.owner !== owner) return
  return {
    identity: Symbol(),
    run: (scope, args) => Reflect.apply(implementation.body, undefined, [scope, ...args]),
  }
}
