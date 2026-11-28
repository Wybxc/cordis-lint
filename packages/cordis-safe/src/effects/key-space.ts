import { types } from 'node:util'

declare const identityBrand: unique symbol
declare const callbackNamespaceTypes: unique symbol

/** The object carries reference identity. Its name is for diagnostics only. */
export interface IdentityKey {
  readonly [identityBrand]: true
}

export type StructuralKey = string | number | boolean | bigint | null | readonly StructuralKey[]
export type RegistryKey =
  Exclude<StructuralKey, readonly StructuralKey[]> | IdentityKey | readonly RegistryKey[]

export interface CallbackNamespace<Input, Output> extends IdentityKey {
  readonly [callbackNamespaceTypes]: (input: Input, output: Output) => readonly [Input, Output]
}

const identities = new WeakSet<IdentityKey>()
const namespaces = new WeakSet<IdentityKey>()

export function defineIdentityKey(name: string): IdentityKey {
  if (typeof name !== 'string' || name.trim() === '') throw new TypeError('Expected an identity name.')
  const identity = Object.freeze(Object.create(null)) as IdentityKey
  identities.add(identity)
  return identity
}

export function isIdentityKey(value: unknown): value is IdentityKey {
  return typeof value === 'object' && value !== null && identities.has(value as IdentityKey)
}

export function callbackNamespace<Input = unknown, Output = unknown>(
  name: string,
): CallbackNamespace<Input, Output> {
  const key = defineIdentityKey(name)
  namespaces.add(key)
  return key as CallbackNamespace<Input, Output>
}

export function isCallbackNamespace(value: unknown): value is IdentityKey {
  return isIdentityKey(value) && namespaces.has(value)
}

function arrayItems(array: readonly RegistryKey[]): readonly RegistryKey[] {
  if (Reflect.ownKeys(array).length !== array.length + 1) {
    throw new TypeError('A tuple key must be a dense array of own data values.')
  }
  const items: RegistryKey[] = []
  for (let index = 0; index < array.length; index++) {
    const item = Object.getOwnPropertyDescriptor(array, String(index))
    if (!item || !Object.hasOwn(item, 'value')) {
      throw new TypeError('A tuple key must be a dense array of own data values.')
    }
    items.push(item.value)
  }
  return items
}

/** Canonical codes are framed by constructor tags. Neither lookup nor withdrawal rereads a key. */
export class RegistryKeySpace {
  readonly #indices = new WeakMap<IdentityKey, number>()
  #nextIdentity = 0

  canonical(key: RegistryKey): string {
    type Frame = { readonly key: RegistryKey } | { readonly close: readonly RegistryKey[] }
    const active = new Set<readonly RegistryKey[]>()
    const pending: Frame[] = [{ key }]
    const code: string[] = []
    while (pending.length) {
      const frame = pending.pop()!
      if ('close' in frame) {
        active.delete(frame.close)
        code.push(']')
        continue
      }
      const { key } = frame
      if (key === null) {
        code.push('z')
      } else if (typeof key === 'string') {
        code.push('s', String(key.length), ':', key)
      } else if (typeof key === 'number' && Number.isFinite(key)) {
        code.push('n', String(key), ';')
      } else if (typeof key === 'bigint') {
        code.push('b', String(key), ';')
      } else if (typeof key === 'boolean') {
        code.push(key ? 't' : 'f')
      } else if (isIdentityKey(key)) {
        const identity = key
        let index = this.#indices.get(identity)
        if (index === undefined) {
          if (!Number.isSafeInteger(this.#nextIdentity))
            throw new RangeError('Registry identities exhausted.')
          index = this.#nextIdentity++
          this.#indices.set(identity, index)
        }
        code.push('i', String(index), ';')
      } else if (Array.isArray(key) && !types.isProxy(key)) {
        if (active.has(key)) throw new TypeError('A tuple key cannot contain a cycle.')
        active.add(key)
        const items = arrayItems(key)
        code.push('[')
        pending.push({ close: key })
        for (let index = items.length - 1; index >= 0; index--) pending.push({ key: items[index]! })
      } else {
        throw new TypeError('Expected a finite primitive, registry identity, or tuple key.')
      }
    }
    return code.join('')
  }
}
