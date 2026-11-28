import { types } from 'node:util'

export type MethodSignature = (...args: never[]) => unknown

declare const signature: unique symbol

export interface MethodDescriptor<Signature extends MethodSignature> {
  readonly [signature]: Signature
}

export type MethodDescriptorTable<Methods> = {
  readonly [Name in keyof Methods]: Name extends string | number
    ? `${Name}` extends '' | 'then'
      ? never
      : MethodDescriptor<MethodSignature>
    : never
}

export type OperationsFromMethods<Methods> = {
  readonly [
    Name in keyof Methods as Name extends string | number ? `${Name}` : never
  ]: Methods[Name] extends MethodDescriptor<infer Signature> ? Signature : never
}

const descriptors = new WeakSet<object>()

/** Declares the TypeScript signature of a method without supplying its implementation. */
export function method<Signature extends MethodSignature>(): MethodDescriptor<Signature> {
  const descriptor = Object.freeze(Object.create(null)) as MethodDescriptor<Signature>
  descriptors.add(descriptor)
  return descriptor
}

export function isMethodDescriptor(value: unknown): value is MethodDescriptor<MethodSignature> {
  return typeof value === 'object' && value !== null && descriptors.has(value)
}

function methodName(name: unknown): string {
  if (typeof name !== 'string' || name.trim() === '') throw new TypeError('Expected a method name.')
  if (name === 'then') throw new TypeError('A scope facade cannot expose a then method.')
  return name
}

export function operationalMethods(input: unknown): readonly string[] {
  if (typeof input !== 'object' || input === null || types.isProxy(input)) {
    throw new TypeError('Expected a plain method descriptor table.')
  }
  const prototype: unknown = Object.getPrototypeOf(input)
  if (prototype !== Object.prototype && prototype !== null) {
    throw new TypeError('Expected a plain method descriptor table.')
  }
  const methods: string[] = []
  for (const key of Reflect.ownKeys(input)) {
    const name = methodName(key)
    const property = Object.getOwnPropertyDescriptor(input, name)
    const entry: unknown =
      property?.enumerable && Object.hasOwn(property, 'value') ? property.value : undefined
    if (!isMethodDescriptor(entry)) {
      throw new TypeError(`Expected an own method() descriptor for ${name}.`)
    }
    methods.push(name)
  }
  return Object.freeze(methods)
}

export function legacyOperationalMethods(input: unknown): readonly string[] {
  if (
    types.isProxy(input) ||
    !Array.isArray(input) ||
    Object.getPrototypeOf(input) !== Array.prototype
  ) {
    throw new TypeError('Expected a plain array of method names.')
  }
  if (Reflect.ownKeys(input).length !== input.length + 1) {
    throw new TypeError('Expected a dense array of method names without extra properties.')
  }
  const methods = new Set<string>()
  for (let index = 0; index < input.length; index++) {
    const property = Object.getOwnPropertyDescriptor(input, String(index))
    if (!property?.enumerable || !Object.hasOwn(property, 'value')) {
      throw new TypeError('Expected an array of own method names.')
    }
    const name = methodName(property.value)
    if (methods.has(name)) throw new TypeError('Duplicate service method.')
    methods.add(name)
  }
  return Object.freeze([...methods])
}
