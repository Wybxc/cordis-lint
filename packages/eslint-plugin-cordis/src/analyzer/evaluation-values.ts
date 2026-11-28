import type ts from 'typescript'

export type Scalar = null | undefined | boolean | number | string
export type ValueRecord = { [name: string]: Value }
export type Value = Scalar | Value[] | ValueRecord | Callable | Opaque

export class EvaluationUnknown extends Error {
  constructor(
    readonly node: ts.Node,
    message: string,
  ) {
    super(message)
    this.name = 'EvaluationUnknown'
  }
}

export class Callable {
  readonly #call: (args: readonly Value[], node: ts.Node, receiver: Value) => Value

  constructor(call: (args: readonly Value[], node: ts.Node, receiver: Value) => Value) {
    this.#call = call
  }

  invoke(args: readonly Value[], node: ts.Node, receiver: Value): Value {
    return this.#call(args, node, receiver)
  }
}

export class Opaque {}

export function makeRecord(): ValueRecord {
  return Object.create(null) as ValueRecord
}

export function isRecord(value: Value): value is ValueRecord {
  return value !== null && typeof value === 'object' && Object.getPrototypeOf(value) === null
}

export function scalar(value: Value, node: ts.Node): Scalar {
  if (value === null || typeof value !== 'object') return value
  throw new EvaluationUnknown(node, 'Object-to-primitive conversion is outside evaluation.')
}

export function integer(value: Value, node: ts.Node): number {
  const number = Number(scalar(value, node))
  return Number.isNaN(number) ? 0 : Math.trunc(number)
}

export function keyOf(value: Value, node: ts.Node): string {
  return String(scalar(value, node))
}

export function own(object: ValueRecord | Value[], key: string, node: ts.Node): Value {
  const property = Object.getOwnPropertyDescriptor(object, key)
  if (!property) return
  if (Object.hasOwn(property, 'value')) return property.value as Value
  throw new EvaluationUnknown(node, 'Getter and setter properties are outside evaluation.')
}

export function arrayIndex(key: string): number | undefined {
  const index = Number(key)
  if (Number.isSafeInteger(index) && index >= 0 && index < 0xffffffff && String(index) === key) {
    return index
  }
}
