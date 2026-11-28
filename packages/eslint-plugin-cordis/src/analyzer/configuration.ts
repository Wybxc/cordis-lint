import { createHash } from 'node:crypto'
import { readFileSync, statSync } from 'node:fs'
import { resolve } from 'node:path'
import type { JsonValue } from 'cordis-safe'
import ts from 'typescript'
import { EvaluationUnknown, type Evaluator, type Value } from './evaluation.js'

type Path = readonly (string | number)[]

interface InputFailure {
  readonly path: Path
  readonly message: string
}

export interface ConfigurationFile {
  readonly file: string
  readonly sha256: string
  readonly value: JsonValue
}

export type ConfigurationRead =
  | { readonly kind: 'value'; readonly input: ConfigurationFile }
  | { readonly kind: 'unknown'; readonly file: string; readonly message: string }

export class ConfigurationUnknown extends EvaluationUnknown {
  constructor(
    node: ts.Node,
    readonly path: Path,
    message: string,
  ) {
    super(node, message)
  }
}

const maxBytes = 2 * 1024 * 1024

function snapshot(input: unknown, depth = 0): JsonValue {
  if (depth > 64) throw new Error('Configuration exceeds its data nesting limit.')
  if (input === null || typeof input === 'string' || typeof input === 'boolean') return input
  if (typeof input === 'number' && Number.isFinite(input)) return input
  if (Array.isArray(input)) {
    return Object.freeze(input.map((element: unknown) => snapshot(element, depth + 1)))
  }
  if (input && typeof input === 'object') {
    const object: Record<string, JsonValue> = Object.create(null)
    for (const [name, element] of Object.entries(input)) object[name] = snapshot(element, depth + 1)
    return Object.freeze(object)
  }
  throw new Error('Configuration contains a non-finite JSON value.')
}

export function readConfiguration(path: string): ConfigurationRead {
  const file = resolve(path)
  let bytes: Buffer
  try {
    const stat = statSync(file)
    if (!stat.isFile()) {
      return { kind: 'unknown', file, message: 'Expected a regular JSON configuration file.' }
    }
    if (stat.size > maxBytes) {
      return { kind: 'unknown', file, message: 'Configuration exceeds its 2 MiB input limit.' }
    }
    bytes = readFileSync(file)
  } catch (error) {
    const message = error instanceof Error ? error.message : String(error)
    return { kind: 'unknown', file, message: 'Unable to read JSON configuration. ' + message }
  }
  if (bytes.length > maxBytes) {
    return { kind: 'unknown', file, message: 'Configuration exceeds its 2 MiB input limit.' }
  }
  try {
    const value = snapshot(JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(bytes)))
    const sha256 = createHash('sha256').update(bytes).digest('hex')
    return { kind: 'value', input: { file, value, sha256 } }
  } catch (error) {
    const message = error instanceof Error ? error.message : String(error)
    if (error instanceof SyntaxError) {
      const position = /at position \d+(?: \(line \d+ column \d+\))?/.exec(message)?.[0]
      return {
        kind: 'unknown',
        file,
        message: position ? `Invalid JSON configuration ${position}.` : 'Invalid JSON configuration.',
      }
    }
    return { kind: 'unknown', file, message: 'Invalid JSON configuration. ' + message }
  }
}

function bestFailure(first: InputFailure, next: InputFailure): InputFailure {
  // Keep the most specific mismatch for a tagged or otherwise structured union.
  return next.path.length > first.path.length ? next : first
}

export function checkedConfiguration(
  input: ConfigurationFile,
  node: ts.CallExpression,
  checker: ts.TypeChecker,
  evaluator: Evaluator,
): Value {
  function check(type: ts.Type, value: JsonValue, path: Path): InputFailure | undefined {
    evaluator.consume(node)
    const flags = type.flags
    const expected = (): InputFailure => ({
      path,
      message: `Configuration value does not match ${checker.typeToString(type)}.`,
    })
    const unsupported = (): InputFailure => ({
      path,
      message: `Cannot check configuration type ${checker.typeToString(type)} as a JSON shape.`,
    })
    if (type.isUnion()) {
      let failure: InputFailure | undefined
      for (const part of type.types) {
        const result = check(part, value, path)
        if (!result) return
        failure = failure === undefined ? result : bestFailure(failure, result)
      }
      return failure ?? expected()
    }
    if (type.isIntersection()) {
      for (const part of type.types) {
        const result = check(part, value, path)
        if (result) return result
      }
      return
    }
    if (flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown | ts.TypeFlags.TypeParameter)) {
      return unsupported()
    }
    if (flags & ts.TypeFlags.Null) return value === null ? undefined : expected()
    if (flags & ts.TypeFlags.String) return typeof value === 'string' ? undefined : expected()
    if (flags & ts.TypeFlags.Number) return typeof value === 'number' ? undefined : expected()
    if (flags & ts.TypeFlags.Boolean) return typeof value === 'boolean' ? undefined : expected()
    if (flags & ts.TypeFlags.BooleanLiteral) {
      return (checker.typeToString(type) === 'true') === value ? undefined : expected()
    }
    if (type.isLiteral()) return Object.is(type.value, value) ? undefined : expected()
    if (flags & (ts.TypeFlags.Undefined | ts.TypeFlags.Never)) return expected()
    if (!(flags & ts.TypeFlags.Object)) return unsupported()
    const symbol = type.getSymbol()
    if (symbol && (symbol.flags & ts.SymbolFlags.Class) !== 0) return unsupported()

    if (checker.isTupleType(type)) {
      if (!Array.isArray(value)) return expected()
      const tuple = type as ts.TupleTypeReference
      if (tuple.target.combinedFlags & ts.ElementFlags.Variable) return unsupported()
      const parts = checker.getTypeArguments(tuple)
      if (value.length < tuple.target.minLength || value.length > parts.length) return expected()
      for (const [index, item] of value.entries()) {
        const result = check(parts[index], item, [...path, index])
        if (result) return result
      }
      return
    }
    if (checker.isArrayType(type)) {
      if (!Array.isArray(value)) return expected()
      const item = checker.getIndexTypeOfType(type, ts.IndexKind.Number)
      if (!item) return unsupported()
      for (const [index, element] of value.entries()) {
        const result = check(item, element, [...path, index])
        if (result) return result
      }
      return
    }
    if (type.getCallSignatures().length || type.getConstructSignatures().length) return unsupported()
    if (value === null || typeof value !== 'object' || Array.isArray(value)) return expected()

    const object = value as Readonly<Record<string, JsonValue>>
    for (const property of checker.getPropertiesOfType(type)) {
      const name = property.getName()
      if (name.startsWith('__@')) return unsupported()
      if (!Object.hasOwn(object, name)) {
        if (property.flags & ts.SymbolFlags.Optional) continue
        return {
          path: [...path, name],
          message: `Configuration is missing required property ${JSON.stringify(name)}.`,
        }
      }
      const result = check(checker.getTypeOfSymbolAtLocation(property, node), object[name], [
        ...path,
        name,
      ])
      if (result) return result
    }
    if (
      checker
        .getIndexInfosOfType(type)
        .some(({ keyType }) => !(keyType.flags & (ts.TypeFlags.String | ts.TypeFlags.Number)))
    )
      return unsupported()
    const digit = checker.getIndexTypeOfType(type, ts.IndexKind.Number)
    const string = checker.getIndexTypeOfType(type, ts.IndexKind.String)
    if (digit !== undefined || string !== undefined) {
      for (const [key, item] of Object.entries(object)) {
        const numeric = digit !== undefined && String(Number(key)) === key
        const entry = numeric ? digit : string
        if (entry !== undefined) {
          const result = check(entry, item, [...path, key])
          if (result) return result
        }
      }
    }
    return
  }

  const type = checker.getTypeAtLocation(node)
  const failure = check(type, input.value, ['config'])
  if (failure) throw new ConfigurationUnknown(node, failure.path, failure.message)
  // JSON is copied into frozen arrays and null-prototype records before evaluation.
  return input.value as Value
}
