import { Admission } from '../model/admission/validate.js'
import type { JsonObject, JsonValue } from '../model/program.js'

export function normalizeJson(data: unknown): JsonValue {
  const admission = new Admission()
  const value = admission.json(data, [])
  const problem = admission.diagnostics[0]
  if (problem || value === undefined) {
    throw new TypeError(problem?.message ?? 'Expected a finite JSON value.')
  }
  return value
}

/** Encodes normalized data without invoking object or array serialization hooks. */
export function canonicalJson(value: JsonValue): string {
  const parts: string[] = []
  function write(current: JsonValue): void {
    if (current === null || typeof current !== 'object') {
      parts.push(JSON.stringify(current))
    } else if (Array.isArray(current)) {
      parts.push('[')
      for (let index = 0; index < current.length; index++) {
        if (index > 0) parts.push(',')
        write(current[index])
      }
      parts.push(']')
    } else {
      const record = current as JsonObject
      parts.push('{')
      let separator = ''
      for (const key of Object.keys(record)) {
        parts.push(separator, JSON.stringify(key), ':')
        write(record[key])
        separator = ','
      }
      parts.push('}')
    }
  }
  write(value)
  return parts.join('')
}
