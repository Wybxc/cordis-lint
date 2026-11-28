export type JsonValue = null | boolean | number | string | readonly JsonValue[] | JsonObject
export interface JsonObject {
  readonly [key: string]: JsonValue
}

interface Contribution {
  readonly key: string
  readonly slot: string
  readonly value: JsonValue
  readonly priority?: number
}

export type Instruction =
  | { readonly op: 'provide'; readonly key: string; readonly initial?: JsonObject }
  | (Contribution & { readonly op: 'put' })
  | (Contribution & { readonly op: 'acquire'; readonly driver: string })
  | { readonly op: 'spawn'; readonly component: string }
  | { readonly op: 'fail' }

export type PreparedReadAnswer =
  { readonly kind: 'value'; readonly value: JsonValue } | { readonly kind: 'refused' }

export type DeclarationInstruction =
  | Instruction
  | { readonly op: 'read'; readonly request: string; readonly as: string }
  | (Omit<Contribution, 'value'> & { readonly op: 'put-read'; readonly from: string })

export interface PreparedReadInspection {
  readonly component: string
  readonly request: string
  readonly binding: string
  readonly outcome: PreparedReadAnswer['kind']
  readonly path: readonly (string | number)[]
}

export interface ResourceAcquisitionSite {
  readonly component: string
  readonly driver: string
  readonly path: readonly (string | number)[]
}
