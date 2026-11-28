export type JsonValue = null | boolean | number | string | readonly JsonValue[] | JsonObject
export interface JsonObject {
  readonly [key: string]: JsonValue
}

export type Instruction =
  | { readonly op: 'provide'; readonly key: string; readonly initial?: JsonObject }
  | {
      readonly op: 'put'
      readonly key: string
      readonly slot: string
      readonly value: JsonValue
      readonly priority?: number
    }
  | { readonly op: 'spawn'; readonly component: string }
  | { readonly op: 'fail' }
