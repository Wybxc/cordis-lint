import { createHash } from 'node:crypto'
import ts from 'typescript'
import type { Primitive } from './effects-primitives.js'

type Locus = { readonly source: number; readonly start: number; readonly end: number }
type Source = { readonly file: string; readonly sha256: string }
type Binding = { readonly slot: number; readonly declaration: Locus }

export type CertificateValue =
  | { readonly kind: 'boolean'; readonly value: boolean }
  | { readonly kind: 'numeric'; readonly bits: string }
  | { readonly kind: 'undefined' | 'opaque' }
  | { readonly kind: 'closure'; readonly closure: number }

type Event = Locus &
  (
    | { readonly kind: 'enter-root'; readonly frame: number; readonly slots: readonly number[] }
    | {
        readonly kind: 'invoke'
        readonly closure: number
        readonly frame: number
        readonly slots: readonly number[]
      }
    | { readonly kind: 'capture'; readonly closure: number; readonly defining: number }
    | {
        readonly kind: 'initialize'
        readonly frame: number
        readonly slot: number
        readonly value: CertificateValue
      }
    | {
        readonly kind: 'read-value'
        readonly frame: number
        readonly slot: number
        readonly defining: number
        readonly value: CertificateValue
      }
    | { readonly kind: 'leave'; readonly frame: number }
    | {
        readonly kind: 'guard'
        readonly frame: number
        readonly test: 'truth' | 'nullish'
        readonly result: boolean
      }
    | {
        readonly kind: 'managed'
        readonly frame: number
        readonly action: 'use' | 'provide' | 'spawn' | 'register'
        readonly reference?: Locus
      }
  )
export type LexicalCertificateEvent = Event

export interface EffectsCertificate {
  readonly profile: 'finite-lexical-callback-v1'
  readonly phase: 'activation' | 'ordered-continuation'
  readonly component: Locus
  readonly callback: Locus
  readonly sources: readonly Source[]
  readonly bindings: readonly Binding[]
  readonly events: readonly Event[]
}

export const opaqueValue: CertificateValue = Object.freeze({ kind: 'opaque' })

export function certificateValue(value: Primitive): CertificateValue {
  if (typeof value === 'boolean') return Object.freeze({ kind: 'boolean', value })
  if (value === undefined) return Object.freeze({ kind: 'undefined' })
  if (typeof value === 'number') {
    const buffer = Buffer.alloc(8)
    buffer.writeDoubleBE(value)
    return Object.freeze({ kind: 'numeric', bits: buffer.toString('hex') })
  }
  return opaqueValue
}

type Frame = {
  readonly id: number
  readonly layout: Set<number>
}
type InternalEvent =
  | Exclude<Event, { kind: 'enter-root' | 'invoke' }>
  | (Locus & {
      readonly kind: 'enter-root' | 'invoke'
      readonly frame: number
      readonly layout: Set<number>
      readonly closure?: number
    })

/** An opt-in sink for decisions already taken by the analyzer. Recording never directs analysis. */
export class EffectCertificateRecorder {
  readonly #sources = new Map<ts.SourceFile, Source & { readonly id: number }>()
  readonly #bindings = new Map<ts.Symbol, Binding>()
  readonly #frames = new Map<object, Frame>()
  readonly #captures = new Map<object, number>()
  readonly #active: Frame[] = []
  readonly #events: InternalEvent[] = []
  #valid = true

  reject(): void {
    this.#valid = false
  }

  #locus(node: ts.Node): Locus {
    const source = node.getSourceFile()
    let entry = this.#sources.get(source)
    if (!entry) {
      entry = Object.freeze({
        id: this.#sources.size,
        file: source.fileName,
        sha256: createHash('sha256').update(source.text).digest('hex'),
      })
      this.#sources.set(source, entry)
    }
    return Object.freeze({ source: entry.id, start: node.getStart(source), end: node.end })
  }

  #push(event: InternalEvent): void {
    if (this.#events.length >= 4096) return this.reject()
    this.#events.push(event)
  }

  #binding(symbol: ts.Symbol): Binding | undefined {
    const found = this.#bindings.get(symbol)
    if (found) return found
    const declaration = symbol.valueDeclaration
    if (
      !declaration ||
      symbol.declarations?.length !== 1 ||
      declaration.getSourceFile().isDeclarationFile
    )
      return
    const name = ts.getNameOfDeclaration(declaration)
    if (!name || !ts.isIdentifier(name)) return
    const entry = Object.freeze({
      slot: this.#bindings.size,
      declaration: this.#locus(name),
    })
    this.#bindings.set(symbol, entry)
    return entry
  }

  enter(token: object, node: ts.Node, invoked?: object): void {
    if (!this.#valid) return
    const active = this.#active.at(-1)
    const closure = invoked && this.#captures.get(invoked)
    if (this.#frames.has(token) || (active ? closure === undefined : this.#frames.size !== 0))
      return this.reject()
    const frame = { id: this.#frames.size, layout: new Set<number>() }
    this.#frames.set(token, frame)
    this.#active.push(frame)
    this.#push({
      kind: active ? 'invoke' : 'enter-root',
      frame: frame.id,
      layout: frame.layout,
      closure,
      ...this.#locus(node),
    })
  }

  capture(value: object, defining: object | undefined, node: ts.Node): void {
    if (!this.#valid) return
    const frame = defining && this.#frames.get(defining)
    if (!frame || frame !== this.#active.at(-1) || this.#captures.has(value)) return this.reject()
    const closure = this.#captures.size
    this.#captures.set(value, closure)
    this.#push({ kind: 'capture', closure, defining: frame.id, ...this.#locus(node) })
  }

  closureValue(value: object): CertificateValue {
    const closure = this.#captures.get(value)
    if (closure === undefined) {
      this.reject()
      return opaqueValue
    }
    return Object.freeze({ kind: 'closure', closure })
  }

  initialize(symbol: ts.Symbol, value: CertificateValue, node: ts.Node): void {
    if (!this.#valid) return
    const active = this.#active.at(-1)
    const binding = this.#binding(symbol)
    if (!active || !binding || active.layout.has(binding.slot)) return this.reject()
    active.layout.add(binding.slot)
    this.#push({
      kind: 'initialize',
      frame: active.id,
      slot: binding.slot,
      value,
      ...this.#locus(node),
    })
  }

  read(symbol: ts.Symbol, owner: object | undefined, value: CertificateValue, node: ts.Node): void {
    if (!this.#valid) return
    const active = this.#active.at(-1)
    const defining = owner && this.#frames.get(owner)
    const binding = this.#bindings.get(symbol)
    if (!active || !defining || !binding || !defining.layout.has(binding.slot)) return this.reject()
    this.#push({
      kind: 'read-value',
      frame: active.id,
      slot: binding.slot,
      defining: defining.id,
      value,
      ...this.#locus(node),
    })
  }

  guard(node: ts.Node, result: boolean | undefined, test: 'truth' | 'nullish' = 'truth'): void {
    if (!this.#valid) return
    const frame = this.#active.at(-1)
    if (!frame || result === undefined) return this.reject()
    this.#push({ kind: 'guard', frame: frame.id, test, result, ...this.#locus(node) })
  }

  managed(node: ts.Node, action: 'use' | 'provide' | 'spawn' | 'register', reference?: ts.Node): void {
    if (!this.#valid) return
    const frame = this.#active.at(-1)
    if (!frame) return this.reject()
    this.#push({
      kind: 'managed',
      frame: frame.id,
      action,
      ...(reference && { reference: this.#locus(reference) }),
      ...this.#locus(node),
    })
  }

  leave(token: object, node: ts.Node): void {
    if (!this.#valid) return
    const frame = this.#frames.get(token)
    if (!frame || this.#active.pop() !== frame) return this.reject()
    this.#push({ kind: 'leave', frame: frame.id, ...this.#locus(node) })
  }

  finish(
    phase: EffectsCertificate['phase'],
    component: ts.CallExpression,
    callback: ts.Node,
  ): EffectsCertificate | undefined {
    if (!this.#valid || this.#active.length || !this.#frames.size) return
    const componentSite = this.#locus(component)
    const callbackSite = this.#locus(callback)
    const events = this.#events.map((event): Event => {
      if (!('layout' in event)) return Object.freeze(event)
      const { layout, closure, ...locus } = event
      const slots = Object.freeze([...layout].sort((a, b) => a - b))
      return event.kind === 'enter-root'
        ? Object.freeze({ ...locus, kind: 'enter-root', slots })
        : Object.freeze({ ...locus, kind: 'invoke', closure: closure!, slots })
    })
    const sources = [...this.#sources.values()].map(({ file, sha256 }) =>
      Object.freeze({ file, sha256 }),
    )
    return Object.freeze({
      profile: 'finite-lexical-callback-v1',
      phase,
      component: componentSite,
      callback: callbackSite,
      sources: Object.freeze(sources),
      bindings: Object.freeze([...this.#bindings.values()]),
      events: Object.freeze(events),
    })
  }
}
