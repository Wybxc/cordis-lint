import ts from 'typescript'
import { literalTruth, unwrap } from './effects-reachability.js'
import {
  immutableDeclaration,
  runtimeClassBase,
  staticMember,
  valueSymbol,
} from './lifecycle-value-flow.js'
import type { NativeProvenance } from './native-provenance.js'

type Field = { readonly key: string; readonly input: ts.Expression }
type Binding = { readonly key: string; readonly name: ts.Identifier }

interface RecordShape {
  readonly literal: ts.ObjectLiteralExpression
  readonly fields: readonly Field[]
  readonly children: ReadonlyMap<string, RecordShape | undefined>
}

type Alias = { readonly name: ts.Identifier; readonly record: RecordShape }

export type PlainRecord<Value> = {
  readonly kind: 'record'
  readonly fields: ReadonlyMap<string, Value>
}

export type LocalValue<Leaf> = Leaf | LocalRecord<Leaf>
interface LocalRecord<Leaf> extends PlainRecord<LocalValue<Leaf>> {}

export function simpleBindings(pattern: ts.BindingName): readonly Binding[] | undefined {
  if (!ts.isObjectBindingPattern(pattern)) return
  const result: Binding[] = []
  for (const item of pattern.elements) {
    const property = item.propertyName ?? item.name
    if (
      item.dotDotDotToken ||
      item.initializer ||
      !ts.isIdentifier(item.name) ||
      !(ts.isIdentifier(property) || ts.isStringLiteral(property))
    ) {
      return
    }
    result.push({ key: property.text, name: item.name })
  }
  return result
}

/** Project a supported binding pattern before any aliases are installed. */
export function ownFieldBindings<Value>(
  name: ts.BindingName,
  record: PlainRecord<Value>,
): readonly { readonly name: ts.Identifier; readonly value: Value }[] | undefined {
  const pattern = simpleBindings(name)
  if (!pattern) return
  const bindings = []
  for (const part of pattern) {
    const value = record.fields.get(part.key)
    if (value === undefined) return
    bindings.push({ name: part.name, value })
  }
  return bindings
}

/** Install fresh local bindings together after the complete pattern is checked. */
export function bindLocalValues<Value>(
  environment: Map<ts.Symbol, Value>,
  name: ts.BindingName,
  value: Value,
  asRecord: (value: Value) => PlainRecord<Value> | undefined,
  provenance: NativeProvenance,
  accepts?: (symbol: ts.Symbol, value: Value) => boolean,
): boolean {
  const record = asRecord(value)
  const values = ts.isIdentifier(name) ? [{ name, value }] : record && ownFieldBindings(name, record)
  if (!values) return false
  const pending = new Map<ts.Symbol, Value>()
  for (const binding of values) {
    const symbol = valueSymbol(binding.name, provenance)
    if (
      !symbol ||
      symbol.declarations?.length !== 1 ||
      symbol.valueDeclaration !== binding.name.parent ||
      environment.has(symbol) ||
      pending.has(symbol) ||
      accepts?.(symbol, binding.value) === false
    )
      return false
    pending.set(symbol, binding.value)
  }
  for (const [symbol, value] of pending) environment.set(symbol, value)
  return true
}

interface OwnPath<Value> {
  readonly root: (node: ts.Expression, depth: number) => Value | undefined
  readonly fields: (value: Value) => ReadonlyMap<string, Value> | undefined
  readonly unwrap?: (input: ts.Expression) => ts.Expression
  readonly enter?: () => boolean
  readonly limit?: number
}

/** Read a static chain through already checked own-data values. */
export function readOwnPath<Value>(
  input: ts.Expression,
  semantics: OwnPath<Value>,
  depth = 0,
): Value | undefined {
  if (depth > (semantics.limit ?? 16) || semantics.enter?.() === false) return
  const node = (semantics.unwrap ?? unwrap)(input)
  const access = staticMember(node)
  if (!access) return semantics.root(node, depth)
  const receiver = readOwnPath(access.base, semantics, depth + 1)
  if (receiver !== undefined) return semantics.fields(receiver)?.get(access.key)
}

export function localValueReader<Leaf>(
  records: PlainRecordSyntax,
  bindings: ReadonlyMap<ts.Symbol, LocalValue<Leaf>>,
  syntax: {
    readonly literal: Leaf
    readonly asRecord: (value: LocalValue<Leaf>) => LocalRecord<Leaf> | undefined
    readonly enter: () => boolean
    readonly onRead?: (node: ts.Identifier) => void
    readonly interpret?: (
      node: ts.Expression,
      readOperand: (input: ts.Expression) => LocalValue<Leaf> | undefined,
    ) => Leaf | undefined
  },
): (input: ts.Expression) => LocalValue<Leaf> | undefined {
  const path = {
    enter: syntax.enter,
    fields: (value: LocalValue<Leaf>) => syntax.asRecord(value)?.fields,
    root: (node: ts.Expression, depth: number): LocalValue<Leaf> | undefined => {
      if (literalTruth(node) !== undefined) return syntax.literal
      if (ts.isIdentifier(node)) {
        const symbol = valueSymbol(node, records.provenance)
        const value = symbol && bindings.get(symbol)
        if (value !== undefined) syntax.onRead?.(node)
        return value
      }
      if (ts.isObjectLiteralExpression(node)) {
        return records.value(node, (field) => readOwnPath(field, path, depth + 1))
      }
      return syntax.interpret?.(node, (input) => readOwnPath(input, path, depth + 1))
    },
  }
  return (input) => readOwnPath(input, path)
}

function outerExpression(node: ts.Expression): ts.Expression {
  const inner = unwrap(node)
  while (node.parent && ts.isExpression(node.parent) && unwrap(node.parent) === inner)
    node = node.parent
  return node
}

function constDeclaration(node: ts.Expression): ts.VariableDeclaration | undefined {
  const parent = node.parent
  if (immutableDeclaration(parent) && parent.initializer === node) {
    return parent
  }
}

function mayWrite(node: ts.Node, region?: ts.Node): boolean {
  for (let current = node; current.parent && current !== region; current = current.parent) {
    const parent = current.parent
    if (
      (ts.isBinaryExpression(parent) &&
        parent.left === current &&
        parent.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
        parent.operatorToken.kind <= ts.SyntaxKind.LastAssignment) ||
      ts.isDeleteExpression(parent) ||
      ((ts.isForOfStatement(parent) || ts.isForInStatement(parent)) &&
        parent.initializer === current) ||
      ((ts.isPrefixUnaryExpression(parent) || ts.isPostfixUnaryExpression(parent)) &&
        (parent.operator === ts.SyntaxKind.PlusPlusToken ||
          parent.operator === ts.SyntaxKind.MinusMinusToken))
    ) {
      return true
    }
  }
  return false
}

function literalTreeRoot(literal: ts.ObjectLiteralExpression): ts.ObjectLiteralExpression | undefined {
  let root = literal
  for (let depth = 0; depth <= 128; depth++) {
    const value = outerExpression(root)
    const parent = value.parent
    if (
      !parent ||
      !ts.isPropertyAssignment(parent) ||
      parent.initializer !== value ||
      !ts.isObjectLiteralExpression(parent.parent)
    ) {
      return root
    }
    root = parent.parent
  }
}

/**
 * Checks own fields of fresh inline records and follows their nested data aliases.
 * A consumer must establish leaf values and their behavior when called as members.
 */
export class PlainRecordSyntax {
  readonly #cache = new WeakMap<ts.ObjectLiteralExpression, readonly Field[] | null>()
  readonly #references = new WeakMap<ts.Node, Map<ts.Symbol, ts.Identifier[]> | null>()
  #budget = 32768

  constructor(readonly provenance: NativeProvenance) {}

  fields(literal: ts.ObjectLiteralExpression): readonly Field[] | undefined {
    if (this.#cache.has(literal)) return this.#cache.get(literal) ?? undefined
    const root = literalTreeRoot(literal)
    const records: RecordShape[] = []
    const tree = root && this.#shape(root, records, 0)
    if (!tree || !this.#confined(tree)) {
      this.#cache.set(literal, null)
      return
    }
    for (const record of records) this.#cache.set(record.literal, record.fields)
    return this.#cache.get(literal) ?? undefined
  }

  value<Value>(
    literal: ts.ObjectLiteralExpression,
    read: (expression: ts.Expression) => Value | undefined,
  ): PlainRecord<Value> | undefined {
    const properties = this.fields(literal)
    if (!properties) return
    const fields = new Map<string, Value>()
    for (const { key, input } of properties) {
      const value = read(input)
      if (value === undefined) return
      fields.set(key, value)
    }
    return { kind: 'record', fields }
  }

  #shape(
    literal: ts.ObjectLiteralExpression,
    records: RecordShape[],
    depth: number,
  ): RecordShape | undefined {
    if (depth > 128) return
    const fields: Field[] = []
    const children = new Map<string, RecordShape | undefined>()
    for (const item of literal.properties) {
      if (--this.#budget < 0) return
      if (
        !(ts.isPropertyAssignment(item) || ts.isShorthandPropertyAssignment(item)) ||
        !(ts.isIdentifier(item.name) || ts.isStringLiteral(item.name))
      )
        return
      const key = item.name.text
      if (key === '__proto__' || children.has(key)) return
      if (ts.isShorthandPropertyAssignment(item) && item.objectAssignmentInitializer) return
      const input = ts.isPropertyAssignment(item) ? item.initializer : item.name
      const value = unwrap(input)
      const child = ts.isObjectLiteralExpression(value)
        ? this.#shape(value, records, depth + 1)
        : undefined
      if (ts.isObjectLiteralExpression(value) && !child) return
      fields.push({ key, input })
      children.set(key, child)
    }
    const record = { literal, fields, children }
    records.push(record)
    return record
  }

  #usage(reference: ts.Expression, record: RecordShape, pending: Alias[], region?: ts.Node): boolean {
    let expression = outerExpression(reference)
    for (;;) {
      if (--this.#budget < 0) return false
      const parent = expression.parent
      const access = parent && ts.isExpression(parent) && staticMember(parent)
      if (!access || access.base !== expression) break
      if (!record.children.has(access.key) || mayWrite(parent, region)) return false
      const child = record.children.get(access.key)
      if (!child) return true
      record = child
      expression = outerExpression(parent as ts.Expression)
    }
    const destination = constDeclaration(expression)
    if (!destination) return false
    if (ts.isIdentifier(destination.name)) {
      pending.push({ name: destination.name, record })
      return true
    }
    const bindings = simpleBindings(destination.name)
    if (!bindings?.every(({ key }) => record.children.has(key))) return false
    for (const { key, name } of bindings) {
      const child = record.children.get(key)
      if (child) pending.push({ name, record: child })
    }
    return true
  }

  #confined(root: RecordShape): boolean {
    let region: ts.Node | undefined = root.literal.parent
    while (region && !ts.isFunctionLike(region)) region = region.parent
    const pending: Alias[] = []
    if (!this.#usage(root.literal, root, pending, region)) return false
    if (!pending.length) return true
    const references = region && this.#referencesIn(region)
    if (!references) return false

    // Every alias of a record must itself be confined. Field reads and
    // destructuring that produce a nested record introduce aliases of that child.
    const inspected = new Map<ts.Symbol, RecordShape>()
    for (const { name, record } of pending) {
      if (--this.#budget < 0) return false
      const symbol = valueSymbol(name, this.provenance)
      if (!symbol || symbol.declarations?.length !== 1 || symbol.valueDeclaration !== name.parent)
        return false
      const prior = inspected.get(symbol)
      if (prior) {
        if (prior !== record) return false
        continue
      }
      inspected.set(symbol, record)
      for (const reference of references.get(symbol) ?? []) {
        if (reference !== name && !this.#usage(reference, record, pending, region)) return false
      }
    }
    return true
  }

  #referencesIn(region: ts.Node): Map<ts.Symbol, ts.Identifier[]> | undefined {
    if (this.#references.has(region)) return this.#references.get(region) ?? undefined
    const references = new Map<ts.Symbol, ts.Identifier[]>()
    const index = (node: ts.Node, depth: number): boolean => {
      if (--this.#budget < 0 || depth > 128 || ts.isWithStatement(node)) return false
      if (ts.isTypeNode(node)) {
        const base = runtimeClassBase(node)
        return !base || index(base, depth + 1)
      }
      if (ts.isIdentifier(node)) {
        if (node.text === 'eval' || node.text === 'arguments') return false
        const symbol = valueSymbol(node, this.provenance)
        if (symbol) {
          const uses = references.get(symbol)
          if (uses) uses.push(node)
          else references.set(symbol, [node])
        }
      }
      return ts.forEachChild(node, (child) => (!index(child, depth + 1) ? true : undefined)) !== true
    }
    if (!index(region, 0)) {
      this.#references.set(region, null)
      return
    }
    this.#references.set(region, references)
    return references
  }
}
