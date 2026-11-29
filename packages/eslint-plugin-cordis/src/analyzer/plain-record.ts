import ts from 'typescript'
import { unwrap } from './effects-reachability.js'
import {
  immutableDeclaration,
  runtimeClassBase,
  staticMember,
  valueSymbol,
} from './lifecycle-value-flow.js'
import type { NativeProvenance } from './native-provenance.js'

type Field = { readonly key: string; readonly input: ts.Expression }
type Binding = { readonly key: string; readonly name: ts.Identifier }

export type PlainRecord<Value> = {
  readonly kind: 'record'
  readonly fields: ReadonlyMap<string, Value>
}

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

function outerExpression(node: ts.Expression): ts.Expression {
  const inner = unwrap(node)
  while (ts.isExpression(node.parent) && unwrap(node.parent) === inner) node = node.parent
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

function projectedOnly(
  reference: ts.Expression,
  fields: ReadonlySet<string>,
  region?: ts.Node,
): boolean {
  const expression = outerExpression(reference)
  const access = ts.isExpression(expression.parent) && staticMember(expression.parent)
  if (access && access.base === expression && fields.has(access.key)) {
    return !mayWrite(expression.parent, region)
  }
  const destination = constDeclaration(expression)
  return !!destination && simpleBindings(destination.name)?.every(({ key }) => fields.has(key)) === true
}

/**
 * Establishes that a fresh object identity stays local and that all uses read
 * its declared own data fields. Type annotations confer no immutability.
 */
export class PlainRecordSyntax {
  readonly #cache = new WeakMap<ts.ObjectLiteralExpression, readonly Field[] | null>()
  readonly #references = new WeakMap<ts.Node, Map<ts.Symbol, ts.Identifier[]> | null>()
  #budget = 32768

  constructor(readonly provenance: NativeProvenance) {}

  fields(literal: ts.ObjectLiteralExpression): readonly Field[] | undefined {
    if (this.#cache.has(literal)) return this.#cache.get(literal) ?? undefined
    const result = this.#inspect(literal)
    this.#cache.set(literal, result ?? null)
    return result
  }

  #inspect(literal: ts.ObjectLiteralExpression): readonly Field[] | undefined {
    const result: Field[] = []
    const keys = new Set<string>()
    for (const item of literal.properties) {
      if (--this.#budget < 0) return
      if (
        !(ts.isPropertyAssignment(item) || ts.isShorthandPropertyAssignment(item)) ||
        !(ts.isIdentifier(item.name) || ts.isStringLiteral(item.name))
      ) {
        return
      }
      const key = item.name.text
      if (key === '__proto__' || keys.has(key)) return
      keys.add(key)
      if (ts.isShorthandPropertyAssignment(item) && item.objectAssignmentInitializer) return
      result.push({ key, input: ts.isPropertyAssignment(item) ? item.initializer : item.name })
    }
    const reference = outerExpression(literal)
    const declaration = constDeclaration(reference)
    if (!declaration || !ts.isIdentifier(declaration.name)) {
      return projectedOnly(reference, keys) ? result : undefined
    }
    let region: ts.Node | undefined = declaration.parent
    while (region && !ts.isFunctionLike(region)) region = region.parent
    if (!region) return
    const references = this.#referencesIn(region)
    if (!references) return

    // A const alias preserves the record's identity. Every reachable alias
    // must itself be confined to own-field reads or simple destructuring.
    const pending: ts.VariableDeclaration[] = [declaration]
    const inspected = new Set<ts.VariableDeclaration>()
    for (const alias of pending) {
      if (inspected.has(alias)) continue
      inspected.add(alias)
      if (!ts.isIdentifier(alias.name)) return
      const binding = valueSymbol(alias.name, this.provenance)
      if (!binding || binding.valueDeclaration !== alias) return
      for (const reference of references.get(binding) ?? []) {
        if (--this.#budget < 0) return
        if (reference === alias.name || projectedOnly(reference, keys, region)) continue
        const destination = constDeclaration(outerExpression(reference))
        if (!destination || !ts.isIdentifier(destination.name)) return
        pending.push(destination)
      }
    }
    return result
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
