import ts from 'typescript'
import { unwrap } from './effects-reachability.js'
import type { NativeProvenance } from './native-provenance.js'

type Field = { readonly key: string; readonly input: ts.Expression }
type Projection = { readonly base: ts.Expression; readonly key: string }
type Binding = { readonly key: string; readonly name: ts.Identifier }

export type PlainRecord<Value> = {
  readonly kind: 'record'
  readonly fields: ReadonlyMap<string, Value>
}

export function valueSymbol(node: ts.Identifier, provenance: NativeProvenance) {
  const parent = node.parent
  return ts.isShorthandPropertyAssignment(parent) && parent.name === node
    ? provenance.checker.getShorthandAssignmentValueSymbol(parent)
    : provenance.symbol(node)
}

export function staticMember(node: ts.Expression): Projection | undefined {
  if (ts.isOptionalChain(node)) return
  if (ts.isPropertyAccessExpression(node) && ts.isIdentifier(node.name)) {
    return { base: node.expression, key: node.name.text }
  }
  if (ts.isElementAccessExpression(node) && ts.isStringLiteralLike(node.argumentExpression)) {
    return { base: node.expression, key: node.argumentExpression.text }
  }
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
  if (
    ts.isVariableDeclaration(parent) &&
    parent.initializer === node &&
    ts.isVariableDeclarationList(parent.parent) &&
    (parent.parent.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const
  ) {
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
    const name = declaration.name
    const binding = valueSymbol(name, this.provenance)
    if (!binding) return
    let region: ts.Node | undefined = declaration.parent
    while (region && !ts.isFunctionLike(region)) region = region.parent
    if (!region) return

    const unsafe = (node: ts.Node, depth: number): boolean => {
      if (--this.#budget < 0 || depth > 128) return true
      if (ts.isTypeNode(node)) {
        return ts.isExpressionWithTypeArguments(node) && unsafe(node.expression, depth + 1)
      }
      if (ts.isWithStatement(node)) return true
      if (ts.isIdentifier(node)) {
        if (node.text === 'eval' || node.text === 'arguments') return true
        if (node !== name && valueSymbol(node, this.provenance) === binding) {
          return !projectedOnly(node, keys, region)
        }
      }
      return ts.forEachChild(node, (child) => (unsafe(child, depth + 1) ? true : undefined)) === true
    }
    return unsafe(region, 0) ? undefined : result
  }
}
