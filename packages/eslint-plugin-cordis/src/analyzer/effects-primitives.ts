import ts from 'typescript'

export type Primitive = string | number | boolean | null | undefined
export type KnownPrimitive = { readonly value: Primitive }

export function literalPrimitive(node: ts.Expression): KnownPrimitive | undefined {
  if (node.kind === ts.SyntaxKind.TrueKeyword) return { value: true }
  if (node.kind === ts.SyntaxKind.FalseKeyword) return { value: false }
  if (node.kind === ts.SyntaxKind.NullKeyword) return { value: null }
  if (ts.isStringLiteralLike(node)) return { value: node.text }
  if (ts.isNumericLiteral(node)) return { value: Number(node.text) }
  if (ts.isPrefixUnaryExpression(node) && ts.isNumericLiteral(node.operand)) {
    const value = Number(node.operand.text)
    if (node.operator === ts.SyntaxKind.MinusToken) return { value: -value }
    if (node.operator === ts.SyntaxKind.PlusToken) return { value }
  }
}

/** Mixed relational conversion and object coercion belong outside the closed comparison. */
export function comparePrimitives(
  operator: ts.SyntaxKind,
  left: Primitive,
  right: Primitive,
): boolean | undefined {
  if (operator === ts.SyntaxKind.EqualsEqualsEqualsToken) return left === right
  if (operator === ts.SyntaxKind.ExclamationEqualsEqualsToken) return left !== right
  if (!(
    (typeof left === 'number' && typeof right === 'number') ||
    (typeof left === 'string' && typeof right === 'string')
  ))
    return
  switch (operator) {
    case ts.SyntaxKind.LessThanToken:
      return left < right
    case ts.SyntaxKind.LessThanEqualsToken:
      return left <= right
    case ts.SyntaxKind.GreaterThanToken:
      return left > right
    case ts.SyntaxKind.GreaterThanEqualsToken:
      return left >= right
  }
}
