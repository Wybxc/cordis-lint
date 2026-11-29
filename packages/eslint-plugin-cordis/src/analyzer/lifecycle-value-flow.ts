import ts from 'typescript'
import type { NativeProvenance } from './native-provenance.js'

type Projection = { readonly base: ts.Expression; readonly key: string }

/** Resolve value references including the value side of a shorthand field. */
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

export function immutableDeclaration(node: ts.Node | undefined): node is ts.VariableDeclaration {
  return (
    !!node &&
    ts.isVariableDeclaration(node) &&
    ts.isVariableDeclarationList(node.parent) &&
    (node.parent.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const
  )
}

export function immutableBindingDeclaration(
  declaration: ts.Declaration,
): ts.VariableDeclaration | undefined {
  let node: ts.Node = declaration
  while (ts.isBindingElement(node)) node = node.parent.parent
  if (immutableDeclaration(node)) return node
}

/** TypeScript classifies the runtime base of a class as a type node. */
export function runtimeClassBase(node: ts.Node): ts.Expression | undefined {
  if (
    ts.isExpressionWithTypeArguments(node) &&
    ts.isHeritageClause(node.parent) &&
    node.parent.token === ts.SyntaxKind.ExtendsKeyword &&
    ts.isClassLike(node.parent.parent)
  ) {
    return node.expression
  }
}
