import ts from 'typescript'
import type { NativeProvenance } from './native-provenance.js'

export function unwrap(input: ts.Expression): ts.Expression {
  let value = input
  while (
    ts.isParenthesizedExpression(value) ||
    ts.isSatisfiesExpression(value) ||
    ts.isAsExpression(value) ||
    ts.isTypeAssertionExpression(value) ||
    ts.isNonNullExpression(value)
  )
    value = value.expression
  return value
}

export function literalTruth(expression: ts.Expression): boolean | undefined {
  const value = unwrap(expression)
  if (value.kind === ts.SyntaxKind.TrueKeyword) return true
  if (value.kind === ts.SyntaxKind.FalseKeyword || value.kind === ts.SyntaxKind.NullKeyword) {
    return false
  }
  if (ts.isStringLiteralLike(value)) return value.text !== ''
  if (ts.isNumericLiteral(value)) {
    const number = Number(value.text)
    return Number.isNaN(number) ? undefined : number !== 0
  }
  if (ts.isPrefixUnaryExpression(value) && value.operator === ts.SyntaxKind.ExclamationToken) {
    const operand = literalTruth(value.operand)
    if (operand !== undefined) return !operand
  }
}

/** Reject writes to the tracked bindings and dynamic lexical access in a bounded region. */
export function bindingsAreStable(
  region: ts.Node,
  symbols: ReadonlySet<ts.Symbol>,
  provenance: NativeProvenance,
  ordinary?: ts.FunctionExpression,
): boolean {
  const name = ordinary?.name
  const self = name && provenance.symbol(name)
  if (name && !self) return false
  function writes(node: ts.Node): boolean {
    if (ts.isIdentifier(node) && symbols.has(provenance.symbol(node)!)) return true
    if (ts.isShorthandPropertyAssignment(node)) {
      const symbol = provenance.checker.getShorthandAssignmentValueSymbol(node)
      if (symbol && symbols.has(symbol)) return true
    }
    return ts.forEachChild(node, (child) => (writes(child) ? true : undefined)) === true
  }
  let budget = 32768
  function visit(node: ts.Node): true | undefined {
    if (--budget < 0) return true
    if (ts.isTypeNode(node)) {
      return ts.isExpressionWithTypeArguments(node) ? visit(node.expression) : undefined
    }
    if (ordinary) {
      if (node.kind === ts.SyntaxKind.ThisKeyword || ts.isMetaProperty(node)) return true
      if (
        self &&
        ((ts.isIdentifier(node) && node !== name && provenance.symbol(node) === self) ||
          (ts.isShorthandPropertyAssignment(node) &&
            provenance.checker.getShorthandAssignmentValueSymbol(node) === self))
      ) {
        return true
      }
    }
    if (
      ts.isWithStatement(node) ||
      (ts.isIdentifier(node) && (node.text === 'eval' || node.text === 'arguments'))
    ) {
      return true
    }
    if (
      ts.isBinaryExpression(node) &&
      node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
      node.operatorToken.kind <= ts.SyntaxKind.LastAssignment &&
      writes(node.left)
    )
      return true
    if ((ts.isForInStatement(node) || ts.isForOfStatement(node)) && writes(node.initializer))
      return true
    if (
      (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
      (node.operator === ts.SyntaxKind.PlusPlusToken ||
        node.operator === ts.SyntaxKind.MinusMinusToken) &&
      writes(node.operand)
    )
      return true
    return ts.forEachChild(node, visit)
  }
  return !visit(region)
}

export function immediateNodes(root: ts.Node, visit: (node: ts.Node) => void): void {
  function computedName(node: ts.NamedDeclaration): void {
    if (node.name && ts.isComputedPropertyName(node.name)) walk(node.name.expression)
  }

  function walkDecorators(node: ts.Node): void {
    if (ts.canHaveDecorators(node)) {
      for (const decorator of ts.getDecorators(node) ?? []) walk(decorator)
    }
  }

  function walkClass(node: ts.ClassLikeDeclaration): void {
    if (ts.getModifiers(node)?.some(({ kind }) => kind === ts.SyntaxKind.DeclareKeyword)) return
    walkDecorators(node)
    for (const clause of node.heritageClauses ?? []) {
      if (clause.token === ts.SyntaxKind.ExtendsKeyword) {
        for (const base of clause.types) walk(base.expression)
      }
    }
    const members = node.members.filter(
      (member) =>
        !ts.canHaveModifiers(member) ||
        !ts
          .getModifiers(member)
          ?.some(
            ({ kind }) =>
              kind === ts.SyntaxKind.DeclareKeyword || kind === ts.SyntaxKind.AbstractKeyword,
          ),
    )
    // Computed names are evaluated with the class, even when the member is an instance method.
    for (const member of members) {
      walkDecorators(member)
      computedName(member)
    }
    for (const member of members) {
      if (ts.isClassStaticBlockDeclaration(member)) walk(member.body)
      else if (
        ts.isPropertyDeclaration(member) &&
        member.initializer &&
        ts.getModifiers(member)?.some(({ kind }) => kind === ts.SyntaxKind.StaticKeyword)
      ) {
        walk(member.initializer)
      }
    }
  }

  function walk(node: ts.Node): void {
    if (ts.isClassLike(node)) {
      walkClass(node)
      return
    }
    if (ts.isFunctionLike(node)) {
      if (
        ts.isMethodDeclaration(node) ||
        ts.isGetAccessorDeclaration(node) ||
        ts.isSetAccessorDeclaration(node)
      ) {
        computedName(node)
      }
      return
    }
    visit(node)
    if (ts.isBlock(node)) {
      for (const statement of node.statements) {
        walk(statement)
        if (ts.isReturnStatement(statement) || ts.isThrowStatement(statement)) break
      }
      return
    }
    if (ts.isIfStatement(node) || ts.isConditionalExpression(node)) {
      const condition = ts.isIfStatement(node) ? node.expression : node.condition
      const whenTrue = ts.isIfStatement(node) ? node.thenStatement : node.whenTrue
      const whenFalse = ts.isIfStatement(node) ? node.elseStatement : node.whenFalse
      walk(condition)
      const value = literalTruth(condition)
      if (value !== false) walk(whenTrue)
      if (value !== true && whenFalse) walk(whenFalse)
      return
    }
    if (ts.isBinaryExpression(node)) {
      const operator = node.operatorToken.kind
      const truth = literalTruth(node.left)
      const skip =
        (operator === ts.SyntaxKind.AmpersandAmpersandToken && truth === false) ||
        (operator === ts.SyntaxKind.BarBarToken && truth === true) ||
        (operator === ts.SyntaxKind.QuestionQuestionToken &&
          truth !== undefined &&
          unwrap(node.left).kind !== ts.SyntaxKind.NullKeyword)
      if (skip) {
        walk(node.left)
        return
      }
    }
    if (ts.isWhileStatement(node) && literalTruth(node.expression) === false) {
      walk(node.expression)
      return
    }
    if (ts.isForStatement(node) && node.condition && literalTruth(node.condition) === false) {
      if (node.initializer) walk(node.initializer)
      walk(node.condition)
      return
    }
    ts.forEachChild(node, walk)
  }
  walk(root)
}
