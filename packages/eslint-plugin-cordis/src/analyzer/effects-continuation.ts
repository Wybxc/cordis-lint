import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import type { NativeProvenance } from './native-provenance.js'

interface Occurrence {
  readonly node: ts.Identifier
  readonly symbol: ts.Symbol
  readonly repeated: boolean
}

function immutableAlias(
  expression: ts.Expression,
  provenance: NativeProvenance,
): ts.Symbol | undefined {
  const declaration = expression.parent
  if (
    ts.isVariableDeclaration(declaration) &&
    declaration.initializer === expression &&
    ts.isIdentifier(declaration.name) &&
    ts.isVariableDeclarationList(declaration.parent) &&
    (declaration.parent.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const
  ) {
    const symbol = provenance.symbol(declaration.name)
    if (symbol?.valueDeclaration === declaration) return symbol
  }
}

function lexicalUse(identifier: ts.Identifier, unwrap: (node: ts.Expression) => ts.Expression) {
  let expression: ts.Expression = identifier
  while (ts.isExpression(expression.parent) && unwrap(expression.parent) === identifier) {
    expression = expression.parent
  }
  return expression
}

/** Bound direct uses of this callback's Next, including aliases. Business work stays opaque. */
export function orderedContinuationBound(
  callback: Callback,
  provenance: NativeProvenance,
  unwrap: (node: ts.Expression) => ts.Expression,
): 0 | 1 | undefined {
  // Arrows have no arguments object carrying the continuation independently of its parameter.
  if (
    !ts.isArrowFunction(callback) ||
    callback.parameters.some(
      ({ name, initializer, dotDotDotToken }) =>
        !ts.isIdentifier(name) || initializer !== undefined || dotDotDotToken !== undefined,
    )
  ) {
    return
  }
  const parameter = callback.parameters[1]
  const next = parameter && provenance.symbol(parameter.name)
  if (parameter && !next) return

  const uses: Occurrence[] = []
  const aliases = new Map<ts.Symbol, ts.Symbol[]>()
  const aliasReads = new Set<ts.Identifier>()
  const pending: { node: ts.Node; repeated: boolean }[] = [{ node: callback.body, repeated: false }]
  let visited = 0
  while (pending.length) {
    const { node, repeated } = pending.pop()!
    if (++visited > 4096) return
    if (ts.isTypeNode(node)) continue
    if (
      ts.isWithStatement(node) ||
      ts.isJsxElement(node) ||
      ts.isJsxSelfClosingElement(node) ||
      ts.isJsxFragment(node)
    ) {
      return
    }
    if (ts.isIdentifier(node)) {
      // A direct evaluator can bypass lexical occurrences of the continuation.
      if (node.text === 'eval') return
      const parent = node.parent
      if (ts.isVariableDeclaration(parent) && node === parent.name) continue
      const symbol =
        ts.isShorthandPropertyAssignment(parent) && node === parent.name
          ? provenance.checker.getShorthandAssignmentValueSymbol(parent)
          : provenance.symbol(node)
      if (symbol) {
        uses.push({ node, symbol, repeated })
        if (!repeated) {
          const alias = immutableAlias(lexicalUse(node, unwrap), provenance)
          if (alias) {
            const children = aliases.get(symbol)
            if (children) children.push(alias)
            else aliases.set(symbol, [alias])
            aliasReads.add(node)
          }
        }
      }
    }
    const deferred =
      repeated ||
      ts.isIterationStatement(node, false) ||
      ts.isFunctionLike(node) ||
      ts.isClassLike(node)
    ts.forEachChild(node, (child) => {
      pending.push({ node: child, repeated: deferred })
    })
  }

  if (!next) return 0
  const authority = new Set([next])
  const queue = [next]
  for (let index = 0; index < queue.length; index++) {
    for (const alias of aliases.get(queue[index]!) ?? []) {
      if (authority.has(alias)) continue
      authority.add(alias)
      queue.push(alias)
    }
  }
  let called = false
  for (const { node, symbol, repeated } of uses) {
    if (!authority.has(symbol) || aliasReads.has(node)) continue
    const expression = lexicalUse(node, unwrap)
    const call = expression.parent
    if (repeated || called || !ts.isCallExpression(call) || call.expression !== expression) return
    called = true
  }
  return called ? 1 : 0
}
