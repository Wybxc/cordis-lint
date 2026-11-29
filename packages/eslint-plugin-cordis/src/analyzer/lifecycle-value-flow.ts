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

export function nativeEsm(node: ts.Node): boolean {
  return node.getSourceFile().impliedNodeFormat === ts.ModuleKind.ESNext
}

function ownNamedExport(
  specifier: ts.Expression | undefined,
  name: string,
  checker: ts.TypeChecker,
): ts.Symbol | undefined {
  if (!specifier || !ts.isStringLiteralLike(specifier) || name === 'default') return
  const module = checker.getSymbolAtLocation(specifier)
  const source = module?.valueDeclaration
  if (!module || !source || !ts.isSourceFile(source) || source.isDeclarationFile || !nativeEsm(source))
    return
  const exported = checker.getExportsOfModule(module).find((entry) => entry.name === name)
  // TypeScript resolves star exports to the original declaration. Require
  // an authored named edge in this module before following another step.
  if (exported?.declarations?.some((declaration) => declaration.getSourceFile() === source))
    return exported
}

/** Follow value imports and named re-exports through exact authored ESM edges. */
export function namedValueBinding(
  reference: ts.Identifier,
  checker: ts.TypeChecker,
  seen: Set<ts.Symbol>,
  limit = 64,
): ts.Symbol | undefined {
  let symbol = checker.getSymbolAtLocation(reference)
  while (symbol && (symbol.flags & ts.SymbolFlags.Alias) !== 0) {
    const [binding] = symbol.declarations ?? []
    if (
      !binding ||
      symbol.declarations?.length !== 1 ||
      !nativeEsm(binding) ||
      binding.getSourceFile().isDeclarationFile ||
      seen.has(symbol) ||
      seen.size >= limit
    )
      return
    seen.add(symbol)
    if (ts.isImportSpecifier(binding)) {
      const clause = binding.parent.parent
      if (binding.isTypeOnly || clause.isTypeOnly) return
      symbol = ownNamedExport(
        clause.parent.moduleSpecifier,
        (binding.propertyName ?? binding.name).text,
        checker,
      )
    } else if (ts.isExportSpecifier(binding)) {
      const declaration = binding.parent.parent
      if (binding.isTypeOnly || declaration.isTypeOnly || binding.name.text === 'default') return
      if (declaration.moduleSpecifier) {
        symbol = ownNamedExport(
          declaration.moduleSpecifier,
          (binding.propertyName ?? binding.name).text,
          checker,
        )
      } else {
        const local = checker.getExportSpecifierLocalTargetSymbol(binding)
        if (!local?.declarations?.some((node) => node.getSourceFile() === binding.getSourceFile()))
          return
        symbol = local
      }
    } else return
  }
  if (symbol && !seen.has(symbol) && seen.size < limit) {
    seen.add(symbol)
    return symbol
  }
}

/** A fixed declaration can be called directly or copied into immutable lexical bindings. */
export class FixedSourceFunctions {
  readonly #bindings = new Map<ts.Symbol, boolean>()

  constructor(
    readonly provenance: NativeProvenance,
    readonly unwrap: (input: ts.Expression) => ts.Expression,
    readonly tick: (node: ts.Node) => void,
  ) {}

  isFixed(symbol: ts.Symbol, declaration: ts.FunctionDeclaration): boolean {
    const prior = this.#bindings.get(symbol)
    if (prior !== undefined) return prior
    if (!nativeEsm(declaration) || symbol.declarations?.length !== 1) return false

    const inspect = (node: ts.Node): boolean => {
      this.tick(node)
      const base = runtimeClassBase(node)
      if (base) return inspect(base)
      if (ts.isTypeNode(node)) return true
      if (ts.isIdentifier(node)) {
        if (node.text === 'eval') return false
        if (valueSymbol(node, this.provenance) === symbol && node !== declaration.name) {
          let expression: ts.Expression = node
          while (ts.isExpression(expression.parent) && this.unwrap(expression.parent) === node) {
            expression = expression.parent
          }
          const use = expression.parent
          if (
            (!ts.isCallExpression(use) || use.expression !== expression) &&
            !ts.isExportSpecifier(use) &&
            !(immutableDeclaration(use) && use.initializer === expression)
          )
            return false
        }
      }
      return !ts.forEachChild(node, (child) => (inspect(child) ? undefined : true))
    }
    const fixed = inspect(declaration.getSourceFile())
    this.#bindings.set(symbol, fixed)
    return fixed
  }
}
