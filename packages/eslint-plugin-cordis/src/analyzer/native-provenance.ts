import { readFileSync, realpathSync } from 'node:fs'
import { dirname, join, sep } from 'node:path'
import ts from 'typescript'

interface PackageIdentity {
  readonly name: string
  readonly version: string
}

export function unwrapNativeExpression(input: ts.Expression): ts.Expression {
  let expression = input
  while (ts.isParenthesizedExpression(expression) || ts.isSatisfiesExpression(expression)) {
    expression = expression.expression
  }
  return expression
}

export function constInitializer(symbol: ts.Symbol | undefined): ts.Expression | undefined {
  const declaration = symbol?.valueDeclaration
  return declaration &&
    ts.isVariableDeclaration(declaration) &&
    ts.isVariableDeclarationList(declaration.parent) &&
    (declaration.parent.flags & ts.NodeFlags.Const) !== 0
    ? declaration.initializer
    : undefined
}

export class NativeProvenance {
  readonly #packages = new WeakMap<ts.SourceFile, PackageIdentity | null>()

  constructor(readonly checker: ts.TypeChecker) {}

  symbol(node: ts.Node): ts.Symbol | undefined {
    const symbol = this.checker.getSymbolAtLocation(node)
    return symbol && (symbol.flags & ts.SymbolFlags.Alias) !== 0
      ? this.checker.getAliasedSymbol(symbol)
      : symbol
  }

  #packageOf(source: ts.SourceFile): PackageIdentity | null {
    if (this.#packages.has(source)) return this.#packages.get(source) ?? null

    const remember = (identity: PackageIdentity | null) => {
      this.#packages.set(source, identity)
      return identity
    }
    if (!source.isDeclarationFile) return remember(null)

    let directory: string
    try {
      const file = realpathSync(source.fileName)
      if (!file.split(sep).includes('node_modules')) return remember(null)
      directory = dirname(file)
    } catch {
      return remember(null)
    }

    for (;;) {
      try {
        const data = JSON.parse(readFileSync(join(directory, 'package.json'), 'utf8')) as {
          name?: unknown
          version?: unknown
        }
        if (typeof data.name === 'string' && typeof data.version === 'string') {
          return remember({ name: data.name, version: data.version })
        }
      } catch (error) {
        if ((error as NodeJS.ErrnoException).code !== 'ENOENT') return remember(null)
      }
      const parent = dirname(directory)
      if (parent === directory) return remember(null)
      directory = parent
    }
  }

  fromPackage(declaration: ts.Node | undefined, name: 'cordis' | '@types/node'): boolean {
    if (!declaration) return false
    const identity = this.#packageOf(declaration.getSourceFile())
    return identity?.name === name && (name !== 'cordis' || /^4\./.test(identity.version))
  }

  contextType(node: ts.Node): boolean {
    const symbol = this.checker.getTypeAtLocation(node).getSymbol()
    return (
      symbol?.name === 'Context' &&
      !!symbol.declarations?.some(
        (declaration) => ts.isClassDeclaration(declaration) && this.fromPackage(declaration, 'cordis'),
      )
    )
  }

  hostContext(input: ts.Expression, seen = new Set<ts.Symbol>()): boolean {
    const expression = unwrapNativeExpression(input)
    if (ts.isNewExpression(expression)) {
      const symbol = this.symbol(expression.expression)
      return (
        symbol?.name === 'Context' &&
        !!symbol.declarations?.some(
          (declaration) =>
            ts.isClassDeclaration(declaration) && this.fromPackage(declaration, 'cordis'),
        )
      )
    }
    if (!ts.isIdentifier(expression)) return false
    const symbol = this.symbol(expression)
    if (!symbol || seen.has(symbol)) return false
    seen.add(symbol)
    const initializer = constInitializer(symbol)
    return !!initializer && this.hostContext(initializer, seen)
  }

  process(input: ts.Expression, seen = new Set<ts.Symbol>()): boolean {
    const expression = unwrapNativeExpression(input)
    if (!ts.isIdentifier(expression)) return false
    const symbol = this.symbol(expression)
    if (!symbol || seen.has(symbol)) return false
    seen.add(symbol)
    if (
      symbol.name === 'process' &&
      symbol.declarations?.some(
        (declaration) =>
          ts.isVariableDeclaration(declaration) && this.fromPackage(declaration, '@types/node'),
      )
    )
      return true
    const initializer = constInitializer(symbol)
    return !!initializer && this.process(initializer, seen)
  }

  method(
    call: ts.CallExpression,
    packageName: 'cordis' | '@types/node',
  ): ts.PropertyAccessExpression | undefined {
    const expression = unwrapNativeExpression(call.expression)
    if (
      ts.isPropertyAccessExpression(expression) &&
      !expression.questionDotToken &&
      !call.questionDotToken &&
      this.fromPackage(this.checker.getResolvedSignature(call)?.declaration, packageName)
    )
      return expression
  }
}

export interface NativeSourceRange {
  readonly file: string
  readonly start: number
  readonly end: number
  readonly line: number
  readonly column: number
  readonly endLine: number
  readonly endColumn: number
}

export function nativeRange(source: ts.SourceFile, node: ts.Node): NativeSourceRange {
  const start = node.getStart(source)
  const end = node.getEnd()
  const first = source.getLineAndCharacterOfPosition(start)
  const last = source.getLineAndCharacterOfPosition(end)
  return {
    file: source.fileName,
    start,
    end,
    line: first.line + 1,
    column: first.character + 1,
    endLine: last.line + 1,
    endColumn: last.character + 1,
  }
}

export function usesNativeBinding(
  input: ts.Expression,
  target: ts.Symbol,
  provenance: NativeProvenance,
  seen = new Set<ts.Symbol>(),
): boolean {
  const expression = unwrapNativeExpression(input)
  if (!ts.isIdentifier(expression)) return false
  const symbol = provenance.symbol(expression)
  if (!symbol || seen.has(symbol) || seen.size >= 64) return false
  if (symbol === target) return true
  seen.add(symbol)
  const initializer = constInitializer(symbol)
  return !!initializer && usesNativeBinding(initializer, target, provenance, seen)
}
