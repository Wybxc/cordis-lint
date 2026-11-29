import { readFileSync, realpathSync } from 'node:fs'
import { dirname, join, sep } from 'node:path'
import ts from 'typescript'

export interface InstalledPackage {
  readonly root: string
  readonly name: string
  readonly version: string
  readonly type: 'module' | 'commonjs' | undefined
}

export function installedPackage(file: string): InstalledPackage | undefined {
  let directory: string
  try {
    const physical = realpathSync(file)
    if (!physical.split(sep).includes('node_modules')) return
    directory = dirname(physical)
  } catch {
    return
  }

  for (;;) {
    try {
      const data = JSON.parse(readFileSync(join(directory, 'package.json'), 'utf8')) as {
        name?: unknown
        version?: unknown
        type?: unknown
      }
      if (typeof data.name === 'string' && typeof data.version === 'string') {
        const type = data.type === 'module' || data.type === 'commonjs' ? data.type : undefined
        return { root: directory, name: data.name, version: data.version, type }
      }
    } catch (error) {
      if ((error as NodeJS.ErrnoException).code !== 'ENOENT') return
    }
    const parent = dirname(directory)
    if (parent === directory) return
    directory = parent
  }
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
  readonly #packages = new WeakMap<ts.SourceFile, InstalledPackage | null>()

  constructor(readonly checker: ts.TypeChecker) {}

  symbol(node: ts.Node): ts.Symbol | undefined {
    const symbol = this.checker.getSymbolAtLocation(node)
    return symbol && (symbol.flags & ts.SymbolFlags.Alias) !== 0
      ? this.checker.getAliasedSymbol(symbol)
      : symbol
  }

  #packageOf(source: ts.SourceFile): InstalledPackage | null {
    const cached = this.#packages.get(source)
    if (cached !== undefined) return cached
    const identity = source.isDeclarationFile ? (installedPackage(source.fileName) ?? null) : null
    this.#packages.set(source, identity)
    return identity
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

/** Lexical declarations read by the finite loader and by literal metadata. */
export function precedingConst(
  declaration: ts.VariableDeclaration,
  read: ts.Node,
): { readonly initializer: ts.Expression; readonly scope: ts.Block | ts.SourceFile } | undefined {
  const list = declaration.parent
  const statement = list.parent
  if (
    !declaration.initializer ||
    !ts.isVariableDeclarationList(list) ||
    !(list.flags & ts.NodeFlags.Const) ||
    !ts.isVariableStatement(statement) ||
    ts.getModifiers(statement)?.some(({ kind }) => kind === ts.SyntaxKind.ExportKeyword)
  )
    return
  const scope = statement.parent
  if (!ts.isBlock(scope) && !ts.isSourceFile(scope)) return
  let use: ts.Node | undefined = read
  while (use?.parent && use.parent !== scope) use = use.parent
  if (use?.parent !== scope || statement.end > use.getStart()) return
  return { initializer: declaration.initializer, scope }
}
