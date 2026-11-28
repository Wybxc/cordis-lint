import ts from 'typescript'
import { constInitializer, NativeProvenance, unwrapNativeExpression } from './native-provenance.js'

interface RenderEffect {
  readonly node: ts.Node
  readonly operation: 'process' | 'global-write'
  readonly message: string
}

export interface RenderSite {
  readonly node: ts.CallExpression
  readonly effects: readonly RenderEffect[]
}

const processEffects = new Set([
  'addListener',
  'on',
  'once',
  'prependListener',
  'prependOnceListener',
  'off',
  'removeListener',
  'removeAllListeners',
  'chdir',
  'exit',
  'kill',
  'setMaxListeners',
  'setSourceMapsEnabled',
  'setUncaughtExceptionCaptureCallback',
  'umask',
])

function isDefinition(
  call: ts.CallExpression,
  checker: ts.TypeChecker,
  fromModel: (source: ts.SourceFile) => boolean,
): boolean {
  const declaration = checker.getResolvedSignature(call)?.declaration
  return (
    !!declaration &&
    ts.isMethodSignature(declaration) &&
    ts.isIdentifier(declaration.name) &&
    declaration.name.text === 'defineComponent' &&
    ts.isInterfaceDeclaration(declaration.parent) &&
    (declaration.parent.name.text === 'ComponentAuthoring' ||
      declaration.parent.name.text === 'ScopedComponentAuthoring') &&
    fromModel(declaration.getSourceFile())
  )
}

function renderBody(
  input: ts.Expression | undefined,
  source: ts.SourceFile,
  provenance: NativeProvenance,
  seen = new Set<ts.Symbol>(),
): ts.ConciseBody | undefined {
  if (!input) return
  const expression = unwrapNativeExpression(input)
  if (ts.isArrowFunction(expression) || ts.isFunctionExpression(expression)) return expression.body
  if (!ts.isIdentifier(expression)) return
  const symbol = provenance.symbol(expression)
  if (!symbol || seen.has(symbol) || symbol.valueDeclaration?.getSourceFile() !== source) return
  if (ts.isFunctionDeclaration(symbol.valueDeclaration)) return symbol.valueDeclaration.body
  seen.add(symbol)
  return renderBody(constInitializer(symbol), source, provenance, seen)
}

function globalTarget(input: ts.Expression, checker: ts.TypeChecker): boolean {
  let expression = unwrapNativeExpression(input)
  let property = false
  while (ts.isPropertyAccessExpression(expression) || ts.isElementAccessExpression(expression)) {
    property = true
    expression = unwrapNativeExpression(expression.expression)
  }
  if (!property || !ts.isIdentifier(expression) || expression.text !== 'globalThis') return false
  const global = checker.resolveName('globalThis', undefined, ts.SymbolFlags.Value, false)
  return global !== undefined && checker.getSymbolAtLocation(expression) === global
}

function writeTarget(node: ts.Node): ts.Expression | undefined {
  if (
    ts.isBinaryExpression(node) &&
    node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
    node.operatorToken.kind <= ts.SyntaxKind.LastAssignment
  ) {
    return node.left
  }
  if (
    (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
    (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken)
  ) {
    return node.operand
  }
  if (ts.isDeleteExpression(node)) return node.expression
}

function directEffects(body: ts.ConciseBody, provenance: NativeProvenance): RenderEffect[] {
  const effects: RenderEffect[] = []
  function visit(node: ts.Node): void {
    const target = writeTarget(node)
    if (target && globalTarget(target, provenance.checker)) {
      effects.push({
        node,
        operation: 'global-write',
        message:
          'A component render contains a direct write to globalThis. Record a managed effect instead.',
      })
    }
    if (ts.isCallExpression(node)) {
      const method = provenance.method(node, '@types/node')
      if (method && processEffects.has(method.name.text) && provenance.process(method.expression)) {
        effects.push({
          node,
          operation: 'process',
          message: `A component render calls process.${method.name.text}. Acquire this host effect through a resource driver.`,
        })
      }
    }
    ts.forEachChild(node, visit)
  }
  visit(body)
  return effects
}

export function inspectRenderSources(
  source: ts.SourceFile,
  checker: ts.TypeChecker,
  fromModel: (source: ts.SourceFile) => boolean,
): readonly RenderSite[] {
  const provenance = new NativeProvenance(checker)
  const sites: RenderSite[] = []
  function visit(node: ts.Node): void {
    if (ts.isCallExpression(node) && isDefinition(node, checker, fromModel)) {
      const body = renderBody(node.arguments[1], source, provenance)
      sites.push({ node, effects: body ? directEffects(body, provenance) : [] })
    }
    ts.forEachChild(node, visit)
  }
  visit(source)
  return sites
}
