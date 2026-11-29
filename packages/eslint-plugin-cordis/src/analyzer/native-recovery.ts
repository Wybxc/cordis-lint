import ts from 'typescript'
import { bindingsAreStable, immediateNodes } from './effects-reachability.js'
import {
  constInitializer,
  nativeRange,
  unwrapNativeExpression,
  usesNativeBinding,
  type NativeProvenance,
  type NativeSourceRange,
} from './native-provenance.js'
import { valueSymbol } from './lifecycle-value-flow.js'
import type { NativeNodeCordisResolution } from './native-node-loader.js'

export type NativeRecoveryEntry = 'plugin-exports' | 'cordis-registration'

interface RecoverySetup {
  readonly body: ts.Block
  readonly context: ts.Symbol
  readonly injected: ReadonlySet<string>
  readonly entry: NativeRecoveryEntry
  readonly loader?: NativeNodeCordisResolution
}

interface SkippedSetup {
  readonly operation: 'inject' | 'effect' | 'provide'
  readonly site: NativeSourceRange
  readonly dependencies?: readonly string[]
}

const premises = Object.freeze([
  'same-plugin-cache',
  'same-context-object',
  'previously-recorded-context',
  'guard-reached',
  'standard-weak-set-intrinsics',
  'required-setup-retired',
] as const)

export interface NativeRecoveryEvidence {
  readonly kind: 'context-keyed-setup-guard'
  readonly entry: NativeRecoveryEntry
  readonly loader?: NativeNodeCordisResolution
  readonly injected: readonly string[]
  readonly cache: NativeSourceRange
  readonly insertion: NativeSourceRange
  readonly skipped: readonly SkippedSetup[]
  readonly premises: typeof premises
}

export interface NativeRecoveryGuard {
  readonly guard: NativeSourceRange
  readonly evidence: NativeRecoveryEvidence
}

function method(node: ts.Expression):
  | {
      readonly receiver: ts.Identifier
      readonly name: string
      readonly call: ts.CallExpression
    }
  | undefined {
  const call = unwrapNativeExpression(node)
  if (!ts.isCallExpression(call) || ts.isOptionalChain(call)) return
  const callee = unwrapNativeExpression(call.expression)
  if (!ts.isPropertyAccessExpression(callee) || ts.isOptionalChain(callee)) return
  const receiver = unwrapNativeExpression(callee.expression)
  if (ts.isIdentifier(receiver)) return { receiver, name: callee.name.text, call }
}

function identity(node: ts.Expression, provenance: NativeProvenance): ts.Symbol | undefined {
  const value = unwrapNativeExpression(node)
  if (ts.isIdentifier(value)) return valueSymbol(value, provenance)
}

function contextKey(
  expression: ts.Expression,
  ready: ReadonlySet<ts.Symbol>,
  provenance: NativeProvenance,
): boolean {
  const binding = identity(expression, provenance)
  return !!binding && ready.has(binding)
}

function recordContextAliases(
  statement: ts.Statement,
  ready: Set<ts.Symbol>,
  provenance: NativeProvenance,
): void {
  if (!ts.isVariableStatement(statement) || !(statement.declarationList.flags & ts.NodeFlags.Const))
    return
  for (const { name, initializer } of statement.declarationList.declarations) {
    if (!ts.isIdentifier(name) || !initializer || !contextKey(initializer, ready, provenance)) continue
    const binding = provenance.symbol(name)
    if (binding) ready.add(binding)
  }
}

function usesKey(
  call: ts.CallExpression,
  ready: ReadonlySet<ts.Symbol>,
  provenance: NativeProvenance,
): boolean {
  return call.arguments.length === 1 && contextKey(call.arguments[0], ready, provenance)
}

function endsInReturn(node: ts.Statement): boolean {
  const last = ts.isBlock(node) ? node.statements.at(-1) : node
  return !!last && ts.isReturnStatement(last) && !last.expression
}

function encloses(ancestor: ts.Node, node: ts.Node): boolean {
  for (let current: ts.Node | undefined = node; current; current = current.parent) {
    if (current === ancestor) return true
  }
  return false
}

function cacheIsPrivate(
  scope: ts.Block | ts.SourceFile,
  binding: ts.Symbol,
  intrinsic: ts.Symbol,
  allowed: ReadonlySet<ts.Node>,
  provenance: NativeProvenance,
): boolean {
  const pending: ts.Node[] = [scope]
  let budget = 100_000
  while (pending.length) {
    if (--budget < 0) return false
    const node = pending.pop()!
    if (ts.isWithStatement(node)) return false
    if (ts.isCallExpression(node)) {
      const target = unwrapNativeExpression(node.expression)
      if (ts.isIdentifier(target) && target.text === 'eval') return false
    }
    if (
      ts.isPropertyAccessExpression(node) &&
      node.name.text === 'prototype' &&
      provenance.symbol(node.expression) === intrinsic
    )
      return false
    if (
      ts.isElementAccessExpression(node) &&
      ts.isStringLiteralLike(node.argumentExpression) &&
      node.argumentExpression.text === 'prototype' &&
      provenance.symbol(node.expression) === intrinsic
    )
      return false
    if (ts.isIdentifier(node) && !allowed.has(node) && valueSymbol(node, provenance) === binding) {
      return false
    }
    // A type reference can observe a declaration in the type system only.
    // A class heritage expression is represented as a type node and still runs.
    if (!ts.isTypeNode(node) || ts.isExpressionWithTypeArguments(node)) {
      ts.forEachChild(node, (child) => {
        pending.push(child)
      })
    }
  }
  return true
}

function directSetup(
  expression: ts.Expression,
  usesContext: (receiver: ts.Identifier) => boolean,
): { readonly operation: SkippedSetup['operation']; readonly call: ts.CallExpression } | undefined {
  const target = method(expression)
  if (!target || !usesContext(target.receiver)) return
  const { name: operation, call } = target
  if (operation === 'inject' || operation === 'effect' || operation === 'provide') {
    return { operation, call }
  }
}

function skippedSetup(
  node: ts.Statement,
  ready: ReadonlySet<ts.Symbol>,
  source: ts.SourceFile,
  provenance: NativeProvenance,
): SkippedSetup | undefined {
  if (!ts.isExpressionStatement(node)) return
  const target = directSetup(node.expression, (receiver) => contextKey(receiver, ready, provenance))
  if (!target) return
  const { operation, call } = target
  const site = Object.freeze(nativeRange(source, call))
  const input = call.arguments[0]
  if (operation === 'inject' && input && ts.isArrayLiteralExpression(input)) {
    const elements = [...input.elements]
    if (elements.every(ts.isStringLiteralLike)) {
      return Object.freeze({
        operation,
        site,
        dependencies: Object.freeze(elements.map((entry) => entry.text)),
      })
    }
  }
  return Object.freeze({ operation, site })
}

export function nativeRecoveryGuards(
  program: ts.Program,
  source: ts.SourceFile,
  setup: RecoverySetup,
  provenance: NativeProvenance,
): readonly NativeRecoveryGuard[] {
  if (!setup.injected.size) return []
  const statements = setup.body.statements
  const findings: NativeRecoveryGuard[] = []
  const ready = new Set([setup.context])
  for (const [index, guard] of statements.entries()) {
    recordContextAliases(guard, ready, provenance)
    if (!ts.isIfStatement(guard) || guard.elseStatement || !endsInReturn(guard.thenStatement)) continue
    const check = method(guard.expression)
    const next = statements[index + 1]
    const insertion = next && ts.isExpressionStatement(next) ? method(next.expression) : undefined
    if (
      !check ||
      check.name !== 'has' ||
      !usesKey(check.call, ready, provenance) ||
      !insertion ||
      insertion.name !== 'add' ||
      !usesKey(insertion.call, ready, provenance)
    )
      continue
    const binding = identity(check.receiver, provenance)
    if (!binding || identity(insertion.receiver, provenance) !== binding) continue
    const declaration = binding.valueDeclaration
    if (!declaration || !ts.isVariableDeclaration(declaration) || !ts.isIdentifier(declaration.name))
      continue
    const initializer = constInitializer(binding)
    if (!initializer) continue
    const allocation = unwrapNativeExpression(initializer)
    if (!ts.isNewExpression(allocation) || allocation.arguments?.length) continue
    const constructor = unwrapNativeExpression(allocation.expression)
    if (!ts.isIdentifier(constructor) || constructor.text !== 'WeakSet') continue
    const intrinsic = provenance.symbol(constructor)
    if (
      !intrinsic?.declarations?.length ||
      !intrinsic.declarations.every((owner) =>
        program.isSourceFileDefaultLibrary(owner.getSourceFile()),
      )
    )
      continue
    const declarationStatement = declaration.parent.parent
    if (
      !ts.isVariableStatement(declarationStatement) ||
      ts.getModifiers(declarationStatement)?.some(({ kind }) => kind === ts.SyntaxKind.ExportKeyword)
    )
      continue
    const scope = declarationStatement.parent
    if (
      (!ts.isBlock(scope) && !ts.isSourceFile(scope)) ||
      !encloses(scope, setup.body) ||
      encloses(setup.body, declaration)
    )
      continue
    const suffixKeys = new Set(ready)
    const skipped: SkippedSetup[] = []
    for (const statement of statements.slice(index + 2)) {
      recordContextAliases(statement, suffixKeys, provenance)
      const registration = skippedSetup(statement, suffixKeys, source, provenance)
      if (registration) skipped.push(registration)
    }
    if (!skipped.length || !bindingsAreStable(setup.body, new Set([setup.context]), provenance))
      continue
    let replacement = false
    immediateNodes(guard.thenStatement, (node) => {
      if (
        ts.isCallExpression(node) &&
        directSetup(node, (receiver) => usesNativeBinding(receiver, setup.context, provenance))
      )
        replacement = true
    })
    if (replacement) continue
    const allowed = new Set([declaration.name, check.receiver, insertion.receiver])
    if (!cacheIsPrivate(scope, binding, intrinsic, allowed, provenance)) continue
    findings.push({
      guard: nativeRange(source, guard),
      evidence: Object.freeze({
        kind: 'context-keyed-setup-guard',
        entry: setup.entry,
        ...(setup.loader && { loader: setup.loader }),
        injected: Object.freeze([...setup.injected]),
        cache: Object.freeze(nativeRange(source, declaration)),
        insertion: Object.freeze(nativeRange(source, insertion.call)),
        skipped: Object.freeze(skipped),
        premises,
      }),
    })
  }
  return findings
}
