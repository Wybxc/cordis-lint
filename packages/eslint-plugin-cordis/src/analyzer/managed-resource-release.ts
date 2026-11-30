import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { bindingsAreStable, immediateNodes, literalTruth, unwrap } from './effects-reachability.js'
import { immutableDeclaration, staticMember, valueSymbol } from './lifecycle-value-flow.js'
import type { NativeProvenance } from './native-provenance.js'
import { PlainRecordSyntax } from './plain-record.js'
import { localPromiseCompletion, type LocalCompletion } from './promise-consumption.js'
import { settlesAfter } from './promise-settlement.js'
import { exactAcquiredMethod } from './resource-factory-source.js'
import { finiteCompletion, isAsyncFunction } from './structured-control.js'

type Driver = { readonly acquire: Callback; readonly release: Callback }

export type ManagedReleaseCompletion =
  | { readonly disposition: 'unresolved'; readonly boundary: ts.Node }
  | {
      readonly disposition: 'joined' | 'detached'
      readonly boundary: ts.Node
      readonly site: ts.CallExpression
      readonly operation: Callback
      readonly factory: Callback
    }

const inert = (expression: ts.Expression) => literalTruth(expression) !== undefined

function mentions(node: ts.Node, uses: (expression: ts.Expression) => boolean): boolean {
  if (ts.isTypeNode(node)) return false
  return !!(
    (ts.isIdentifier(node) && uses(node)) ||
    ts.forEachChild(node, (child) => mentions(child, uses) || undefined)
  )
}

/** A direct use of the returned lease cannot replace or expose its own method. */
export function keepsLeaseMethods(
  call: ts.CallExpression,
  scope: Callback,
  provenance: NativeProvenance,
): boolean {
  let expression: ts.Expression = call
  while (
    ts.isExpression(expression.parent) &&
    (unwrap(expression.parent) === unwrap(expression) ||
      ts.isAwaitExpression(expression.parent) ||
      (ts.isConditionalExpression(expression.parent) && expression.parent.condition !== expression))
  ) {
    expression = expression.parent
  }
  const parent = expression.parent
  if (ts.isExpressionStatement(parent)) return true
  if (
    !immutableDeclaration(parent) ||
    parent.initializer !== expression ||
    !ts.isIdentifier(parent.name)
  )
    return false
  const binding = parent.name
  const symbol = valueSymbol(binding, provenance)
  if (!symbol || !scope.body || !bindingsAreStable(scope.body, new Set([symbol]), provenance))
    return false

  function inspect(node: ts.Node): true | undefined {
    if (ts.isTypeNode(node)) return
    if (ts.isIdentifier(node) && node !== binding && valueSymbol(node, provenance) === symbol) {
      if (!ts.isExpression(node.parent)) return true
      const use = staticMember(node.parent)
      if (!use || use.base !== node) return true
      let access = node.parent
      while (ts.isExpression(access.parent) && unwrap(access.parent) === node.parent) {
        access = access.parent
      }
      if (ts.isDeleteExpression(access.parent)) return true
    }
    return ts.forEachChild(node, inspect)
  }
  return !inspect(scope.body)
}

/** Observe the driver's own return/await boundary after invoking the exact release method. */
export function inspectManagedRelease(
  { acquire, release }: Driver,
  provenance: NativeProvenance,
): ManagedReleaseCompletion {
  const unresolved = (boundary: ts.Node = release): ManagedReleaseCompletion => ({
    disposition: 'unresolved',
    boundary,
  })
  const { body } = release
  const [parameter] = release.parameters
  if (!body || !parameter || !ts.isIdentifier(parameter.name)) return unresolved()
  const symbol = valueSymbol(parameter.name, provenance)
  if (!symbol || !bindingsAreStable(body, new Set([symbol]), provenance)) return unresolved()
  const own = (input: ts.Expression) => {
    const value = unwrap(input)
    return ts.isIdentifier(value) && valueSymbol(value, provenance) === symbol
  }
  let call: ts.CallExpression | undefined
  let operationKey: string | undefined

  function releaseCall(input: ts.Expression): boolean {
    const value = unwrap(input)
    if (!ts.isCallExpression(value) || ts.isOptionalChain(value) || value.arguments.length) return false
    const target = staticMember(unwrap(value.expression))
    if (!target || !own(target.base)) return false
    call = value
    operationKey = target.key
    return true
  }

  function consumingExpression(
    input: ts.Expression,
    returned: boolean,
    discardBoundary?: ts.Node,
  ): LocalCompletion | undefined {
    const expression = unwrap(input)
    if (
      ts.isAwaitExpression(expression) &&
      isAsyncFunction(release) &&
      releaseCall(expression.expression)
    )
      return { kind: 'awaited', at: expression }
    if (returned && releaseCall(expression)) return { kind: 'returned', at: input }
    if (
      (discardBoundary || (returned && ts.isVoidExpression(expression))) &&
      releaseCall(ts.isVoidExpression(expression) ? expression.expression : expression)
    ) {
      return { kind: 'discarded', at: discardBoundary ?? expression }
    }
  }

  function scan(statements: readonly ts.Statement[], depth = 0): LocalCompletion | undefined {
    if (depth > 16 || statements.length > 64) return
    const firstEffect = statements.findIndex((step) => finiteCompletion(step, inert) !== 'continue')
    if (firstEffect === -1) return
    const first = statements[firstEffect]
    const rest = statements.slice(firstEffect + 1)
    const terminal = rest.every((step) => finiteCompletion(step, inert) === 'continue')
    if (ts.isTryStatement(first) && first.finallyBlock && terminal) {
      if (mentions(first.tryBlock, own) || (first.catchClause && mentions(first.catchClause, own)))
        return
      const completion = scan(first.finallyBlock.statements, depth + 1)
      if (completion?.kind === 'discarded') {
        let hasReturn = false
        immediateNodes(first.tryBlock, (node) => {
          if (ts.isReturnStatement(node)) hasReturn = true
        })
        if (first.catchClause)
          immediateNodes(first.catchClause.block, (node) => {
            if (ts.isReturnStatement(node)) hasReturn = true
          })
        if (hasReturn) return
      }
      return completion
    }
    if (ts.isReturnStatement(first) && first.expression)
      return consumingExpression(first.expression, true)
    if (ts.isExpressionStatement(first))
      return consumingExpression(first.expression, false, terminal ? first : undefined)
    if (ts.isVariableStatement(first) && first.declarationList.declarations.length === 1) {
      const [binding] = first.declarationList.declarations
      if (!immutableDeclaration(binding) || !binding.initializer) return
      const awaited = consumingExpression(binding.initializer, false)
      if (awaited) return awaited
      if (!releaseCall(binding.initializer) || !call) return
      return localPromiseCompletion(
        binding,
        call,
        settlesAfter(call, true),
        rest,
        new PlainRecordSyntax(provenance),
        () => false,
        () => undefined,
      )
    }
  }

  const completion = ts.isBlock(body) ? scan(body.statements) : consumingExpression(body, true)
  if (!completion || !call || operationKey === undefined) return unresolved(body)
  const method = exactAcquiredMethod(acquire, operationKey, provenance)
  if (!method) return unresolved(call)
  return {
    ...method,
    disposition: completion.kind === 'discarded' ? 'detached' : 'joined',
    site: call,
    boundary: completion.at,
  }
}
