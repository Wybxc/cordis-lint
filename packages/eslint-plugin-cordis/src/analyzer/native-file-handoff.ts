import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { unwrap } from './effects-reachability.js'
import {
  immutableDeclaration,
  runtimeClassBase,
  staticMember,
  valueSymbol,
} from './lifecycle-value-flow.js'
import type { NativeProvenance } from './native-provenance.js'
import {
  inlineResourceDriver,
  inFileHandle,
  ordinaryParameters,
  returnValue,
} from './native-file-release.js'

type HandoffOrigin = {
  readonly acquisition: ts.CallExpression
  readonly acquireCall: ts.CallExpression
  readonly releaseCall: ts.CallExpression
  readonly factory: Callback
}

export type FileHandoff = HandoffOrigin &
  (
    | { readonly disposition: 'unresolved'; readonly boundary: ts.Node }
    | { readonly disposition: 'abandoned-before-transfer'; readonly boundary: ts.ThrowStatement }
    | {
        readonly disposition: 'protected-transfer'
        readonly protectedSetup: ts.TryStatement
        readonly compensation: ts.CallExpression
        readonly transfer: ts.ReturnStatement
        readonly release: ts.CallExpression
        readonly releaseEntry: Callback
      }
  )

interface HandoffSyntax {
  readonly provenance: NativeProvenance
  readonly functionAt: (reference: ts.Expression) => Callback | undefined
  readonly nativeOpen: (expression: ts.Expression) => ts.CallExpression | undefined
  readonly isAggregateError: (reference: ts.Expression) => boolean
}

function underlyingCall(input: ts.Expression | undefined): ts.CallExpression | undefined {
  if (!input) return
  const node = unwrap(input)
  const call = ts.isAwaitExpression(node) ? unwrap(node.expression) : node
  if (
    ts.isCallExpression(call) &&
    !ts.isOptionalChain(call) &&
    !call.arguments.some(ts.isSpreadElement)
  )
    return call
}

function awaitClose(
  statement: ts.Statement | undefined,
  sameFile: (expression: ts.Expression) => boolean,
  provenance: NativeProvenance,
): ts.CallExpression | undefined {
  if (!statement || !ts.isExpressionStatement(statement)) return
  const awaited = unwrap(statement.expression)
  if (!ts.isAwaitExpression(awaited)) return
  const call = underlyingCall(awaited)
  if (!call || call.arguments.length) return
  const receiver = staticMember(unwrap(call.expression))
  if (receiver?.key === 'close' && sameFile(receiver.base) && inFileHandle(call, provenance)) {
    return call
  }
}

function catchBinding(clause: ts.CatchClause | undefined): ts.Identifier | undefined {
  const name = clause?.variableDeclaration?.name
  if (name && ts.isIdentifier(name)) return name
}

function isolatedFile(
  root: ts.Node,
  file: ts.Symbol,
  provenance: NativeProvenance,
  allowBorrow: boolean,
): boolean {
  let budget = 4096
  const visit = (node: ts.Node, borrow: boolean, depth: number): boolean => {
    if (
      --budget < 0 ||
      depth > 96 ||
      ts.isWithStatement(node) ||
      node.kind === ts.SyntaxKind.ThisKeyword ||
      node.kind === ts.SyntaxKind.SuperKeyword
    )
      return false
    if (ts.isTypeNode(node)) {
      const base = runtimeClassBase(node)
      return !base || visit(base, borrow, depth + 1)
    }
    if (ts.isIdentifier(node)) {
      if (node.text === 'eval' || node.text === 'arguments') return false
      if (valueSymbol(node, provenance) === file) {
        if (!borrow) return false
        let reference: ts.Expression = node
        while (ts.isExpression(reference.parent) && unwrap(reference.parent) === node) {
          reference = reference.parent
        }
        const field = ts.isExpression(reference.parent) && staticMember(reference.parent)
        const method = reference.parent.parent
        return (
          !!field &&
          field.base === reference &&
          ['read', 'readFile', 'stat'].includes(field.key) &&
          ts.isCallExpression(method) &&
          method.expression === reference.parent &&
          !ts.isOptionalChain(method) &&
          inFileHandle(method, provenance)
        )
      }
    }
    const transparent = borrow && !ts.isFunctionLike(node) && !ts.isClassLike(node)
    return !ts.forEachChild(node, (child) => (!visit(child, transparent, depth + 1) ? true : undefined))
  }
  return visit(root, allowBorrow, 0)
}

function tryCompensation(
  setup: ts.TryStatement,
  sameFile: (expression: ts.Expression) => boolean,
  { provenance, isAggregateError }: HandoffSyntax,
): ts.CallExpression | undefined {
  if (setup.finallyBlock || !setup.catchClause) return
  const cause = catchBinding(setup.catchClause)
  const [cleanup, rethrow] = setup.catchClause.block.statements
  if (
    !cause ||
    setup.catchClause.block.statements.length !== 2 ||
    !ts.isTryStatement(cleanup) ||
    cleanup.finallyBlock ||
    !cleanup.catchClause ||
    !ts.isThrowStatement(rethrow)
  )
    return
  const sameBinding = (expression: ts.Expression, name: ts.Identifier) => {
    const input = unwrap(expression)
    const symbol = valueSymbol(name, provenance)
    return !!symbol && ts.isIdentifier(input) && valueSymbol(input, provenance) === symbol
  }
  if (!sameBinding(rethrow.expression, cause)) return
  const cleanupFailure = catchBinding(cleanup.catchClause)
  const [combined] = cleanup.catchClause.block.statements
  if (
    !cleanupFailure ||
    cleanup.catchClause.block.statements.length !== 1 ||
    !ts.isThrowStatement(combined)
  )
    return
  const reason = unwrap(combined.expression)
  if (
    !ts.isNewExpression(reason) ||
    !isAggregateError(reason.expression) ||
    reason.arguments?.length !== 3
  )
    return
  const [causes, message, options] = reason.arguments
  if (
    !ts.isArrayLiteralExpression(causes) ||
    causes.elements.length !== 2 ||
    !sameBinding(causes.elements[0], cause) ||
    !sameBinding(causes.elements[1], cleanupFailure) ||
    !ts.isStringLiteralLike(message) ||
    !ts.isObjectLiteralExpression(options) ||
    options.properties.length !== 1
  )
    return
  const [original] = options.properties
  if (
    !ts.isShorthandPropertyAssignment(original) ||
    original.name.text !== 'cause' ||
    original.objectAssignmentInitializer ||
    !sameBinding(original.name, cause)
  )
    return
  if (cleanup.tryBlock.statements.length === 1) {
    return awaitClose(cleanup.tryBlock.statements[0], sameFile, provenance)
  }
}

function returnedLease(
  transfer: ts.ReturnStatement,
  releaseMember: string,
  sameFile: (expression: ts.Expression) => boolean,
  file: ts.Symbol,
  provenance: NativeProvenance,
): { close: ts.CallExpression; entry: Callback } | undefined {
  if (!transfer.expression) return
  const value = unwrap(transfer.expression)
  if (!ts.isObjectLiteralExpression(value) || value.properties.length > 32) return
  const members = new Set<string>()
  let release: { close: ts.CallExpression; entry: Callback } | undefined
  for (const member of value.properties) {
    if (!member.name || !(ts.isIdentifier(member.name) || ts.isStringLiteral(member.name))) return
    const name = member.name.text
    if (name === '__proto__' || name === 'then' || members.has(name)) return
    members.add(name)
    const method = ts.isPropertyAssignment(member) ? unwrap(member.initializer) : member
    if (
      !(
        ts.isMethodDeclaration(method) ||
        ts.isArrowFunction(method) ||
        ts.isFunctionExpression(method)
      ) ||
      !method.body ||
      ('asteriskToken' in method && method.asteriskToken) ||
      !ordinaryParameters(method.parameters)
    )
      return
    if (name === releaseMember) {
      if (method.parameters.length || !ts.isBlock(method.body)) return
      const [closing, ...after] = method.body.statements
      const close = awaitClose(closing, sameFile, provenance)
      if (!close || !after.every((item) => isolatedFile(item, file, provenance, false))) return
      release = { close, entry: method }
    } else if (!isolatedFile(method.body, file, provenance, true)) return
  }
  return release
}

/** Recover the two source ownership paths through a direct, authenticated driver. */
export function protectedFileHandoff(
  input: ts.Expression,
  syntax: HandoffSyntax,
): FileHandoff | undefined {
  const driver = inlineResourceDriver(input)
  if (!driver?.signal) return
  const acquireCall = underlyingCall(returnValue(driver.acquire))
  const releaseCall = underlyingCall(returnValue(driver.release))
  if (!acquireCall || !releaseCall || releaseCall.arguments.length) return
  const { provenance } = syntax
  const releaseMember = staticMember(unwrap(releaseCall.expression))
  const receiver = releaseMember && unwrap(releaseMember.base)
  const lease = valueSymbol(driver.handle, provenance)
  if (
    !releaseMember ||
    !receiver ||
    !lease ||
    !ts.isIdentifier(receiver) ||
    valueSymbol(receiver, provenance) !== lease
  )
    return
  const signal = valueSymbol(driver.signal, provenance)
  if (
    !signal ||
    !acquireCall.arguments.some((argument) => {
      const input = unwrap(argument)
      return ts.isIdentifier(input) && valueSymbol(input, provenance) === signal
    })
  )
    return

  const factory = syntax.functionAt(acquireCall.expression)
  if (
    !factory?.body ||
    !ts.isBlock(factory.body) ||
    factory.body.statements.length > 64 ||
    !ordinaryParameters(factory.parameters) ||
    !ts.getModifiers(factory)?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword)
  )
    return
  const statements = factory.body.statements
  for (const [index, statement] of statements.entries()) {
    if (!ts.isVariableStatement(statement) || statement.declarationList.declarations.length !== 1)
      continue
    const [binding] = statement.declarationList.declarations
    if (!immutableDeclaration(binding) || !ts.isIdentifier(binding.name) || !binding.initializer)
      continue
    const initializer = unwrap(binding.initializer)
    if (!ts.isAwaitExpression(initializer)) continue
    const acquisition = syntax.nativeOpen(initializer.expression)
    if (!acquisition) continue
    const origin = { acquisition, acquireCall, releaseCall, factory }
    const file = valueSymbol(binding.name, provenance)
    if (
      !file ||
      !statements.slice(0, index).every((node) => isolatedFile(node, file, provenance, false))
    ) {
      return { ...origin, disposition: 'unresolved', boundary: statement }
    }
    const [setup, transfer] = statements.slice(index + 1)
    // A top-level literal throw immediately after open cannot hand off or close the new handle.
    if (setup && ts.isThrowStatement(setup)) {
      const thrown = unwrap(setup.expression)
      if (
        ts.isStringLiteralLike(thrown) ||
        ts.isNumericLiteral(thrown) ||
        ts.isBigIntLiteral(thrown) ||
        thrown.kind === ts.SyntaxKind.TrueKeyword ||
        thrown.kind === ts.SyntaxKind.FalseKeyword ||
        thrown.kind === ts.SyntaxKind.NullKeyword
      ) {
        return { ...origin, disposition: 'abandoned-before-transfer', boundary: setup }
      }
    }
    if (
      !setup ||
      !ts.isTryStatement(setup) ||
      statements.length !== index + 3 ||
      !transfer ||
      !ts.isReturnStatement(transfer) ||
      setup.tryBlock.statements.length !== 1 ||
      !ts.isExpressionStatement(setup.tryBlock.statements[0]) ||
      !isolatedFile(setup.tryBlock, file, provenance, false)
    ) {
      return { ...origin, disposition: 'unresolved', boundary: setup ?? statement }
    }
    const sameFile = (input: ts.Expression) => {
      const name = unwrap(input)
      return ts.isIdentifier(name) && valueSymbol(name, provenance) === file
    }
    const compensation = tryCompensation(setup, sameFile, syntax)
    if (!compensation) return { ...origin, disposition: 'unresolved', boundary: setup }
    const release = returnedLease(transfer, releaseMember.key, sameFile, file, provenance)
    if (!release) return { ...origin, disposition: 'unresolved', boundary: transfer }
    return {
      ...origin,
      disposition: 'protected-transfer',
      protectedSetup: setup,
      compensation,
      transfer,
      release: release.close,
      releaseEntry: release.entry,
    }
  }
}
