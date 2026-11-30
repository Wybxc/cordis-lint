import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { literalPrimitive } from './effects-primitives.js'
import { bindingsAreStable, unwrap } from './effects-reachability.js'
import {
  immutableDeclaration,
  runtimeClassBase,
  staticMember,
  valueSymbol,
} from './lifecycle-value-flow.js'
import { precedingConst, type NativeProvenance } from './native-provenance.js'
import { ownDriver, propertyName, sameRelease } from './resource-driver-source.js'
import { finiteCompletion, finiteThrow } from './structured-control.js'

/** Contract operations are authenticated by source identity before inspecting control flow. */
export interface NativeResourceContract<Acquisition extends ts.Expression> {
  readonly allocate: (input: ts.Expression) => Acquisition | undefined
  readonly inverse: 'synchronous' | 'joined'
  readonly isClose: (call: ts.CallExpression, provenance: NativeProvenance) => boolean
  readonly isBorrow?: (call: ts.CallExpression, member: string) => boolean
}

export function resourceAllocationAt<Acquisition extends ts.Expression>(
  statement: ts.Statement,
  contract: NativeResourceContract<Acquisition>,
): { readonly name: ts.Identifier; readonly acquisition: Acquisition } | undefined {
  if (!ts.isVariableStatement(statement) || statement.declarationList.declarations.length !== 1) return
  const [binding] = statement.declarationList.declarations
  if (!immutableDeclaration(binding) || !ts.isIdentifier(binding.name) || !binding.initializer) return
  const acquisition = contract.allocate(unwrap(binding.initializer))
  if (acquisition) return { name: binding.name, acquisition }
}

function literalCompletion(input: ts.Expression): boolean {
  const node = unwrap(input)
  const value = ts.isVoidExpression(node) ? unwrap(node.expression) : node
  return !!literalPrimitive(value) || ts.isBigIntLiteral(value)
}

export function handoffThrow(statement: ts.Statement | undefined): ts.ThrowStatement | undefined {
  return finiteThrow(statement, literalCompletion)
}

export function exactResourceClose(
  statement: ts.Statement | undefined,
  sameResource: (expression: ts.Expression) => boolean,
  contract: Pick<NativeResourceContract<ts.Expression>, 'inverse' | 'isClose'>,
  provenance: NativeProvenance,
): ts.CallExpression | undefined {
  const node = joinedExpressionCall(statement, contract.inverse)
  if (!node || node.arguments.length) return
  const access = staticMember(unwrap(node.expression))
  if (access?.key === 'close' && sameResource(access.base) && contract.isClose(node, provenance))
    return node
}

function joinedExpressionCall(
  statement: ts.Statement | undefined,
  inverse: NativeResourceContract<ts.Expression>['inverse'],
): ts.CallExpression | undefined {
  if (!statement || !ts.isExpressionStatement(statement)) return
  const expression = unwrap(statement.expression)
  const awaited = ts.isAwaitExpression(expression)
  const node = awaited ? unwrap(expression.expression) : expression
  if ((inverse === 'synchronous' || awaited) && ts.isCallExpression(node) && !ts.isOptionalChain(node))
    return node
}

type HandoffOrigin<A extends ts.Expression> = {
  readonly acquisition: A
  readonly acquireEntry: Callback
  readonly releaseEntry: Callback
}

export type RecordResourceHandoff<A extends ts.Expression> = HandoffOrigin<A> &
  (
    | { readonly disposition: 'unresolved'; readonly boundary: ts.Node }
    | { readonly disposition: 'abandoned-before-transfer'; readonly boundary: ts.ThrowStatement }
    | {
        readonly disposition: 'protected-transfer'
        readonly boundary: ts.TryStatement
        readonly lease: ts.ObjectLiteralExpression
        readonly compensation: ts.CallExpression
        readonly transfer: ts.ReturnStatement
        readonly release: ts.CallExpression
      }
  )

function singleConst(statement: ts.Statement | undefined): ts.VariableDeclaration | undefined {
  if (
    statement &&
    ts.isVariableStatement(statement) &&
    statement.declarationList.declarations.length === 1
  ) {
    const [declaration] = statement.declarationList.declarations
    if (immutableDeclaration(declaration) && ts.isIdentifier(declaration.name)) return declaration
  }
}

function reference(symbol: ts.Symbol | undefined, provenance: NativeProvenance) {
  return (expression: ts.Expression | undefined) => {
    const node = expression && unwrap(expression)
    return !!symbol && !!node && ts.isIdentifier(node) && valueSymbol(node, provenance) === symbol
  }
}

function noReferences(
  root: ts.Node,
  names: readonly ((expression: ts.Expression) => boolean)[],
  allows: (node: ts.Identifier) => boolean = () => false,
): boolean {
  let fuel = 4096
  function visit(node: ts.Node, depth: number, direct: boolean): boolean {
    if (--fuel < 0 || depth > 96 || ts.isWithStatement(node)) return false
    if (ts.isTypeNode(node)) {
      const base = runtimeClassBase(node)
      return !base || visit(base, depth + 1, false)
    }
    if (ts.isIdentifier(node) && (node.text === 'eval' || names.some((name) => name(node)))) {
      return node.text !== 'eval' && direct && allows(node)
    }
    const immediate = direct && !ts.isFunctionLike(node) && !ts.isClassLike(node)
    return !ts.forEachChild(node, (child) => (!visit(child, depth + 1, immediate) ? true : undefined))
  }
  return visit(root, 0, true)
}

function ownedLease(
  declaration: ts.VariableDeclaration,
  sameResource: (expression: ts.Expression) => boolean,
  provenance: NativeProvenance,
): { readonly record: ts.ObjectLiteralExpression; readonly field: string } | undefined {
  const record = declaration.initializer && unwrap(declaration.initializer)
  if (!record || !ts.isObjectLiteralExpression(record) || record.properties.length > 16) return
  const fields = new Set<string>()
  let field: string | undefined
  for (const property of record.properties) {
    const name = propertyName(property.name)
    if (name === undefined || name === 'then' || name === '__proto__' || fields.has(name)) return
    fields.add(name)
    const value =
      ts.isShorthandPropertyAssignment(property) && !property.objectAssignmentInitializer
        ? property.name
        : ts.isPropertyAssignment(property) && unwrap(property.initializer)
    if (!value) return
    if (sameResource(value)) {
      if (field !== undefined) return
      field = name
    } else {
      const binding = ts.isIdentifier(value) && valueSymbol(value, provenance)?.valueDeclaration
      if (!binding || !immutableDeclaration(binding) || !precedingConst(binding, value)) return
    }
  }
  if (field !== undefined) return { record, field }
}

function exactLeaseRelease(
  release: Callback,
  field: string,
  contract: NativeResourceContract<ts.Expression>,
  provenance: NativeProvenance,
): ts.CallExpression | undefined {
  const name = release.parameters[0]?.name
  const body = release.body
  if (
    !name ||
    !ts.isObjectBindingPattern(name) ||
    !body ||
    !ts.isBlock(body) ||
    (contract.inverse === 'synchronous' &&
      ts.getModifiers(release)?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword))
  )
    return
  const fields = new Set<string>()
  let binding: ts.Symbol | undefined
  for (const element of name.elements) {
    if (!ts.isIdentifier(element.name) || element.dotDotDotToken || element.initializer) return
    const key = propertyName(element.propertyName ?? element.name)
    if (key === undefined || fields.has(key)) return
    fields.add(key)
    if (key === field) binding = valueSymbol(element.name, provenance)
  }
  if (!binding) return
  const sameResource = reference(binding, provenance)
  const [first, ...tail] = body.statements
  if (tail.some((statement) => !noReferences(statement, [sameResource]))) return
  return exactResourceClose(first, sameResource, contract, provenance)
}

/** Authored own-record handoff through a direct, paired startup driver. */
export function inspectRecordResourceHandoff<A extends ts.Expression>(
  call: ts.CallExpression,
  activation: Callback,
  startup: Callback,
  contract: NativeResourceContract<A>,
  provenance: NativeProvenance,
): RecordResourceHandoff<A> | undefined {
  const active = activation.body
  const scope = startup.body
  if (
    !active ||
    !ts.isBlock(active) ||
    !scope ||
    !ts.isBlock(scope) ||
    call.arguments.length !== 1 ||
    ts.isOptionalChain(call)
  )
    return
  const pair = ownDriver(call.arguments[0], active, scope, provenance)
  const body = pair?.acquire.body
  if (!pair || !body || !ts.isBlock(body) || body.statements.length > 64) return
  const { acquire: acquireEntry, release: releaseEntry } = pair
  for (const [index, statement] of body.statements.entries()) {
    const allocation = resourceAllocationAt(statement, contract)
    if (!allocation) continue
    const origin = { acquisition: allocation.acquisition, acquireEntry, releaseEntry }
    const [leaseStatement, setup] = body.statements.slice(index + 1)
    const binding = valueSymbol(allocation.name, provenance)
    const sameResource = reference(binding, provenance)
    if (
      !binding ||
      ![...body.statements.slice(0, index), allocation.acquisition].every((node) =>
        noReferences(node, [sameResource]),
      )
    )
      return { ...origin, disposition: 'unresolved', boundary: statement }
    const beforeLease = handoffThrow(leaseStatement)
    if (beforeLease)
      return { ...origin, disposition: 'abandoned-before-transfer', boundary: beforeLease }
    const leaseDecl = singleConst(leaseStatement)
    const lease = leaseDecl && ownedLease(leaseDecl, sameResource, provenance)
    const leaseBinding =
      leaseDecl && ts.isIdentifier(leaseDecl.name) && valueSymbol(leaseDecl.name, provenance)
    if (
      !lease ||
      !leaseBinding ||
      !body.statements
        .slice(0, index)
        .every((node) => noReferences(node, [reference(leaseBinding, provenance)]))
    )
      return { ...origin, disposition: 'unresolved', boundary: leaseStatement ?? statement }
    const beforeTransfer = handoffThrow(setup)
    if (beforeTransfer)
      return { ...origin, disposition: 'abandoned-before-transfer', boundary: beforeTransfer }
    if (
      !setup ||
      !ts.isTryStatement(setup) ||
      (setup.finallyBlock && finiteCompletion(setup.finallyBlock, literalCompletion) !== 'continue') ||
      !setup.catchClause ||
      body.statements.length !== index + 3 ||
      !bindingsAreStable(body, new Set([binding, leaseBinding]), provenance)
    )
      return { ...origin, disposition: 'unresolved', boundary: setup ?? statement }

    const sameLease = reference(leaseBinding, provenance)
    const trySteps = setup.tryBlock.statements
    const transfer = trySteps.at(-1)
    const catchBlock = setup.catchClause.block
    const [cleanup, rethrow] = catchBlock.statements
    const cause = setup.catchClause.variableDeclaration?.name
    const sameCause = reference(
      cause && ts.isIdentifier(cause) ? valueSymbol(cause, provenance) : undefined,
      provenance,
    )
    const apply = joinedExpressionCall(cleanup, contract.inverse)
    const compensation =
      apply &&
      apply.arguments.length === 1 &&
      sameLease(apply.arguments[0]) &&
      sameRelease(apply.expression, releaseEntry, provenance)
        ? apply
        : undefined
    const rethrows =
      catchBlock.statements.length === 2 &&
      rethrow &&
      ts.isThrowStatement(rethrow) &&
      sameCause(rethrow.expression)
    const release = exactLeaseRelease(releaseEntry, lease.field, contract, provenance)
    if (!compensation && catchBlock.statements.length === 1 && ts.isThrowStatement(cleanup)) {
      const reached = sameCause(cleanup.expression) && handoffThrow(trySteps[0])
      if (reached) return { ...origin, disposition: 'abandoned-before-transfer', boundary: reached }
    }
    if (
      !transfer ||
      !ts.isReturnStatement(transfer) ||
      !sameLease(transfer.expression) ||
      !compensation ||
      !release ||
      !rethrows ||
      !trySteps.slice(0, -1).every(
        (step) =>
          ts.isExpressionStatement(step) &&
          noReferences(step, [sameResource, sameLease], (node) => {
            const accessed = ts.isExpression(node.parent) && staticMember(node.parent)
            const borrowed = accessed && node.parent.parent
            return (
              !!accessed &&
              accessed.base === node &&
              sameResource(node) &&
              !!borrowed &&
              ts.isCallExpression(borrowed) &&
              borrowed.expression === node.parent &&
              !ts.isOptionalChain(borrowed) &&
              !!contract.isBorrow?.(borrowed, accessed.key)
            )
          }),
      )
    )
      return { ...origin, disposition: 'unresolved', boundary: setup }
    return {
      ...origin,
      disposition: 'protected-transfer',
      boundary: setup,
      lease: lease.record,
      compensation,
      transfer,
      release,
    }
  }
}
