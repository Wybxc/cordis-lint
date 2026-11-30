import ts from 'typescript'
import { literalPrimitive } from './effects-primitives.js'
import { bindingsAreStable } from './effects-reachability.js'
import {
  constInitializer,
  nativeRange,
  NativeProvenance,
  unwrapNativeExpression,
  type NativeSourceRange,
} from './native-provenance.js'
import { finiteCompletion } from './structured-control.js'

type Path = 'first-iteration' | 'next-iteration'

const assumptions = Object.freeze([
  'same-live-factory-and-task',
  'cancel-write-during-selected-suspension',
  'selected-await-fulfills-and-iteration-can-continue',
  'ordinary-promise-and-object-semantics',
  'normal-prefix-completion-without-reentrant-phase-write',
] as const)

interface SliceBase {
  readonly kind: 'native-cancellation-slice'
  readonly owner: NativeSourceRange
  readonly record: NativeSourceRange
  readonly field: string
  readonly active: string
  readonly cancelled: string
  readonly worker: NativeSourceRange
  readonly cancel: NativeSourceRange
  readonly activate: NativeSourceRange
  readonly stop: NativeSourceRange
  readonly path: Path
  readonly assumptions: typeof assumptions
}

interface SliceRoute {
  readonly suspension: NativeSourceRange
  readonly loop: NativeSourceRange
  readonly operation: NativeSourceRange
  readonly helper: NativeSourceRange
}

export type NativeCancellationSlice = SliceBase &
  (
    | ({ readonly status: 'unfenced' } & SliceRoute)
    | ({ readonly status: 'fenced'; readonly fence: NativeSourceRange } & SliceRoute)
    | { readonly status: 'unresolved'; readonly reason: string }
  )

type FunctionDeclaration = ts.FunctionDeclaration & { readonly body: ts.Block }
type Slot = {
  readonly binding: ts.Symbol
  readonly declaration: ts.VariableDeclaration
  readonly field: string
}
type Transition = {
  readonly slot: Slot
  readonly active: string
  readonly cancelled: string
  readonly cancel: FunctionDeclaration
  readonly write: ts.Statement
}

function functionBody(node: ts.Node | undefined): node is FunctionDeclaration {
  return !!node && ts.isFunctionDeclaration(node) && !!node.body && !node.asteriskToken
}

function propertyName(node: ts.PropertyName | undefined) {
  return node && (ts.isIdentifier(node) || ts.isStringLiteralLike(node)) && node.text !== '__proto__'
    ? node.text
    : undefined
}

function ownProperties(record: ts.ObjectLiteralExpression) {
  const names = record.properties.map(({ name }) => propertyName(name))
  return (
    names.every((name) => name !== undefined) &&
    new Set(names).size === names.length &&
    record.properties.every(
      (item) =>
        ts.isPropertyAssignment(item) ||
        ts.isShorthandPropertyAssignment(item) ||
        ts.isMethodDeclaration(item),
    )
  )
}

function nestedStatements(statement: ts.Statement): readonly ts.Statement[] {
  return ts.isBlock(statement) ? statement.statements : [statement]
}

function expression(statement: ts.Statement) {
  return ts.isExpressionStatement(statement) ? unwrapNativeExpression(statement.expression) : undefined
}

function assignment(node: ts.Expression | undefined) {
  return node && ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken
    ? node
    : undefined
}

function comparison(node: ts.Expression) {
  const value = unwrapNativeExpression(node)
  if (
    !ts.isBinaryExpression(value) ||
    (value.operatorToken.kind !== ts.SyntaxKind.EqualsEqualsEqualsToken &&
      value.operatorToken.kind !== ts.SyntaxKind.ExclamationEqualsEqualsToken)
  )
    return
  const unequal = value.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken
  const left = unwrapNativeExpression(value.left)
  const right = unwrapNativeExpression(value.right)
  if (ts.isPropertyAccessExpression(left) && !left.questionDotToken) {
    return { member: left, literal: right, unequal }
  }
  if (ts.isPropertyAccessExpression(right) && !right.questionDotToken) {
    return { member: right, literal: left, unequal }
  }
}

function matchesSlot(node: ts.Node, slot: Slot, provenance: NativeProvenance) {
  return (
    ts.isPropertyAccessExpression(node) &&
    !node.questionDotToken &&
    ts.isIdentifier(node.expression) &&
    node.name.text === slot.field &&
    provenance.symbol(node.expression) === slot.binding
  )
}

function fieldWrite(statement: ts.Statement, slot: Slot, provenance: NativeProvenance) {
  const write = assignment(expression(statement))
  return write && matchesSlot(write.left, slot, provenance) && ts.isStringLiteralLike(write.right)
    ? write.right.text
    : undefined
}

function earlyExit(statement: ts.Statement, inLoop: boolean) {
  const body = nestedStatements(statement)
  const [first] = body
  if (
    body.length === 1 &&
    (ts.isReturnStatement(first) ||
      (inLoop && (ts.isBreakStatement(first) || ts.isContinueStatement(first)) && !first.label))
  )
    return true
  return (
    finiteCompletion(statement, (value) => !!literalPrimitive(unwrapNativeExpression(value))) ===
    'return'
  )
}

function transition(
  owner: FunctionDeclaration,
  cancel: FunctionDeclaration,
  provenance: NativeProvenance,
): Transition | undefined {
  if (ts.getModifiers(cancel)?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword)) return
  const [check, change] = cancel.body.statements
  if (
    !check ||
    !change ||
    !ts.isIfStatement(check) ||
    check.elseStatement ||
    !earlyExit(check.thenStatement, false)
  )
    return
  const test = comparison(check.expression)
  if (
    !test?.unequal ||
    !ts.isStringLiteralLike(test.literal) ||
    !ts.isIdentifier(test.member.expression)
  )
    return
  const binding = provenance.symbol(test.member.expression)
  const declaration = binding?.valueDeclaration
  const record = constInitializer(binding)
  if (
    !binding ||
    !declaration ||
    !ts.isVariableDeclaration(declaration) ||
    !record ||
    !ts.isObjectLiteralExpression(record) ||
    !ownProperties(record) ||
    !record.properties.every(ts.isPropertyAssignment) ||
    declaration.parent.parent.parent !== owner.body
  )
    return
  const field = test.member.name.text
  const entry = record.properties.find((item) => propertyName(item.name) === field)
  if (!entry || !ts.isPropertyAssignment(entry) || !ts.isStringLiteralLike(entry.initializer)) return
  const slot = { binding, declaration, field }
  const active = test.literal.text
  const cancelled = fieldWrite(change, slot, provenance)
  if (cancelled === undefined || active === cancelled || entry.initializer.text === active) return
  return { slot, active, cancelled, cancel, write: change }
}

function firstOccurrence(root: ts.Node, test: (node: ts.Node) => boolean): boolean {
  return (
    test(root) || (ts.forEachChild(root, (node) => firstOccurrence(node, test) || undefined) ?? false)
  )
}

function recordEscapes(owner: FunctionDeclaration, slot: Slot, provenance: NativeProvenance) {
  return firstOccurrence(owner, (node) => {
    if (
      ts.isShorthandPropertyAssignment(node) &&
      provenance.checker.getShorthandAssignmentValueSymbol(node) === slot.binding
    )
      return true
    if (
      !ts.isIdentifier(node) ||
      provenance.symbol(node) !== slot.binding ||
      node === slot.declaration.name
    ) {
      return false
    }
    const parent = node.parent
    return (
      !ts.isPropertyAccessExpression(parent) ||
      parent.expression !== node ||
      !!parent.questionDotToken ||
      (ts.isCallExpression(parent.parent) && parent.parent.expression === parent)
    )
  })
}

function exposedFunctions(owner: FunctionDeclaration, provenance: NativeProvenance) {
  const last = owner.body.statements.at(-1)
  if (!last || !ts.isReturnStatement(last) || !last.expression) return []
  const returned = unwrapNativeExpression(last.expression)
  if (!ts.isObjectLiteralExpression(returned) || !ownProperties(returned)) return []
  const exposed = new Set<FunctionDeclaration>()
  for (const property of returned.properties) {
    const target = ts.isShorthandPropertyAssignment(property)
      ? provenance.checker.getShorthandAssignmentValueSymbol(property)?.valueDeclaration
      : ts.isPropertyAssignment(property) && ts.isIdentifier(property.initializer)
        ? provenance.symbol(property.initializer)?.valueDeclaration
        : undefined
    if (functionBody(target) && target.parent === owner.body) exposed.add(target)
  }
  return [...exposed]
}

function workBodies(worker: FunctionDeclaration) {
  const bodies = [worker.body]
  for (const statement of worker.body.statements) {
    const initialization = assignment(expression(statement))?.right
    if (!initialization) continue
    let entered = unwrapNativeExpression(initialization)
    if (
      ts.isCallExpression(entered) &&
      ts.isPropertyAccessExpression(entered.expression) &&
      entered.expression.name.text === 'finally' &&
      !ts.isOptionalChain(entered.expression) &&
      !ts.isOptionalChain(entered) &&
      entered.arguments.length === 1 &&
      ts.isArrowFunction(entered.arguments[0])
    ) {
      entered = unwrapNativeExpression(entered.expression.expression)
    }
    if (!ts.isCallExpression(entered) || entered.questionDotToken || entered.arguments.length) continue
    const callback = unwrapNativeExpression(entered.expression)
    if (
      ts.isArrowFunction(callback) &&
      !callback.parameters.length &&
      callback.modifiers?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword) &&
      ts.isBlock(callback.body)
    )
      bodies.push(callback.body)
  }
  return bodies
}

function awaitCall(node: ts.Expression | undefined) {
  if (!node) return
  const awaited = unwrapNativeExpression(node)
  if (!ts.isAwaitExpression(awaited)) return
  const call = unwrapNativeExpression(awaited.expression)
  if (ts.isCallExpression(call) && !call.questionDotToken && !call.arguments.some(ts.isSpreadElement)) {
    return { awaited, call }
  }
}

function awaitedStatement(statement: ts.Statement) {
  const exp = expression(statement)
  if (exp) return awaitCall(assignment(exp)?.right ?? exp)
  if (ts.isVariableStatement(statement) && statement.declarationList.declarations.length === 1) {
    return awaitCall(statement.declarationList.declarations[0].initializer)
  }
}

function suspension(statement: ts.Statement): ReturnType<typeof awaitCall> {
  if (ts.isIfStatement(statement) && !statement.elseStatement) {
    const body = nestedStatements(statement.thenStatement)
    if (body.length === 1) return suspension(body[0])
    return
  }
  if (
    ts.isTryStatement(statement) &&
    !statement.finallyBlock &&
    statement.tryBlock.statements.length === 1
  ) {
    return suspension(statement.tryBlock.statements[0])
  }
  return awaitedStatement(statement)
}

function phaseFence(
  statement: ts.Statement,
  marker: Transition,
  provenance: NativeProvenance,
  inLoop: boolean,
) {
  if (
    !ts.isIfStatement(statement) ||
    statement.elseStatement ||
    !earlyExit(statement.thenStatement, inLoop)
  )
    return false
  const test = comparison(statement.expression)
  return (
    !!test &&
    matchesSlot(test.member, marker.slot, provenance) &&
    ts.isStringLiteralLike(test.literal) &&
    test.literal.text === (test.unequal ? marker.active : marker.cancelled)
  )
}

function transparent(node: ts.Node, marker: Transition, provenance: NativeProvenance) {
  const inspected = new Set<ts.Node>()
  function opaque(value: ts.Node): boolean {
    if (
      matchesSlot(value, marker.slot, provenance) ||
      ts.isAwaitExpression(value) ||
      ts.isYieldExpression(value)
    )
      return true
    if (ts.isCallExpression(value) && ts.isIdentifier(value.expression)) {
      const declaration = provenance.symbol(value.expression)?.valueDeclaration
      const local = functionBody(declaration)
        ? declaration.body
        : declaration && ts.isVariableDeclaration(declaration)
          ? constInitializer(provenance.symbol(value.expression))
          : undefined
      if (local && (ts.isBlock(local) || ts.isArrowFunction(local) || ts.isFunctionExpression(local))) {
        if (!inspected.has(local)) {
          if (inspected.size >= 32) return true
          inspected.add(local)
          if (firstOccurrence(local, opaque)) return true
        }
      }
    }
    return false
  }
  return !firstOccurrence(node, opaque)
}

function plain(statement: ts.Statement, marker: Transition, provenance: NativeProvenance) {
  return (
    (ts.isExpressionStatement(statement) ||
      ts.isVariableStatement(statement) ||
      ts.isEmptyStatement(statement)) &&
    transparent(statement, marker, provenance)
  )
}

function mentionsHelper(
  statement: ts.Statement,
  helper: FunctionDeclaration,
  provenance: NativeProvenance,
): boolean {
  const seen = new Set<ts.Node>()
  function uses(node: ts.Node): boolean {
    const binding = ts.isShorthandPropertyAssignment(node)
      ? provenance.checker.getShorthandAssignmentValueSymbol(node)
      : ts.isIdentifier(node)
        ? provenance.symbol(node)
        : undefined
    const declaration = binding?.valueDeclaration
    if (declaration === helper) return true
    if (!declaration || declaration.getSourceFile() !== helper.getSourceFile() || seen.has(declaration))
      return false
    const body =
      functionBody(declaration) && ts.isCallExpression(node.parent) && node.parent.expression === node
        ? declaration.body
        : constInitializer(binding)
    if (!body) return false
    if (seen.size >= 64) return true
    seen.add(declaration)
    return firstOccurrence(body, uses)
  }
  return firstOccurrence(statement, uses)
}

function checkPrefix(
  statements: readonly ts.Statement[],
  marker: Transition,
  provenance: NativeProvenance,
  inLoop: boolean,
  helper: FunctionDeclaration,
) {
  let fence: ts.Statement | undefined
  for (const statement of statements) {
    if (phaseFence(statement, marker, provenance, inLoop)) {
      if (mentionsHelper(statement, helper, provenance)) return
      fence ??= statement
    } else if (!plain(statement, marker, provenance) || mentionsHelper(statement, helper, provenance))
      return
  }
  return { fence }
}

function branchProperty(node: ts.IfStatement, value: ts.Symbol, provenance: NativeProvenance) {
  const test = comparison(node.expression)
  if (
    node.elseStatement ||
    !test ||
    !ts.isIdentifier(test.member.expression) ||
    provenance.symbol(test.member.expression) !== value ||
    (test.literal.kind !== ts.SyntaxKind.TrueKeyword &&
      test.literal.kind !== ts.SyntaxKind.FalseKeyword)
  )
    return
  return test.member.name.text
}

function nextIteration(
  operation: ts.Statement,
  successor: ts.Statement | undefined,
  marker: Transition,
  provenance: NativeProvenance,
) {
  if (
    !ts.isVariableStatement(operation) ||
    operation.declarationList.declarations.length !== 1 ||
    !successor ||
    !ts.isIfStatement(successor)
  )
    return false
  const result = operation.declarationList.declarations[0].name
  const value = ts.isIdentifier(result) && provenance.symbol(result)
  if (!value) return false
  const first = branchProperty(successor, value, provenance)
  if (!first) return false
  const body = nestedStatements(successor.thenStatement)
  const end = body.at(-1)
  if (!end || !ts.isContinueStatement(end) || end.label) return false
  const guards = new Set([first])
  return body.slice(0, -1).every((statement) => {
    if (plain(statement, marker, provenance)) return true
    if (!ts.isIfStatement(statement)) return false
    const field = branchProperty(statement, value, provenance)
    if (!field || guards.has(field)) return false
    guards.add(field)
    const nested = nestedStatements(statement.thenStatement)
    const last = nested.at(-1)
    return (
      !!last &&
      ts.isBreakStatement(last) &&
      !last.label &&
      nested.slice(0, -1).every((step) => plain(step, marker, provenance))
    )
  })
}

/**
 * Check a local normal-resumption slice under same-instance, normal completion,
 * ordinary object/Promise semantics, and no reentrant mutation premises.
 * Host reachability, child acquisition and OS completion belong to other evidence.
 */
export function nativeCancellationSlices(
  program: ts.Program,
  source: ts.SourceFile,
): readonly NativeCancellationSlice[] {
  if (source.isDeclarationFile || program.getSourceFile(source.fileName) !== source) return []
  const provenance = new NativeProvenance(program.getTypeChecker())
  const at = (node: ts.Node) => nativeRange(source, node)
  const slices: NativeCancellationSlice[] = []
  for (const owner of source.statements) {
    if (
      !functionBody(owner) ||
      !ts.getModifiers(owner)?.some(({ kind }) => kind === ts.SyntaxKind.ExportKeyword)
    )
      continue
    const exposed = exposedFunctions(owner, provenance)
    for (const candidate of exposed) {
      const marker = transition(owner, candidate, provenance)
      if (!marker) continue
      const { slot, active, cancelled, cancel, write } = marker
      const escapes = recordEscapes(owner, slot, provenance)
      for (const worker of exposed) {
        if (!ts.getModifiers(worker)?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword)) continue
        const starts = workBodies(worker).flatMap(({ statements }) =>
          statements.flatMap((statement, index) =>
            fieldWrite(statement, slot, provenance) === active
              ? [{ statements, statement, index }]
              : [],
          ),
        )
        if (!starts.length) continue
        const [{ statements, statement, index }] = starts
        const base = {
          kind: 'native-cancellation-slice' as const,
          owner: at(owner),
          record: at(slot.declaration),
          field: slot.field,
          active,
          cancelled,
          worker: at(worker),
          cancel: at(cancel),
          activate: at(statement),
          stop: at(write),
          assumptions,
        }
        const unknown = (path: Path, reason: string) =>
          slices.push({ ...base, path, status: 'unresolved', reason })
        function both(reason: string) {
          unknown('first-iteration', reason)
          unknown('next-iteration', reason)
        }
        if (escapes || starts.length !== 1) {
          both(
            escapes
              ? 'The phase record can escape through an alias or argument.'
              : 'The worker has more than one starting phase write.',
          )
          continue
        }
        const steps = statements.slice(index + 1)
        const loopAt = steps.findIndex(ts.isForOfStatement)
        const loop = steps[loopAt]
        if (
          !loop ||
          !ts.isForOfStatement(loop) ||
          loop.awaitModifier ||
          !transparent(loop.expression, marker, provenance)
        ) {
          both('The worker has no supported synchronous iteration.')
          continue
        }
        const before = steps.slice(0, loopAt)
        const awaits = before.flatMap((step, index) => {
          const wait = suspension(step)
          return wait ? [{ index, wait }] : []
        })
        const body = nestedStatements(loop.statement)
        const effectAt = body.findIndex((step) => awaitedStatement(step) !== undefined)
        const effect = body[effectAt]
        const awaited = effect && awaitedStatement(effect)
        const helper =
          awaited && ts.isIdentifier(awaited.call.expression)
            ? provenance.symbol(awaited.call.expression)?.valueDeclaration
            : undefined
        if (!awaited || !functionBody(helper) || helper.parent !== owner.body) {
          both('The iteration has no supported helper target.')
          continue
        }
        const bindings = [worker, cancel, helper].map(({ name }) => name && provenance.symbol(name))
        if (
          bindings.some((binding) => !binding) ||
          !bindingsAreStable(owner.body, new Set(bindings.filter((binding) => !!binding)), provenance)
        ) {
          both('A task, cancel, or helper binding can be changed.')
          continue
        }
        const guarded = checkPrefix(body.slice(0, effectAt), marker, provenance, true, helper)
        if (!guarded) {
          both('The iteration has an opaque guard or prefix.')
          continue
        }
        const route = { loop: at(loop), operation: at(awaited.call), helper: at(helper) }
        function add(path: Path, wait: ts.AwaitExpression, fence: ts.Statement | undefined) {
          const evidence = { ...base, path, ...route, suspension: at(wait) }
          slices.push(
            fence
              ? { ...evidence, status: 'fenced', fence: at(fence) }
              : { ...evidence, status: 'unfenced' },
          )
        }
        if (awaits.length === 1) {
          const [{ index: waitAt, wait }] = awaits
          const beforeWait = before.slice(0, waitAt).every((step) => plain(step, marker, provenance))
          const afterWait = checkPrefix(before.slice(waitAt + 1), marker, provenance, false, helper)
          if (beforeWait && afterWait)
            add('first-iteration', wait.awaited, guarded.fence ?? afterWait.fence)
          else unknown('first-iteration', 'The suspension has an opaque predecessor or successor.')
        } else {
          unknown('first-iteration', 'The worker has no unique supported initial suspension.')
        }
        if (nextIteration(effect, body[effectAt + 1], marker, provenance)) {
          add('next-iteration', awaited.awaited, guarded.fence)
        } else {
          unknown(
            'next-iteration',
            'A normally fulfilled result does not establish a supported retry path.',
          )
        }
      }
    }
  }
  return slices
}
