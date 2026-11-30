import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { createRequire } from 'node:module'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'

const fixture = fileURLToPath(
  new URL('../../packages/eslint-plugin-cordis/test/shared-own-values.fixture.ts', import.meta.url),
)

function only(items, what) {
  assert.equal(items.length, 1, what)
  return items[0]
}

function sourceEvidence() {
  const bytes = readFileSync(fixture)
  const text = bytes.toString('utf8')
  const program = ts.createProgram([fixture], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
    skipLibCheck: true,
    noEmit: true,
    types: ['node'],
  })
  const source = program.getSourceFile(fixture)
  assert.equal(source?.text, text)
  assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
  const checker = program.getTypeChecker()
  const nodes = []
  function visit(node) {
    nodes.push(node)
    ts.forEachChild(node, visit)
  }
  visit(source)
  const lines = text.split('\n')
  function marked(marker, shape) {
    const line = only(
      lines.flatMap((text, index) => (text.trimEnd().endsWith('// ' + marker) ? [index] : [])),
      marker,
    )
    return only(
      nodes.filter(
        (node) =>
          shape(node) && source.getLineAndCharacterOfPosition(node.getStart(source)).line === line,
      ),
      marker + ' statement shape',
    )
  }

  const symbol = (node) => checker.getSymbolAtLocation(node)
  const frames = new Map()
  const slots = new Map()
  const identities = new Map()
  function identity(node) {
    assert.equal(node.getSourceFile(), source)
    if (!identities.has(node)) identities.set(node, identities.size)
    return identities.get(node)
  }
  function binding(name, frame) {
    assert.ok(ts.isIdentifier(name))
    const id = symbol(name)
    assert.ok(id?.valueDeclaration?.name === name && id.declarations?.length === 1)
    assert.ok(ts.isBlock(frame) || ts.isArrowFunction(frame))
    if (!frames.has(frame)) frames.set(frame, frames.size)
    if (!slots.has(id)) slots.set(id, [frames.get(frame), slots.size])
    assert.equal(slots.get(id)[0], frames.get(frame))
    return { id, slot: slots.get(id) }
  }
  function read(node, expected) {
    assert.ok(ts.isIdentifier(node))
    assert.equal(symbol(node), expected.id, 'Exact local value symbol.')
  }
  function local(statement, frame) {
    assert.ok(ts.isVariableStatement(statement) && statement.parent === frame)
    assert.ok(statement.declarationList.flags & ts.NodeFlags.Const)
    const entry = only(statement.declarationList.declarations, 'One immutable local declaration.')
    assert.ok(entry.initializer)
    return { ...binding(entry.name, frame), input: entry.initializer }
  }
  function member(node, expected) {
    assert.ok(ts.isPropertyAccessExpression(node) && !ts.isOptionalChain(node))
    assert.equal(node.name.text, expected)
    return node.expression
  }
  function awaited(node) {
    assert.ok(ts.isAwaitExpression(node))
    return node.expression
  }
  function action(statement, frame) {
    assert.ok(ts.isExpressionStatement(statement) && statement.parent === frame)
    return statement.expression
  }
  function callback(body, label, count) {
    assert.ok(ts.isBlock(body) && ts.isArrowFunction(body.parent))
    const closure = body.parent
    assert.ok(closure.modifiers?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword))
    const call = closure.parent
    assert.ok(ts.isCallExpression(call) && !ts.isOptionalChain(call) && call.arguments.length === 2)
    assert.ok(ts.isStringLiteral(call.arguments[0]))
    assert.equal(call.arguments[0].text, label)
    assert.equal(call.arguments[1], closure)
    assert.equal(
      body.statements.length,
      count,
      'Every statement in the recognized callback is checked.',
    )
    return { path: binding(only(closure.parameters, 'Exact callback parameter.').name, closure) }
  }

  const require = createRequire(import.meta.url)
  const nodePromises = realpathSync(
    join(dirname(require.resolve('@types/node/package.json')), 'fs/promises.d.ts'),
  )
  function promiseSignature(call, name) {
    const declaration = checker.getResolvedSignature(call)?.declaration
    assert.ok(declaration?.name && ts.isIdentifier(declaration.name))
    assert.equal(declaration.name.text, name)
    assert.equal(realpathSync(declaration.getSourceFile().fileName), nodePromises)
    return declaration
  }
  function opened(node, path) {
    assert.ok(
      ts.isCallExpression(node) && !ts.isOptionalChain(node) && ts.isIdentifier(node.expression),
    )
    const imported = only(symbol(node.expression)?.declarations ?? [], 'Exact import alias.')
    assert.ok(ts.isImportSpecifier(imported) && !imported.isTypeOnly)
    assert.equal(imported.parent.parent.isTypeOnly, false)
    const module = imported.parent.parent.parent.moduleSpecifier
    assert.ok(ts.isStringLiteral(module) && module.text === 'node:fs/promises')
    assert.equal((imported.propertyName ?? imported.name).text, 'open')
    promiseSignature(node, 'open')
    assert.equal(node.arguments.length, 2)
    read(node.arguments[0], path)
    assert.ok(ts.isStringLiteral(node.arguments[1]) && node.arguments[1].text === 'r')
    return identity(node)
  }
  function closed(node, owner) {
    assert.ok(ts.isCallExpression(node) && !ts.isOptionalChain(node) && !node.arguments.length)
    read(member(node.expression, 'close'), owner)
    const declaration = promiseSignature(node, 'close')
    assert.ok(ts.isMethodSignature(declaration) && ts.isInterfaceDeclaration(declaration.parent))
    assert.equal(declaration.parent.name.text, 'FileHandle')
    return identity(node)
  }

  function dataRecord(root, key, atom) {
    assert.ok(ts.isObjectLiteralExpression(root.input))
    const outer = only(root.input.properties, 'One outer own-data field.')
    assert.ok(ts.isPropertyAssignment(outer) && ts.isIdentifier(outer.name))
    assert.equal(outer.name.text, 'nested')
    assert.ok(ts.isObjectLiteralExpression(outer.initializer))
    const leaf = only(outer.initializer.properties, 'One nested own-data field.')
    assert.ok(ts.isShorthandPropertyAssignment(leaf) && !leaf.objectAssignmentInitializer)
    assert.equal(leaf.name.text, key)
    assert.equal(checker.getShorthandAssignmentValueSymbol(leaf), atom.id)
    return { outer: identity(root.input), inner: identity(outer.initializer), key }
  }
  function fieldBinding(statement, frame, root, key) {
    assert.ok(ts.isVariableStatement(statement) && statement.parent === frame)
    assert.ok(statement.declarationList.flags & ts.NodeFlags.Const)
    const entry = only(statement.declarationList.declarations, 'One immutable destructure.')
    assert.ok(ts.isObjectBindingPattern(entry.name) && entry.initializer)
    read(member(entry.initializer, 'nested'), root)
    const field = only(entry.name.elements, 'One flat destructured own field.')
    assert.ok(!field.dotDotDotToken && !field.initializer)
    assert.ok(field.propertyName && ts.isIdentifier(field.propertyName))
    assert.equal(field.propertyName.text, key)
    return binding(field.name, frame)
  }
  function constantReturn(statement, value) {
    assert.ok(ts.isReturnStatement(statement) && statement.expression)
    assert.ok(ts.isStringLiteral(statement.expression) && statement.expression.text === value)
  }

  const openStart = marked('open-task', ts.isVariableStatement)
  const openBody = openStart.parent
  const openCallback = callback(openBody, 'open promise', 6)
  const [first, openBox, openFields, openAwait, openedClose, openReturn] = openBody.statements
  assert.equal(first, openStart)
  assert.equal(openAwait, marked('open-join', ts.isVariableStatement))
  const openPending = local(openStart, openBody)
  const openAtom = opened(openPending.input, openCallback.path)
  const openRoot = local(openBox, openBody)
  const openRecord = dataRecord(openRoot, 'pending', openPending)
  const openSaved = fieldBinding(openFields, openBody, openRoot, 'pending')
  const openedHandle = local(openAwait, openBody)
  read(awaited(openedHandle.input), openSaved)
  closed(awaited(action(openedClose, openBody)), openedHandle)
  constantReturn(openReturn, 'done')

  const closeStart = marked('close-handle', ts.isVariableStatement)
  const closeBody = closeStart.parent
  const closeCallback = callback(closeBody, 'close promise', 5)
  const [closeFirst, closeBox, closeAlias, closeFields, protectedBody] = closeBody.statements
  assert.equal(closeFirst, closeStart)
  const closeHandle = local(closeStart, closeBody)
  const handleAtom = opened(awaited(closeHandle.input), closeCallback.path)
  const closeRoot = local(closeBox, closeBody)
  const handleRecord = dataRecord(closeRoot, 'file', closeHandle)
  const alias = local(closeAlias, closeBody)
  read(alias.input, closeRoot)
  const sameHandle = fieldBinding(closeFields, closeBody, alias, 'file')
  assert.ok(
    ts.isTryStatement(protectedBody) && !protectedBody.catchClause && protectedBody.finallyBlock,
  )
  const handled = only(protectedBody.tryBlock.statements, 'One protected borrow.')
  assert.ok(ts.isReturnStatement(handled) && handled.expression)
  const borrow = awaited(handled.expression)
  assert.ok(ts.isCallExpression(borrow) && !ts.isOptionalChain(borrow))
  read(member(borrow.expression, 'readFile'), sameHandle)
  promiseSignature(borrow, 'readFile')
  assert.equal(borrow.arguments.length, 1)
  assert.ok(ts.isStringLiteral(borrow.arguments[0]) && borrow.arguments[0].text === 'utf8')

  const finalizer = protectedBody.finallyBlock
  const [closeCall, closeRecord, pendingFields, closeAwait] = finalizer.statements
  assert.equal(finalizer.statements.length, 4)
  assert.equal(closeCall, marked('close-task', ts.isVariableStatement))
  assert.equal(closeAwait, marked('close-join', ts.isExpressionStatement))
  const pendingClose = local(closeCall, finalizer)
  const closeAtom = closed(pendingClose.input, sameHandle)
  const pendingRoot = local(closeRecord, finalizer)
  const pendingRecord = dataRecord(pendingRoot, 'pending', pendingClose)
  const pendingSaved = fieldBinding(pendingFields, finalizer, pendingRoot, 'pending')
  read(awaited(action(closeAwait, finalizer)), pendingSaved)

  const shadowStart = marked('original-handle', ts.isVariableStatement)
  const shadowBody = shadowStart.parent
  const shadowCallback = callback(shadowBody, 'shadowed handle', 2)
  const [firstOpen, shadowTry] = shadowBody.statements
  assert.equal(firstOpen, shadowStart)
  assert.ok(ts.isTryStatement(shadowTry) && !shadowTry.catchClause && shadowTry.finallyBlock)
  constantReturn(only(shadowTry.tryBlock.statements, 'Only the authored return.'), 'done')
  const [secondOpen, wrongClose] = shadowTry.finallyBlock.statements
  assert.equal(shadowTry.finallyBlock.statements.length, 2)
  assert.equal(secondOpen, marked('shadow-handle', ts.isVariableStatement))
  assert.equal(wrongClose, marked('shadow-close', ts.isExpressionStatement))
  const original = local(shadowStart, shadowBody)
  const shadowed = local(secondOpen, shadowTry.finallyBlock)
  assert.equal(original.id.name, shadowed.id.name)
  assert.notEqual(original.id, shadowed.id)
  const originalAtom = opened(awaited(original.input), shadowCallback.path)
  const shadowAtom = opened(awaited(shadowed.input), shadowCallback.path)
  assert.notEqual(originalAtom, shadowAtom)
  closed(awaited(action(wrongClose, shadowTry.finallyBlock)), shadowed)

  return {
    sourceSha256: createHash('sha256').update(bytes).digest('hex'),
    open: { root: openRoot, record: openRecord, target: openSaved, atom: openAtom },
    handle: { root: closeRoot, record: handleRecord, alias, target: sameHandle, atom: handleAtom },
    close: { root: pendingRoot, record: pendingRecord, target: pendingSaved, atom: closeAtom },
    shadow: { original, shadowed, originalAtom, shadowAtom },
  }
}

function slot({ slot: [frame, binding] }) {
  return '(slot ' + frame + ' ' + binding + ')'
}

function row({ outer, inner, key }, atom) {
  assert.ok(/^[a-z]+$/.test(key))
  return (
    'OwnRecord ' +
    outer +
    ' [("nested", OwnRecord ' +
    inner +
    ' [("' +
    key +
    '", LocalAtom ' +
    atom +
    ')])]'
  )
}

function checks({ sourceSha256, open, handle, close, shadow }) {
  const root = (name, { root, record, atom }) => `
Definition ${name} : Locals (Atom := nat) :=
  fun query => if slot_eq_dec query ${slot(root)} then Some (${row(record, atom)}) else None.
`
  const fields = ({ record, target }) => '[("' + record.key + '", ' + slot(target) + ')]'
  const result = ({ target, atom }) => 'Some [(' + slot(target) + ', LocalAtom ' + atom + ')]'
  return `
(* shared-own-values.fixture.ts, SHA-256 ${sourceSha256} *)
From Stdlib Require Import List String.
Require Import AnalysisEvidence.
Import ListNotations CheckedOwnPaths.
Local Open Scope string_scope.
${root('open_locals', open)}
${root('handle_locals', handle)}
${root('close_locals', close)}
Definition fields_at (locals : Locals (Atom := nat)) source members :=
  match read_own_path locals source ["nested"] with
  | Some value => own_field_bindings value members
  | None => None
  end.

Definition open_promise := fields_at open_locals ${slot(open.root)} ${fields(open)}.
Example original_open_promise_reaches_await : open_promise = ${result(open)}.
Proof. reflexivity. Qed.

Definition close_handle :=
  match bind_alias handle_locals ${slot(handle.alias)} ${slot(handle.root)} [] with
  | Some locals => fields_at locals ${slot(handle.alias)} ${fields(handle)}
  | None => None
  end.
Example original_file_is_used_by_close : close_handle = ${result(handle)}.
Proof. reflexivity. Qed.

Definition close_promise := fields_at close_locals ${slot(close.root)} ${fields(close)}.
Example original_close_promise_reaches_await : close_promise = ${result(close)}.
Proof. reflexivity. Qed.

Example a_different_promise_does_not_supply_the_open_join :
  open_promise <> Some [(${slot(open.target)}, LocalAtom ${close.atom})].
Proof. discriminate. Qed.

Example a_different_promise_does_not_supply_the_close_join :
  close_promise <> Some [(${slot(close.target)}, LocalAtom ${open.atom})].
Proof. discriminate. Qed.

Example a_missing_field_cannot_bind_saved :
  fields_at open_locals ${slot(open.root)} [("missing", ${slot(open.target)})] = None.
Proof. reflexivity. Qed.

Definition shadow_locals : Locals (Atom := nat) :=
  fun query =>
    if slot_eq_dec query ${slot(shadow.original)} then Some (LocalAtom ${shadow.originalAtom})
    else if slot_eq_dec query ${slot(shadow.shadowed)} then Some (LocalAtom ${shadow.shadowAtom})
    else None.
Example a_shadowed_close_cannot_use_the_original_handle :
  read_own_path shadow_locals ${slot(shadow.shadowed)} [] <> Some (LocalAtom ${shadow.originalAtom}).
Proof. discriminate. Qed.
`
}

/**
 * Independently authenticate the bounded authored own-data paths before
 * checking their projection in Rocq. Atom IDs name source occurrences for a
 * single symbolic invocation. The caller supplies the compiled checker.
 * The evidence concerns exact operands, with successful builtin semantics
 * and physical Promise settlement left to their separate host contracts.
 */
export async function verifyOwnPathSource(checkRocq) {
  const evidence = sourceEvidence()
  await checkRocq(checks(evidence))
  return { sourceSha256: evidence.sourceSha256, positive: 3, refused: 4 }
}
