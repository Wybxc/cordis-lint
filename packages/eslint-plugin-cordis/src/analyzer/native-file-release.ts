import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { literalTruth, unwrap } from './effects-reachability.js'
import {
  immutableDeclaration,
  runtimeClassBase,
  staticMember,
  valueSymbol,
} from './lifecycle-value-flow.js'
import type { NativeProvenance } from './native-provenance.js'
import { localFileWorkCompletion } from './native-file-work.js'
import { type PlainRecordSyntax, simpleBindings } from './plain-record.js'

export type FileRelease =
  | { readonly disposition: 'unresolved' | 'missing-close'; readonly boundary: ts.Node }
  | {
      readonly disposition: 'joined-close' | 'detached-close'
      readonly boundary: ts.Node
      readonly close: ts.CallExpression
    }
  | {
      readonly disposition: 'wrong-handle'
      readonly boundary: ts.Node
      readonly close: ts.CallExpression
      readonly otherAcquisition: ts.CallExpression
    }

interface ReleaseSyntax {
  readonly provenance: NativeProvenance
  readonly records: PlainRecordSyntax
  readonly openedFile: (expression: ts.Expression) => ts.CallExpression | undefined
}

type FileValue = 'literal' | { readonly kind: 'file'; readonly open: ts.CallExpression } | FileRecord
interface FileRecord {
  readonly kind: 'record'
  readonly fields: ReadonlyMap<string, FileValue>
}

type Attempt = {
  readonly call: ts.CallExpression
  readonly value: Extract<FileValue, { kind: 'file' }>
  readonly joined: boolean
  readonly boundary: ts.Node
}

function unresolved(boundary: ts.Node): FileRelease {
  return { disposition: 'unresolved', boundary }
}

export function inFileHandle(call: ts.CallExpression, provenance: NativeProvenance): boolean {
  const signature = provenance.checker.getResolvedSignature(call)?.declaration
  const container = signature?.parent
  return (
    !!container &&
    (ts.isInterfaceDeclaration(container) || ts.isClassDeclaration(container)) &&
    container.name?.text === 'FileHandle' &&
    provenance.fromPackage(signature, '@types/node')
  )
}

/** Track exact handle identity and the completion of the canonical inverse. */
export function fileReleaseAfter(
  name: ts.Identifier,
  acquisition: ts.CallExpression,
  earlier: readonly ts.Node[],
  source: { readonly statements: readonly ts.Statement[] } | { readonly returned: ts.Expression },
  syntax: ReleaseSyntax,
  ownerKey?: string,
): FileRelease {
  const { provenance, records, openedFile } = syntax
  const binding = valueSymbol(name, provenance)
  if (!binding) return unresolved(name)
  let fuel = 2048
  const file = { kind: 'file', open: acquisition } as const
  const owner: FileValue = ownerKey ? { kind: 'record', fields: new Map([[ownerKey, file]]) } : file
  const aliases = new Map<ts.Symbol, FileValue>([[binding, owner]])

  const unsupportedUse = (node: ts.Node, permitsBorrow: boolean, depth = 0): ts.Node | undefined => {
    if (--fuel < 0 || depth > 96 || ts.isWithStatement(node)) return node
    if (ts.isTypeNode(node)) {
      const base = runtimeClassBase(node)
      return base && unsupportedUse(base, permitsBorrow, depth + 1)
    }
    if (ts.isIdentifier(node)) {
      if (node.text === 'eval') return node
      const symbol = valueSymbol(node, provenance)
      const value = symbol && aliases.get(symbol)
      if (value && value !== 'literal') {
        if (!permitsBorrow) return node
        let read: ts.Expression = node
        while (ts.isExpression(read.parent) && unwrap(read.parent) === node) read = read.parent
        while (ts.isExpression(read.parent)) {
          const field = staticMember(read.parent)
          if (!field || field.base !== read) break
          const selected = resolve(read)
          if (selected && selected !== 'literal' && selected.kind === 'record') {
            read = read.parent
          } else if (
            selected &&
            selected !== 'literal' &&
            selected.kind === 'file' &&
            ['read', 'readFile', 'stat'].includes(field.key) &&
            ts.isCallExpression(read.parent.parent) &&
            read.parent.parent.expression === read.parent &&
            !ts.isOptionalChain(read.parent.parent) &&
            inFileHandle(read.parent.parent, provenance)
          ) {
            return
          } else return node
        }
        if (resolve(read) !== 'literal') return node
      }
    }
    const localBorrow = permitsBorrow && !ts.isFunctionLike(node) && !ts.isClassLike(node)
    return ts.forEachChild(node, (child) => unsupportedUse(child, localBorrow, depth + 1))
  }

  function resolve(input: ts.Expression, depth = 0): FileValue | undefined {
    if (--fuel < 0 || depth > 16) return
    const node = unwrap(input)
    if (literalTruth(node) !== undefined) return 'literal'
    if (ts.isIdentifier(node)) {
      const symbol = valueSymbol(node, provenance)
      return symbol && aliases.get(symbol)
    }
    const field = staticMember(node)
    if (field) {
      const object = resolve(field.base, depth + 1)
      if (object !== 'literal' && object?.kind === 'record') return object.fields.get(field.key)
    }
    const discovered = ts.isObjectLiteralExpression(node) && records.fields(node)
    if (discovered) {
      const fields = new Map<string, FileValue>()
      for (const { key, input } of discovered) {
        const value = resolve(input, depth + 1)
        if (!value) return
        fields.set(key, value)
      }
      return { kind: 'record', fields }
    }
  }

  const bind = (name: ts.BindingName, value: FileValue, prefix: readonly ts.Node[]): boolean => {
    if (ts.isIdentifier(name)) {
      const symbol = valueSymbol(name, provenance)
      if (!symbol || aliases.has(symbol)) return false
      aliases.set(symbol, value)
      return value === 'literal' || prefix.every((node) => !unsupportedUseOnly(node, symbol))
    }
    if (value === 'literal' || value.kind !== 'record') return false
    return (
      simpleBindings(name)?.every(({ key, name }) => {
        const field = value.fields.get(key)
        return field !== undefined && bind(name, field, prefix)
      }) === true
    )
  }

  function unsupportedUseOnly(node: ts.Node, target: ts.Symbol, depth = 0): boolean {
    if (--fuel < 0 || depth > 96 || ts.isWithStatement(node)) return true
    if (ts.isTypeNode(node)) {
      const base = runtimeClassBase(node)
      return !!base && unsupportedUseOnly(base, target, depth + 1)
    }
    if (ts.isIdentifier(node)) {
      if (node.text === 'eval' || valueSymbol(node, provenance) === target) return true
    }
    return (
      ts.forEachChild(node, (child) =>
        unsupportedUseOnly(child, target, depth + 1) ? true : undefined,
      ) === true
    )
  }

  const close = (input: ts.Expression, boundary: ts.Node, returned = false): Attempt | undefined => {
    const node = unwrap(input)
    const awaited = ts.isAwaitExpression(node)
    const call = awaited || ts.isVoidExpression(node) ? unwrap(node.expression) : node
    if (!ts.isCallExpression(call) || call.arguments.length || ts.isOptionalChain(call)) return
    const field = staticMember(unwrap(call.expression))
    if (field?.key !== 'close') return
    const value = resolve(field.base)
    if (value === 'literal' || value?.kind !== 'file' || !inFileHandle(call, provenance)) return
    return { call, value, boundary, joined: awaited || (returned && !ts.isVoidExpression(node)) }
  }

  const finish = (attempt: Attempt | undefined, boundary: ts.Node): FileRelease => {
    if (!attempt) return { disposition: 'missing-close', boundary }
    if (attempt.value.open !== acquisition) {
      return {
        disposition: 'wrong-handle',
        boundary,
        close: attempt.call,
        otherAcquisition: attempt.value.open,
      }
    }
    return { disposition: 'detached-close', boundary, close: attempt.call }
  }

  // A refusal inferred through finally requires a known path into it. An
  // opaque protected body may diverge, so its finalizer alone is no witness.
  const reachesFinally = (block: ts.Block): boolean => {
    for (const statement of block.statements) {
      if (ts.isReturnStatement(statement) || ts.isThrowStatement(statement)) {
        return !statement.expression || resolve(statement.expression) === 'literal'
      }
      if (!ts.isEmptyStatement(statement)) return false
    }
    return true
  }

  const find = (
    statements: readonly ts.Statement[],
    prefix: readonly ts.Node[],
    mayExitBeforeClose = false,
  ): FileRelease => {
    let attempt: Attempt | undefined
    for (const [index, statement] of statements.entries()) {
      if (--fuel < 0 || index >= 64) return unresolved(statement)
      const after = statements.slice(index + 1)
      const before = [...prefix, ...statements.slice(0, index)]
      if (ts.isVariableStatement(statement) && statement.declarationList.declarations.length === 1) {
        const [declaration] = statement.declarationList.declarations
        if (!immutableDeclaration(declaration) || !declaration.initializer) return unresolved(statement)
        const input = declaration.initializer
        const value = resolve(input)
        if (value && bind(declaration.name, value, before)) continue
        const other = openedFile(input)
        if (other && bind(declaration.name, { kind: 'file', open: other }, before)) {
          mayExitBeforeClose = true
          continue
        }
        const closing = close(input, statement)
        if (closing) {
          if (!closing.joined) {
            if (!ts.isIdentifier(declaration.name)) return unresolved(statement)
            const closingBinding = valueSymbol(declaration.name, provenance)
            if (!closingBinding || before.some((node) => unsupportedUseOnly(node, closingBinding))) {
              return unresolved(statement)
            }
          }
          const use = closing.joined
            ? undefined
            : localFileWorkCompletion(
                declaration,
                'job',
                after,
                provenance,
                () => false,
                () => false,
              )
          if (
            closing.value.open === acquisition &&
            (closing.joined || use?.kind === 'returned' || use?.kind === 'awaited')
          ) {
            if (mayExitBeforeClose) return unresolved(statement)
            return { disposition: 'joined-close', close: closing.call, boundary: use?.at ?? statement }
          }
          if (use?.kind === 'discarded') return finish(closing, use.at)
        }
        return unresolved(statement)
      }
      if (ts.isTryStatement(statement) && statement.finallyBlock) {
        const openUse =
          unsupportedUse(statement.tryBlock, true) ||
          (statement.catchClause && unsupportedUse(statement.catchClause, true))
        if (openUse) return unresolved(openUse)
        const release = find(statement.finallyBlock.statements, before, mayExitBeforeClose)
        if (release.disposition === 'joined-close' || release.disposition === 'unresolved')
          return release
        if (
          reachesFinally(statement.tryBlock) &&
          !statement.catchClause &&
          after.every(
            (item) =>
              ts.isReturnStatement(item) &&
              (!item.expression || resolve(item.expression) === 'literal'),
          )
        ) {
          return release
        }
        return unresolved(statement)
      }
      if (ts.isExpressionStatement(statement) || ts.isReturnStatement(statement)) {
        const returns = ts.isReturnStatement(statement)
        const input = statement.expression
        const current = input && close(input, statement, returns)
        if (current?.value.open === acquisition && current.joined) {
          if (mayExitBeforeClose) return unresolved(statement)
          return { disposition: 'joined-close', close: current.call, boundary: statement }
        }
        if (current) {
          if (!attempt || current.value.open === acquisition) attempt = current
          if (returns) return finish(attempt, statement)
          continue
        }
        if (!input || resolve(input) === 'literal') {
          if (returns) return finish(attempt, statement)
          continue
        }
      }
      if (ts.isThrowStatement(statement) && resolve(statement.expression) === 'literal') {
        return finish(attempt, statement)
      }
      return unresolved(statement)
    }
    return finish(attempt, statements.at(-1) ?? acquisition)
  }

  const prior = earlier.find((node) => unsupportedUseOnly(node, binding))
  if (prior) return unresolved(prior)
  if ('statements' in source) return find(source.statements, earlier)
  const attempt = close(source.returned, source.returned, true)
  if (attempt?.value.open === acquisition && attempt.joined) {
    return { disposition: 'joined-close', close: attempt.call, boundary: source.returned }
  }
  return attempt ? finish(attempt, source.returned) : unresolved(source.returned)
}

export function ordinaryParameters(parameters: readonly ts.ParameterDeclaration[]): boolean {
  return parameters.every(
    ({ name, initializer, dotDotDotToken }) =>
      ts.isIdentifier(name) && name.text !== 'this' && !initializer && !dotDotDotToken,
  )
}

export function returnValue(body: ts.ConciseBody): ts.Expression | undefined {
  if (!ts.isBlock(body)) return body
  const [statement] = body.statements
  if (body.statements.length === 1 && ts.isReturnStatement(statement)) return statement.expression
}

/** Match a fresh lease with a private file and closed methods that only borrow it. */
function fileLeaseKey(
  input: ts.Expression,
  file: ts.Identifier,
  provenance: NativeProvenance,
): string | undefined {
  const object = unwrap(input)
  if (!ts.isObjectLiteralExpression(object)) return
  const binding = valueSymbol(file, provenance)
  if (!binding) return
  const fields = new Set<string>()
  let selected: string | undefined
  for (const member of object.properties) {
    if (!member.name || !(ts.isIdentifier(member.name) || ts.isStringLiteral(member.name))) return
    const key = member.name.text
    if (key === '__proto__' || fields.has(key)) return
    fields.add(key)
    const input =
      ts.isShorthandPropertyAssignment(member) && !member.objectAssignmentInitializer
        ? member.name
        : ts.isPropertyAssignment(member)
          ? unwrap(member.initializer)
          : undefined
    if (input && ts.isIdentifier(input) && valueSymbol(input, provenance) === binding) {
      if (selected) return
      selected = key
      continue
    }
    if (input && literalTruth(input) !== undefined) continue
    // Using a receiver-free arrow prevents a business operation from replacing
    // the lease's private field before the runtime invokes release.
    if (!input || !ts.isArrowFunction(input) || !ordinaryParameters(input.parameters)) return
    const returned = returnValue(input.body)
    if (!returned) return
    const value = unwrap(returned)
    const call = ts.isAwaitExpression(value) ? unwrap(value.expression) : value
    if (!ts.isCallExpression(call) || ts.isOptionalChain(call)) return
    const memberCall = staticMember(unwrap(call.expression))
    if (!memberCall || !['read', 'readFile', 'stat'].includes(memberCall.key)) return
    const receiver = unwrap(memberCall.base)
    if (
      !ts.isIdentifier(receiver) ||
      valueSymbol(receiver, provenance) !== binding ||
      !inFileHandle(call, provenance)
    )
      return
    for (const argument of call.arguments) {
      const value = unwrap(argument)
      if (literalTruth(value) !== undefined) continue
      if (
        !ts.isIdentifier(value) ||
        !input.parameters.some(
          (parameter) => parameter === valueSymbol(value, provenance)?.valueDeclaration,
        )
      )
        return
    }
  }
  return selected
}

/** Read the own operations of the literal driver before any effects. */
export function inlineResourceDriver(input: ts.Expression) {
  const definition = unwrap(input)
  if (!ts.isObjectLiteralExpression(definition) || definition.properties.length !== 2) return
  let acquire: Callback | undefined
  let release: Callback | undefined
  let handle: ts.Identifier | undefined
  let signal: ts.Identifier | undefined
  for (const member of definition.properties) {
    if (!member.name || !(ts.isIdentifier(member.name) || ts.isStringLiteral(member.name))) return
    const operation = ts.isPropertyAssignment(member) ? unwrap(member.initializer) : member
    if (
      !(
        ts.isMethodDeclaration(operation) ||
        ts.isArrowFunction(operation) ||
        ts.isFunctionExpression(operation)
      ) ||
      ('asteriskToken' in operation && operation.asteriskToken) ||
      !ordinaryParameters(operation.parameters) ||
      !operation.body
    )
      return
    if (member.name.text === 'acquire') {
      if (acquire || operation.parameters.length > 1) return
      acquire = operation
      const name = operation.parameters[0]?.name
      if (name && ts.isIdentifier(name)) signal = name
    } else if (member.name.text === 'release') {
      if (release || operation.parameters.length !== 1) return
      const name = operation.parameters[0].name
      if (!ts.isIdentifier(name)) return
      handle = name
      release = operation
    } else return
  }
  if (!acquire?.body || !release?.body || !handle) return
  return {
    acquire: acquire.body,
    release: release.body,
    acquireEntry: acquire,
    releaseEntry: release,
    handle,
    signal,
  }
}

/** Match exact native acquisition and release through two own driver operations. */
export function directFileDriver(
  input: ts.Expression,
  authenticOpen: (input: ts.Expression) => ts.CallExpression | undefined,
  provenance: NativeProvenance,
) {
  const driver = inlineResourceDriver(input)
  if (!driver) return
  const { acquire, release, handle } = driver
  const value = returnValue(acquire)
  if (value) {
    const returned = unwrap(value)
    const acquisition = authenticOpen(ts.isAwaitExpression(returned) ? returned.expression : returned)
    if (acquisition) return { acquisition, handle, release }
  }
  if (!ts.isBlock(acquire) || acquire.statements.length !== 2) return
  const [initialize, transfer] = acquire.statements
  if (
    !ts.isVariableStatement(initialize) ||
    initialize.declarationList.declarations.length !== 1 ||
    !ts.isReturnStatement(transfer) ||
    !transfer.expression
  )
    return
  const [declaration] = initialize.declarationList.declarations
  if (
    !immutableDeclaration(declaration) ||
    !ts.isIdentifier(declaration.name) ||
    !declaration.initializer
  )
    return
  const awaited = unwrap(declaration.initializer)
  if (!ts.isAwaitExpression(awaited)) return
  const acquisition = authenticOpen(awaited.expression)
  if (!acquisition) return
  const ownerKey = fileLeaseKey(transfer.expression, declaration.name, provenance)
  if (ownerKey) return { acquisition, handle, release, ownerKey }
}
