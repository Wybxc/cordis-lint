import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import {
  copyFileSync,
  mkdtempSync,
  readFileSync,
  realpathSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from 'node:fs'
import { createRequire } from 'node:module'
import { tmpdir } from 'node:os'
import { basename, dirname, join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'

const unsupported = Symbol('unrecognized grouped release')
const issued = new WeakSet()
const digest = (bytes) => createHash('sha256').update(bytes).digest('hex')
const require = createRequire(import.meta.url)

function demand(condition) {
  if (!condition) throw unsupported
}

function only(values) {
  demand(values?.length === 1)
  return values[0]
}

function call(node, arity) {
  demand(node && ts.isCallExpression(node) && !ts.isOptionalChain(node))
  demand(node.arguments.length === arity && !node.arguments.some(ts.isSpreadElement))
  return node
}

function identifier(node, name) {
  return node && ts.isIdentifier(node) && (name === undefined || node.text === name)
}

function access(node, name) {
  demand(ts.isPropertyAccessExpression(node) && !ts.isOptionalChain(node) && node.name.text === name)
  return node.expression
}

function hasAsync(node) {
  return node.modifiers?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword)
}

function parameter(callback, index) {
  const item = callback.parameters[index]
  demand(
    item && identifier(item.name) && !item.initializer && !item.dotDotDotToken && !item.questionToken,
  )
  return item.name
}

function constant(block, name) {
  const binding = only(
    block.statements.flatMap((statement) =>
      ts.isVariableStatement(statement) && statement.declarationList.flags & ts.NodeFlags.Const
        ? statement.declarationList.declarations.filter((item) => identifier(item.name, name))
        : [],
    ),
  )
  demand(binding.initializer)
  return binding
}

function returned(body, expected) {
  demand(expected && ts.isReturnStatement(expected) && expected.expression)
  const exits = []
  function visit(node) {
    if (ts.isFunctionLike(node) || ts.isClassLike(node)) return
    if (ts.isReturnStatement(node)) exits.push(node)
    ts.forEachChild(node, visit)
  }
  visit(body)
  demand(only(exits) === expected)
  return expected.expression
}

function ownMethods(record, names) {
  demand(ts.isObjectLiteralExpression(record) && record.properties.length === names.length)
  return names.map((name) =>
    only(
      record.properties.filter((item) => ts.isMethodDeclaration(item) && identifier(item.name, name)),
    ),
  )
}

function readGroup(file, sourceSha256, source, checker) {
  const installed = dirname(realpathSync(require.resolve('cordis-safe')))
  const definitions = realpathSync(join(installed, 'effects/definitions.d.ts'))
  const reactive = realpathSync(join(installed, 'effects/reactive.d.ts'))
  const symbol = (node) => checker.getSymbolAtLocation(node)
  function same(input, binding) {
    const target = symbol(binding)
    demand(identifier(input) && target?.valueDeclaration?.name === binding && symbol(input) === target)
  }
  function declaration(node, name, file, parent) {
    const entry = checker.getResolvedSignature(node)?.declaration
    demand(
      entry &&
        identifier(entry.name, name) &&
        realpathSync(entry.getSourceFile().fileName) === file &&
        (!parent || identifier(entry.parent.name, parent)),
    )
    return entry
  }
  function references(binding) {
    const bySymbol = symbol(binding)
    demand(bySymbol?.valueDeclaration?.name === binding)
    const result = []
    function visit(node) {
      demand(!identifier(node, 'eval') && !identifier(node, 'arguments') && !ts.isWithStatement(node))
      if (
        identifier(node, binding.text) &&
        (ts.isShorthandPropertyAssignment(node.parent)
          ? checker.getShorthandAssignmentValueSymbol(node.parent)
          : symbol(node)) === bySymbol
      ) {
        result.push(node)
      }
      ts.forEachChild(node, visit)
    }
    visit(source)
    return result
  }

  const component = call(constant(source, 'Grouped').initializer, 2)
  demand(identifier(component.expression))
  const imported = symbol(component.expression)
  const named = only(imported?.declarations)
  demand(
    ts.isImportSpecifier(named) &&
      !named.isTypeOnly &&
      identifier(named.propertyName ?? named.name, 'defineComponent'),
  )
  const importClause = named.parent.parent
  const specifier = importClause.parent.moduleSpecifier
  demand(!importClause.isTypeOnly && ts.isStringLiteral(specifier) && specifier.text === 'cordis-safe')
  demand(
    checker.getAliasedSymbol(imported).valueDeclaration ===
      declaration(component, 'defineComponent', definitions),
  )

  const activation = component.arguments[1]
  demand(
    ts.isArrowFunction(activation) && ts.isBlock(activation.body) && activation.parameters.length === 2,
  )
  const [activationStatement] = activation.body.statements
  demand(activationStatement && ts.isExpressionStatement(activationStatement))
  const derive = call(activationStatement.expression, 3)
  same(access(derive.expression, 'derive'), parameter(activation, 0))
  declaration(derive, 'derive', definitions, 'ActivationScope')
  demand(ts.isArrayLiteralExpression(derive.arguments[0]) && derive.arguments[0].elements.length === 2)
  same(derive.arguments[1], constant(source, 'PromptIndex').name)

  const build = derive.arguments[2]
  demand(
    ts.isArrowFunction(build) &&
      hasAsync(build) &&
      ts.isBlock(build.body) &&
      build.parameters.length === 2,
  )
  const attempt = parameter(build, 1)
  const index = constant(build.body, 'index')
  demand(ts.isAwaitExpression(index.initializer))
  const scopeCall = call(index.initializer.expression, 1)
  same(access(scopeCall.expression, 'acquire'), attempt)
  declaration(scopeCall, 'acquire', reactive, 'DerivationScope')
  for (const reference of references(attempt).filter((node) => node !== attempt)) {
    demand(access(reference.parent, 'acquire') === reference)
    demand(call(reference.parent.parent, 1).expression === reference.parent)
  }

  const driver = scopeCall.arguments[0]
  const [acquireEntry, releaseEntry] = ownMethods(driver, ['acquire', 'release'])
  demand(
    hasAsync(acquireEntry) &&
      !acquireEntry.asteriskToken &&
      acquireEntry.parameters.length === 1 &&
      acquireEntry.body,
  )
  demand(
    hasAsync(releaseEntry) &&
      !releaseEntry.asteriskToken &&
      releaseEntry.parameters.length === 1 &&
      releaseEntry.body,
  )
  const owned = constant(acquireEntry.body, 'owned')
  demand(ts.isAwaitExpression(owned.initializer))
  const manufacture = call(owned.initializer.expression, 4)
  const factoryName = manufacture.expression
  demand(identifier(factoryName, 'openIndex'))
  const factory = symbol(factoryName)?.valueDeclaration
  demand(
    factory &&
      ts.isFunctionDeclaration(factory) &&
      factory.parent === source &&
      hasAsync(factory) &&
      !factory.asteriskToken &&
      factory.body,
  )
  same(factoryName, factory.name)
  for (const reference of references(factory.name).filter((node) => node !== factory.name)) {
    demand(call(reference.parent, 4).expression === reference)
  }
  const transfer = returned(acquireEntry.body, acquireEntry.body.statements.at(-1))
  same(transfer, owned.name)
  demand(references(owned.name).every((node) => node === owned.name || node === transfer))
  demand(acquireEntry.body.statements[0] === owned.parent.parent)

  const factoryTry = factory.body.statements.at(-1)
  demand(
    factoryTry && ts.isTryStatement(factoryTry) && factoryTry.catchClause && !factoryTry.finallyBlock,
  )
  const record = returned(factory.body, factoryTry.tryBlock.statements.at(-1))
  const failed = factoryTry.catchClause.block.statements.at(-1)
  demand(failed && ts.isThrowStatement(failed))
  const [read, operation] = ownMethods(record, ['read', 'close'])
  demand(
    hasAsync(operation) &&
      !operation.asteriskToken &&
      operation.parameters.length === 0 &&
      operation.body,
  )
  function noReceiver(node) {
    demand(node.kind !== ts.SyntaxKind.ThisKeyword)
    ts.forEachChild(node, noReceiver)
  }
  noReceiver(read)
  for (const reference of references(index.name).filter((node) => node !== index.name)) {
    const member = reference.parent
    const key = member.name?.text
    if (key === 'read') {
      demand(access(member, 'read') === reference && call(member.parent, 0).expression === member)
    } else {
      demand(
        access(member, 'close') === reference &&
          ts.isPropertyAssignment(member.parent) &&
          identifier(member.parent.name, 'close') &&
          member.parent.initializer === member,
      )
    }
  }

  const protectedBody = only(releaseEntry.body.statements)
  demand(ts.isTryStatement(protectedBody) && !protectedBody.catchClause && protectedBody.finallyBlock)
  const guardedRead = only(protectedBody.tryBlock.statements)
  demand(ts.isIfStatement(guardedRead) && !guardedRead.elseStatement)
  const manifest = constant(build.body, 'manifest')
  same(guardedRead.expression, manifest.name)
  demand(ts.isExpressionStatement(guardedRead.thenStatement))
  const compare = call(guardedRead.thenStatement.expression, 2)
  demand(identifier(access(compare.expression, 'deepEqual'), 'assert'))
  demand(ts.isAwaitExpression(compare.arguments[0]))
  const protectedRead = call(compare.arguments[0].expression, 0)
  same(access(protectedRead.expression, 'read'), manifest.name)
  same(access(compare.arguments[1], 'sections'), constant(build.body, 'rendered').name)

  const close = only(protectedBody.finallyBlock.statements)
  demand(ts.isExpressionStatement(close))
  const consumed = close.expression
  demand(ts.isAwaitExpression(consumed) || ts.isVoidExpression(consumed))
  const joined = ts.isAwaitExpression(consumed)
  const boundary = joined ? consumed : close
  const site = call(consumed.expression, 0)
  const receiver = access(site.expression, 'close')
  const releaseParameter = parameter(releaseEntry, 0)
  same(receiver, releaseParameter)
  demand(references(releaseParameter).every((node) => node === releaseParameter || node === receiver))
  demand(checker.getResolvedSignature(site)?.declaration === operation)

  function range(node) {
    const start = source.getLineAndCharacterOfPosition(node.getStart(source))
    const end = source.getLineAndCharacterOfPosition(node.getEnd())
    return Object.freeze({
      file,
      line: start.line + 1,
      column: start.character + 1,
      endLine: end.line + 1,
      endColumn: end.character + 1,
    })
  }
  function offset(node) {
    return Object.freeze({
      start: Buffer.byteLength(source.text.slice(0, node.getStart(source))),
      end: Buffer.byteLength(source.text.slice(0, node.getEnd())),
    })
  }
  return Object.freeze({
    file,
    sourceSha256,
    disposition: joined ? 'joined' : 'detached',
    scopeCall: range(scopeCall),
    acquireEntry: range(acquireEntry),
    releaseEntry: range(releaseEntry),
    factory: range(factory),
    operation: range(operation),
    site: range(site),
    boundary: range(boundary),
    offsets: Object.freeze({
      driver: offset(driver),
      site: offset(site),
      boundary: offset(boundary),
      receiver: offset(receiver),
      member: offset(site.expression.name),
    }),
  })
}

/** Independently check the reviewed grouped Agent Harness source slice. */
export function inspectManagedReleaseSource(filename) {
  const file = resolve(filename)
  const bytes = readFileSync(file)
  const sourceSha256 = digest(bytes)
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    lib: ['lib.es2024.d.ts'],
    strict: true,
    skipLibCheck: true,
    noEmit: true,
    allowImportingTsExtensions: true,
    types: ['node'],
  })
  const source = program.getSourceFile(file)
  if (!source || !bytes.equals(Buffer.from(source.text)) || ts.getPreEmitDiagnostics(program).length)
    return
  try {
    const witness = readGroup(file, sourceSha256, source, program.getTypeChecker())
    assert.equal(
      digest(readFileSync(file)),
      sourceSha256,
      'Grouped source changed during authentication.',
    )
    issued.add(witness)
    return witness
  } catch (cause) {
    if (cause !== unsupported) throw cause
  }
}

/** The analyzer report is corroboration after authentication, never a source of identities. */
export function assertManagedReleaseEvidence(witness, obligation) {
  assert.ok(witness && issued.has(witness), 'Use an independently authenticated source witness.')
  assert.equal(
    digest(readFileSync(witness.file)),
    witness.sourceSha256,
    'Grouped source changed after authentication.',
  )
  assert.equal(obligation.check, 'resource-release-completion')
  assert.equal(obligation.phase, 'derivation-scope')
  assert.equal(obligation.conditionalOn, 'managed-release-admitted')
  assert.equal(obligation.verdict, witness.disposition === 'joined' ? 'verified' : 'refuted')
  const { evidence, file, line, column, endLine, endColumn } = obligation
  assert.deepEqual({ file, line, column, endLine, endColumn }, witness.releaseEntry)
  assert.equal(evidence.kind, 'resource-release-completion')
  assert.deepEqual(evidence.assumptions, [
    'standard-js-intrinsics',
    'standard-promise-intrinsics',
    'stable-own-lease-method',
    ...(witness.disposition === 'detached' ? ['release-site-reached'] : []),
  ])
  assert.equal(evidence.disposition, witness.disposition)
  for (const name of [
    'scopeCall',
    'acquireEntry',
    'releaseEntry',
    'factory',
    'operation',
    'site',
    'boundary',
  ]) {
    assert.deepEqual(evidence[name], witness[name], name)
  }
  return witness
}

/** Check failure controls without modifying the reviewed application's source. */
export function verifyManagedReleaseSourceControls(witness, obligation) {
  assertManagedReleaseEvidence(witness, obligation)
  const shifted = { ...obligation.evidence.site, column: obligation.evidence.site.column + 1 }
  assert.throws(
    () =>
      assertManagedReleaseEvidence(witness, {
        ...obligation,
        evidence: { ...obligation.evidence, site: shifted },
      }),
    /site/,
  )
  assert.throws(
    () => assertManagedReleaseEvidence({ ...witness, sourceSha256: '0'.repeat(64) }, obligation),
    /independently authenticated/,
  )

  const work = mkdtempSync(join(tmpdir(), 'cordis-release-source-controls-'))
  try {
    const staged = join(work, basename(witness.file))
    const domain = 'prompt-publication-domain.ts'
    copyFileSync(join(dirname(witness.file), domain), join(work, domain))
    writeFileSync(join(work, 'package.json'), '{"type":"module"}')
    symlinkSync(
      fileURLToPath(new URL('../../node_modules', import.meta.url)),
      join(work, 'node_modules'),
      'junction',
    )
    const bytes = readFileSync(witness.file)
    const { start, end } = witness.offsets.boundary
    const variant = (replacement) =>
      Buffer.concat([bytes.subarray(0, start), Buffer.from(replacement), bytes.subarray(end)])

    writeFileSync(staged, bytes)
    const before = inspectManagedReleaseSource(staged)
    assert.equal(before?.sourceSha256, witness.sourceSha256)
    const detached = variant('void owned.close()')
    writeFileSync(staged, detached)
    assert.throws(
      () => assertManagedReleaseEvidence(before, obligation),
      /changed after authentication/,
    )
    const after = inspectManagedReleaseSource(staged)
    assert.equal(after?.disposition, 'detached')
    assert.equal(after.sourceSha256, digest(detached))
    assert.equal(
      detached.subarray(after.offsets.site.start, after.offsets.site.end).toString(),
      'owned.close()',
    )

    writeFileSync(staged, Buffer.concat([Buffer.from('// 证据\n'), bytes]))
    const multibyte = inspectManagedReleaseSource(staged)
    assert.equal(multibyte?.disposition, witness.disposition)
    assert.equal(
      multibyte.offsets.site.start,
      witness.offsets.site.start + Buffer.byteLength('// 证据\n'),
    )

    const unsupportedShapes = ['await index.close()', 'if (manifest) await owned.close()']
    for (const replacement of unsupportedShapes) {
      writeFileSync(staged, variant(replacement))
      assert.equal(inspectManagedReleaseSource(staged), undefined, replacement)
    }
    return 3 + unsupportedShapes.length
  } finally {
    rmSync(work, { recursive: true, force: true })
  }
}
