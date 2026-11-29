import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { mkdirSync, readFileSync, realpathSync, symlinkSync, writeFileSync } from 'node:fs'
import { registerHooks } from 'node:module'
import { dirname, join } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import ts from 'typescript'
import { wireDirectLifecycle } from './direct-lifecycle.mjs'

const workspace = fileURLToPath(new URL('../../', import.meta.url))

export function one(items, reason) {
  assert.equal(items.length, 1, reason)
  return items[0]
}

const digest = (bytes) => createHash('sha256').update(bytes).digest('hex')

function occurrence(source, node) {
  const offset = node.getStart(source)
  const { line, character } = source.getLineAndCharacterOfPosition(offset)
  return { file: source.fileName, offset, line: line + 1, column: character + 1 }
}

function fixtureExport(source, name) {
  const declarations = source.statements.flatMap((statement) =>
    ts.isVariableStatement(statement) &&
    statement.modifiers?.some(({ kind }) => kind === ts.SyntaxKind.ExportKeyword)
      ? statement.declarationList.declarations.filter(
          (declaration) => ts.isIdentifier(declaration.name) && declaration.name.text === name,
        )
      : [],
  )
  return one(declarations, 'One definition for each fixture export.')
}

/** Compile this reviewed fixture's exact sources and check every emitted entry import. */
export async function compileSourceFixture(folder, fixtures, inspectAsyncSourceWitness) {
  assert.equal(folder, realpathSync(folder))
  const entry = join(folder, 'app.ts')
  const outDir = join(folder, 'output')
  const library = (ext) => realpathSync(join(workspace, 'packages/cordis-safe/lib/index.' + ext))
  const runtimeURL = pathToFileURL(library('js')).href
  const inputs = Object.entries(fixtures).map(([name, { file, imports }]) => {
    assert.match(name, /^[a-z-]+\.ts$/)
    const bytes = readFileSync(file)
    const staged = join(folder, name)
    writeFileSync(staged, bytes, { flag: 'wx' })
    return { name, staged, imports, sha256: digest(bytes) }
  })
  writeFileSync(join(folder, 'package.json'), '{"type":"module"}\n', { flag: 'wx' })
  symlinkSync(join(workspace, 'node_modules'), join(folder, 'node_modules'), 'junction')
  const options = {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    lib: ['lib.es2024.d.ts'],
    rootDir: folder,
    outDir,
    strict: true,
    types: ['node'],
    noEmitOnError: true,
    rewriteRelativeImportExtensions: true,
  }
  const program = ts.createProgram(
    inputs.map(({ staged }) => staged),
    options,
  )
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map(({ code, messageText }) => [code, messageText]),
    [],
  )
  const localNames = new Set(inputs.map(({ name }) => './' + name))
  for (const { staged, imports, sha256 } of inputs) {
    const source = program.getSourceFile(staged)
    assert.ok(source)
    assert.equal(digest(source.text), sha256)
    assert.equal(digest(readFileSync(staged)), sha256)
    const references = ts.preProcessFile(source.text)
    assert.deepEqual(
      references.importedFiles.map(({ fileName }) => fileName),
      imports,
    )
    assert.deepEqual(references.referencedFiles, [])
    assert.deepEqual(references.typeReferenceDirectives, [])
    assert.deepEqual(references.libReferenceDirectives, [])
    for (const name of imports.filter((name) => !name.startsWith('node:'))) {
      const expected = name === 'cordis-safe' ? library('d.ts') : join(folder, name)
      assert.ok(name === 'cordis-safe' || localNames.has(name), 'Unpinned compiler import ' + name)
      const declared = ts.resolveModuleName(name, staged, options, ts.sys).resolvedModule
      assert.equal(realpathSync(declared.resolvedFileName), expected)
    }
  }

  const modulePath = (name) => join(outDir, name.replace(/\.ts$/, '.js'))
  const runtimeImports = new Map(
    inputs.map(({ name, imports }) => [
      pathToFileURL(modulePath(name)).href,
      new Map(
        imports.map((specifier) => {
          if (specifier.startsWith('node:')) return [specifier, specifier]
          if (specifier === 'cordis-safe') return [specifier, runtimeURL]
          return [specifier.replace(/\.ts$/, '.js'), pathToFileURL(modulePath(specifier)).href]
        }),
      ),
    ]),
  )
  const outputs = new Map()
  const result = program.emit(undefined, (filename, data) => {
    mkdirSync(dirname(filename), { recursive: true })
    writeFileSync(filename, data, { flag: 'wx' })
    const url = pathToFileURL(filename).href
    assert.ok(runtimeImports.has(url), 'Unexpected compiler output ' + filename)
    outputs.set(url, digest(data))
  })
  assert.equal(result.emitSkipped, false)
  assert.equal(outputs.size, inputs.length)
  const loadedOutputs = new Set()
  const hook = registerHooks({
    resolve(specifier, context, next) {
      const resolved = next(specifier, context)
      const imports = runtimeImports.get(context.parentURL)
      if (imports) {
        assert.ok(imports.has(specifier), 'Unpinned runtime import ' + specifier)
        assert.equal(resolved.url, imports.get(specifier), 'Runtime module identity changed.')
      }
      return resolved
    },
    load(url, context, next) {
      if (!outputs.has(url)) return next(url, context)
      const source = readFileSync(fileURLToPath(url))
      assert.equal(digest(source), outputs.get(url), 'Emitted module bytes changed.')
      loadedOutputs.add(url)
      return { format: 'module', source, shortCircuit: true }
    },
  })
  const entryURL = pathToFileURL(modulePath('app.ts')).href
  const modules = Object.create(null)
  try {
    modules['app.ts'] = await import(entryURL)
    assert.deepEqual(loadedOutputs, new Set(outputs.keys()))
    for (const { name } of inputs) {
      if (name !== 'app.ts') modules[name] = await import(pathToFileURL(modulePath(name)).href)
    }
  } finally {
    hook.deregister()
  }
  for (const [url, sha256] of outputs) assert.equal(digest(readFileSync(fileURLToPath(url))), sha256)
  const source = program.getSourceFile(entry)
  const sourceSha256 = digest(source.text)
  function inspect({ component, ordinal }) {
    const found = inspectAsyncSourceWitness(program, source, { component, registration: ordinal })
    assert.equal(found.status, 'candidate', JSON.stringify(found))
    return found.evidence
  }
  return {
    loaded: modules['app.ts'],
    modules: Object.freeze(modules),
    sourceSha256,
    emittedSha256: outputs.get(entryURL),
    inspect,
    authenticate(candidate, contract) {
      assert.equal(candidate.sourceSha256, sourceSha256, 'Source digest must match the compiled bytes.')
      authenticateRegistration(program, source, candidate, inspect(contract), contract)
      return candidate
    },
  }
}

function authenticateRegistration(program, source, claim, expected, contract) {
  const { component, service, member, args, ordinal, count, fork } = contract
  assert.equal(claim.profile, 'cordis-async-source-v1')
  assert.deepEqual(claim, expected, 'Source evidence differs from re-lowering the compiled source.')
  assert.equal(claim.componentExport, component)
  assert.equal(claim.registration.ordinal, ordinal)
  assert.equal(claim.registrationCount, count)

  const factory = fixtureExport(source, component).initializer
  assert.ok(factory && ts.isCallExpression(factory))
  assert.deepEqual(claim.component, occurrence(source, factory))
  const activation = factory.arguments[1]
  assert.ok(ts.isArrowFunction(activation) && ts.isBlock(activation.body))
  assert.deepEqual(claim.activation, occurrence(source, activation))

  const registrations = []
  for (const statement of activation.body.statements) {
    assert.ok(ts.isExpressionStatement(statement) && ts.isCallExpression(statement.expression))
    const expression = statement.expression
    assert.ok(ts.isPropertyAccessExpression(expression.expression))
    if (ts.isCallExpression(expression.expression.expression)) registrations.push(expression)
    else assert.equal(expression.expression.name.text, 'provide')
  }
  assert.equal(registrations.length, count)
  const registration = registrations[ordinal]
  assert.deepEqual(claim.registration.at, occurrence(source, registration))
  const method = registration.expression
  assert.ok(ts.isCallExpression(method.expression))
  assert.equal(method.name.text, member)
  assert.equal(claim.registration.member, method.name.text)
  assert.equal(registration.arguments.length, args.length + 1)
  for (const [index, arg] of args.entries()) {
    const actual = registration.arguments[index]
    assert.ok(ts.isStringLiteral(actual))
    assert.equal(actual.text, arg)
  }
  const handler = registration.arguments.at(-1)
  assert.ok(ts.isArrowFunction(handler))
  assert.deepEqual(claim.registration.handler, occurrence(source, handler))
  assert.deepEqual(claim.registration.scopeParameter, occurrence(source, handler.parameters[1]))

  function exactCall(node) {
    if (ts.isCallExpression(node) && node.getStart(source) === claim.site.offset) return node
    return ts.forEachChild(node, exactCall)
  }
  const site = exactCall(handler.body)
  assert.ok(site, 'The lowered site must identify an actual call in the registered handler.')
  assert.deepEqual(claim.site, occurrence(source, site))
  if (fork) assert.equal(site.expression.getText(source), fork)
  assert.deepEqual(claim.helpers, [])

  const protocol = fixtureExport(source, service)
  const checker = program.getTypeChecker()
  assert.equal(
    checker.getSymbolAtLocation(method.expression.arguments[0]),
    checker.getSymbolAtLocation(protocol.name),
    'The registered protocol must be the exact exported reference.',
  )
  assert.deepEqual(claim.registration.service, occurrence(source, protocol.initializer))
}

export function captureSelectedInvocation(events, actor, lane, realm) {
  const routed = one(
    events.filter(
      (event) =>
        event.kind === 'route' &&
        event.caller === null &&
        event.service === lane &&
        event.realm === realm,
    ),
    'One physical host dispatch on the exact lane between request checkpoints.',
  )
  assert.equal(routed.mode, 'selection')
  assert.equal(routed.result, 'value')
  const selected = one(
    events.filter(({ kind, request }) => kind === 'call' && request === routed.request),
    'One actual dispatched invocation for the routed request.',
  )
  assert.equal(routed.generation, selected.registry)
  const selection = one(
    events.filter(({ kind, request }) => kind === 'select' && request === selected.request),
    'One registration selection on the selected request ID.',
  )
  assert.equal(selection.result, 'value')
  assert.deepEqual(selection.registrations, [selected.registration])
  return { actor, lane, realm, selected, selection }
}

export function captureInvocation(events, actor, lane, realm) {
  const invocation = captureSelectedInvocation(events, actor, lane, realm)
  const { selected } = invocation
  const child = one(
    events.filter(({ kind, parent }) => kind === 'local-scope' && parent === selected.call),
    'One actual parent-born child between request checkpoints.',
  )
  return { ...invocation, child }
}

export function physicalInvocation(trace, captured, claim) {
  const { actor, lane, realm, selected, selection, child } = captured
  const root = one(
    trace.filter((row) => row.kind === 'root' && row.component === actor && row.realm === realm),
    'One actual installed root for the exported component identity.',
  )
  const begin = one(
    trace.filter(({ kind, generation }) => kind === 'begin' && generation === selected.owner),
    'One physical generation for the actual selected callback owner.',
  )
  assert.equal(begin.instance, root.instance)
  const publish = one(
    trace.filter(({ kind, generation }) => kind === 'publish' && generation === selected.owner),
    'One publication receipt for the selected generation.',
  )
  assert.ok(trace.indexOf(root) < trace.indexOf(begin))
  assert.ok(
    trace.indexOf(begin) < trace.indexOf(publish) && trace.indexOf(publish) < trace.indexOf(selected),
  )
  const registrations = trace
    .slice(trace.indexOf(begin) + 1, trace.indexOf(publish))
    .filter(
      ({ kind, generation, resource }) =>
        kind === 'own' && generation === selected.owner && resource === 'registry',
    )
  assert.equal(registrations.length, claim.registrationCount)
  const registry = registrations[claim.registration.ordinal]
  assert.ok(registry, 'The source ordinal must name an actual registry contribution.')
  assert.equal(registry.token, selected.registration)
  assert.equal(registry.position, selection.position)
  assert.deepEqual(registry.binding, [lane, selected.registry])
  assert.ok(selected.pins.includes(selected.owner))
  assert.ok(selected.pins.includes(selected.registry))

  const find = (predicate, reason) => one(trace.filter(predicate), reason)
  const action = (call, kind) =>
    find(
      (event) => event.kind === 'invocation' && event.call === call && event.action.kind === kind,
      'Exactly one invocation ' + kind + ' receipt.',
    )
  const ack = (call) =>
    trace.indexOf(
      find((event) => event.kind === 'ack' && event.call === call, 'Exactly one physical Ack.'),
    )
  const fork = trace.indexOf(child)
  const localClosed = trace.indexOf(action(child.call, 'scope-closed'))
  const childAck = ack(child.call)
  const parentFinished = trace.indexOf(
    find(
      (event) =>
        event.kind === 'invocation' &&
        event.call === selected.call &&
        event.action.kind === 'operation-finish' &&
        event.action.ticket === child.work,
      'Exactly one finish for this work ticket in the parent.',
    ),
  )
  const parentClosed = trace.indexOf(action(selected.call, 'scope-closed'))
  const parentAck = ack(selected.call)
  assert.ok(trace.indexOf(selected) < fork && fork < localClosed && localClosed < childAck)
  assert.ok(childAck < parentFinished && parentFinished < parentClosed && parentClosed < parentAck)
  return { ...captured, begin, fork, childAck, parentAck, registrations }
}

export function forkWire(
  { parent, work, call },
  { owner, registry, registration },
  { receiver, bindings },
) {
  const words = bindings.map(({ kind, target, source }) => {
    assert.ok(kind === 'alias' || kind === 'with-scope')
    return (kind === 'alias' ? 'a:' : 'm:') + target + ':' + source
  })
  return [
    'source-fork',
    parent,
    work,
    call,
    owner,
    registry,
    registration,
    receiver,
    words.join(',') || '-',
  ].join(' ')
}

/** Replay the same receipts, then prove rejected insertions leave the receipts unchanged. */
export function verifySourceForkReceipts(replay, trace, forks, probes) {
  const commands = trace.map(wireDirectLifecycle)
  const indices = new Set()
  for (const { claim, target, command } of forks) {
    const { child, selected, fork } = target
    assert.equal(trace[fork], child)
    assert.equal(child.kind, 'local-scope')
    assert.ok(!indices.has(fork))
    indices.add(fork)
    commands[fork] = command ?? forkWire(child, selected, claim.word)
  }
  commands.push('joint-complete')
  const replayRows = (input) =>
    replay(input.join('\n') + '\n')
      .trimEnd()
      .split('\n')
      .map(JSON.parse)
  const checked = replayRows(commands)
  assert.equal(checked.length, commands.length)
  checked.forEach((row, index) =>
    assert.equal(
      row.accepted,
      true,
      'Joint source fork receipt ' + (index + 1) + ' ' + commands[index],
    ),
  )

  const injected = commands.flatMap((command, index) => [
    ...(probes.get(index) ?? []).map(([reason, wire]) => ({ reason, wire })),
    { wire: command },
  ])
  const checkedProbes = replayRows(injected.map(({ wire }) => wire))
  assert.equal(checkedProbes.length, injected.length)
  const accepted = checkedProbes.filter((row, index) => {
    const { reason, wire } = injected[index]
    assert.equal(row.accepted, reason === undefined, reason ?? wire)
    return reason === undefined
  })
  assert.deepEqual(accepted, checked)
  return {
    receipts: trace.length,
    forks: forks.length,
    rejectedProbes: injected.length - commands.length,
  }
}
