import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeEffectsSource } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const factory = `
export async function openImported() { // imported-factory
  try {
    return {
      read() { return 1 },
      async close() {}, // imported-operation
    }
  } finally {
    void 0
  }
}
`

const source = `
import { callback, defineComponent, defineService, operation, priorityRegister } from 'cordis-safe'
import { openImported } from './factory.js'

async function openLocal() { // local-factory
  return {
    read() { return 1 },
    async close() { await hostWait() }, // local-operation
  }
}
function openWithOrdinaryClose() {
  return {
    read() { return 1 },
    close() { return Promise.resolve() },
  }
}
function openWithFinalReturn() { // overridden-factory
  try {
    return openWithOrdinaryClose()
  } finally {
    return {
      read() { return 1 },
      async close() {}, // overridden-operation
    }
  }
}
function openWithCompetingReturns() {
  try {
    if (hostAllows()) throw 0
    return openWithOrdinaryClose()
  } catch {
    return {
      read() { return 1 },
      async close() {},
    }
  } finally {
    void 0
  }
}
type Lease = Awaited<ReturnType<typeof openLocal>>
declare function hostWait(): Promise<void>
declare function hostAllows(): boolean

const Settings = defineService('settings', { level: priorityRegister<[], number>() })
const Publication = defineService('publication', { read: operation<() => Promise<number>>() })
const Routes = defineService('routes', { get: callback<[string], string, number>() })
const Resource = defineService('resource', { read: operation<() => number>() })

defineComponent({ name: 'derived', requires: [Settings], exports: [Publication] }, ctx => {
  ctx.derive({ service: Settings, member: 'level', keys: [] }, Publication, async (_sample, attempt) => {
    const lease = await attempt.acquire({ // derive-joined
      acquire: () => openLocal(), // derive-acquire
      async release(owned) { // derive-release
        try {
          await hostWait()
        } finally {
          await owned.close() // derive-close
        }
      },
    })
    const other = await attempt.acquire({ // derive-detached
      acquire: () => openLocal(), // detached-acquire
      async release(owned) { // detached-release
        try {
          await hostWait()
        } finally {
          void owned.close() // detached-close
        }
      },
    })
    return { async read() { return lease.read() + other.read() } }
  })
})

defineComponent({ name: 'startup' }, ctx => {
  ctx.start(async startup => {
    const acquire = () => openImported() // startup-acquire
    const release = (owned: Lease) => owned.close() // startup-release
    await startup.acquire({ acquire, release }) // startup-joined

    const other = await openLocal()
    await startup.acquire({ // wrong-owner
      acquire: () => openLocal(),
      release: (_owned) => other.close(),
    })
    await startup.acquire({ // guarded
      acquire: () => openLocal(),
      async release(owned) {
        if (hostAllows()) await owned.close()
      },
    })
    await startup.acquire({ // ordinary-close
      acquire: () => openWithOrdinaryClose(),
      release: (owned) => owned.close(),
    })
    await startup.acquire({ // overridden-return
      acquire: () => openWithFinalReturn(), // overridden-acquire
      release: (owned) => owned.close(), // overridden-close
    })
    await startup.acquire({ // competing-returns
      acquire: () => openWithCompetingReturns(),
      release: (owned) => owned.close(),
    })
    const overridden = await startup.acquire({ // mutable-lease
      acquire: () => openLocal(),
      release: (owned) => owned.close(),
    })
    overridden.close = async () => {}

    const forged = {} as typeof startup
    await forged.acquire({ // forged-scope
      acquire: () => openLocal(),
      release: (owned) => owned.close(),
    })
  })
})

defineComponent({ name: 'caller', requires: [Routes], resources: [Resource] }, ctx => {
  ctx.use(Routes).get('nested', async (_value, scope) => {
    const lease = await scope.acquire(Resource, { // call-joined
      acquire: () => openLocal(), // call-acquire
      async release(owned) { // call-release
        const pending = owned.close() // call-close
        const box = { nested: { pending } }
        const { pending: saved } = box.nested
        await saved // call-boundary
      },
    })
    return lease.read()
  })
  ctx.use(Routes).get('protected release', async (_value, scope) => {
    await scope.acquire(Resource, { // release-joined-in-finally
      acquire: () => openLocal(), // finalizer-acquire
      async release(owned) { // finalizer-release
        const pending = owned.close() // finalizer-close
        try { return pending }
        finally { await pending } // finalizer-await
      },
    })
    await scope.acquire(Resource, { // release-awaited-before-rejecting-finally
      acquire: () => openLocal(), // rejecting-finalizer-acquire
      async release(owned) { // rejecting-finalizer-release
        const pending = owned.close() // rejecting-finalizer-close
        try { return await pending } // await-before-rejecting-finalizer
        finally { throw 'finalizer failure' }
      },
    })
    await scope.acquire(Resource, { // release-discarded-in-finally
      acquire: () => openLocal(), // discarding-finalizer-acquire
      async release(owned) { // discarding-finalizer-release
        const pending = owned.close() // discarding-finalizer-close
        try { return pending }
        finally {
          void pending // finalizer-discard
          return
        }
      },
    })
    await scope.acquire(Resource, { // release-opaque-finally
      acquire: () => openLocal(),
      async release(owned) {
        const pending = owned.close()
        try { return pending }
        finally { await hostWait() }
      },
    })
    return 0
  })
})
`

function lineOf(text, marker) {
  const index = text.split('\n').findIndex((line) => line.endsWith('// ' + marker))
  assert.notEqual(index, -1, marker)
  return index + 1
}

function assertSite(location, file, text, marker, expression) {
  const line = lineOf(text, marker)
  const column = text.split('\n')[line - 1].indexOf(expression) + 1
  assert.ok(column > 0, expression)
  const { file: actual, line: startLine, column: startColumn, endLine, endColumn } = location
  assert.deepEqual(
    { file: actual, line: startLine, column: startColumn, endLine, endColumn },
    { file, line, column, endLine: line, endColumn: column + expression.length },
    marker,
  )
}

test('managed driver release completion follows the exact owned method and its Promise', (context) => {
  const folder = mkdtempSync(join(fileURLToPath(new URL('.', import.meta.url)), '.driver-release-'))
  context.after(() => rmSync(folder, { recursive: true, force: true }))
  const filename = join(folder, 'main.ts')
  const factoryFile = join(folder, 'factory.ts')
  writeFileSync(filename, source)
  writeFileSync(factoryFile, factory)
  const program = ts.createProgram([filename], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
    types: ['node'],
  })
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map(({ messageText }) => messageText),
    [],
  )
  const report = analyzeEffectsSource(program, program.getSourceFile(filename))
  const receipts = report.obligations.filter(({ check }) => check === 'resource-release-completion')
  const at = (marker) =>
    receipts.filter(({ evidence }) => evidence.scopeCall.line === lineOf(source, marker))

  for (const row of [
    {
      scope: 'derive-joined',
      phase: 'derivation-scope',
      acquire: 'derive-acquire',
      release: 'derive-release',
      site: 'derive-close',
      boundary: 'derive-close',
      verdict: 'verified',
      disposition: 'joined',
    },
    {
      scope: 'derive-detached',
      phase: 'derivation-scope',
      acquire: 'detached-acquire',
      release: 'detached-release',
      site: 'detached-close',
      boundary: 'detached-close',
      verdict: 'refuted',
      disposition: 'detached',
    },
    {
      scope: 'startup-joined',
      phase: 'startup-scope',
      acquire: 'startup-acquire',
      release: 'startup-release',
      site: 'startup-release',
      boundary: 'startup-release',
      verdict: 'verified',
      disposition: 'joined',
    },
    {
      scope: 'overridden-return',
      phase: 'startup-scope',
      acquire: 'overridden-acquire',
      release: 'overridden-close',
      site: 'overridden-close',
      boundary: 'overridden-close',
      verdict: 'verified',
      disposition: 'joined',
    },
    {
      scope: 'release-joined-in-finally',
      phase: 'handler',
      acquire: 'finalizer-acquire',
      release: 'finalizer-release',
      site: 'finalizer-close',
      boundary: 'finalizer-await',
      verdict: 'verified',
      disposition: 'joined',
    },
    {
      scope: 'release-awaited-before-rejecting-finally',
      phase: 'handler',
      acquire: 'rejecting-finalizer-acquire',
      release: 'rejecting-finalizer-release',
      site: 'rejecting-finalizer-close',
      boundary: 'await-before-rejecting-finalizer',
      verdict: 'verified',
      disposition: 'joined',
    },
    {
      scope: 'release-discarded-in-finally',
      phase: 'handler',
      acquire: 'discarding-finalizer-acquire',
      release: 'discarding-finalizer-release',
      site: 'discarding-finalizer-close',
      boundary: 'finalizer-discard',
      verdict: 'refuted',
      disposition: 'detached',
    },
    {
      scope: 'call-joined',
      phase: 'handler',
      acquire: 'call-acquire',
      release: 'call-release',
      site: 'call-close',
      boundary: 'call-boundary',
      verdict: 'verified',
      disposition: 'joined',
    },
  ]) {
    const matches = at(row.scope)
    assert.equal(matches.length, 1, row.scope)
    const [{ verdict, phase, conditionalOn, evidence }] = matches
    assert.equal(verdict, row.verdict, row.scope)
    assert.equal(phase, row.phase, row.scope)
    assert.equal(conditionalOn, 'managed-release-admitted', row.scope)
    assert.equal(evidence.kind, 'resource-release-completion', row.scope)
    assert.equal(evidence.disposition, row.disposition, row.scope)
    assert.equal(evidence.scopeCall.file, filename, row.scope)
    assert.equal(evidence.acquireEntry.file, filename, row.scope)
    assert.equal(evidence.acquireEntry.line, lineOf(source, row.acquire), row.scope)
    assert.equal(evidence.releaseEntry.file, filename, row.scope)
    assert.equal(evidence.releaseEntry.line, lineOf(source, row.release), row.scope)
    if (row.scope === 'startup-joined') {
      assert.equal(evidence.factory.file, factoryFile)
      assert.equal(evidence.factory.line, lineOf(factory, 'imported-factory'))
      assertSite(evidence.operation, factoryFile, factory, 'imported-operation', 'async close() {}')
    } else if (row.scope === 'overridden-return') {
      assert.equal(evidence.factory.file, filename)
      assert.equal(evidence.factory.line, lineOf(source, 'overridden-factory'))
      assertSite(evidence.operation, filename, source, 'overridden-operation', 'async close() {}')
    } else {
      assert.equal(evidence.factory.file, filename)
      assert.equal(evidence.factory.line, lineOf(source, 'local-factory'))
      assertSite(
        evidence.operation,
        filename,
        source,
        'local-operation',
        'async close() { await hostWait() }',
      )
    }
    assertSite(evidence.site, filename, source, row.site, 'owned.close()')
    assert.equal(evidence.boundary.file, filename, row.scope)
    assert.equal(evidence.boundary.line, lineOf(source, row.boundary), row.scope)
  }

  for (const marker of [
    'wrong-owner',
    'guarded',
    'ordinary-close',
    'competing-returns',
    'mutable-lease',
    'release-opaque-finally',
  ]) {
    const matches = at(marker)
    assert.equal(matches.length, 1, marker)
    const [{ verdict, conditionalOn, evidence }] = matches
    assert.equal(verdict, 'unknown', marker)
    assert.equal(conditionalOn, undefined, marker)
    assert.equal(evidence.disposition, 'unresolved', marker)
  }
  assert.equal(at('forged-scope').length, 0)
  const diagnostics = report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6027')
  assert.equal(diagnostics.length, 2)
  const diagnosticAt = (marker) =>
    diagnostics.find((diagnostic) => diagnostic.line === lineOf(source, marker))
  for (const marker of ['detached-close', 'discarding-finalizer-close']) {
    const diagnostic = diagnosticAt(marker)
    assert.ok(diagnostic, marker)
    assertSite(diagnostic, filename, source, marker, 'owned.close()')
  }
})
