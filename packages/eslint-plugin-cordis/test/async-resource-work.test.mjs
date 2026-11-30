import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, realpathSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import test from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeEffectsSource, classifyLifecycleObligation } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'
import { inspectBuiltInResources } from '../lib/analyzer/jelly-built-in-resource.js'
import { inspectJellyProject } from '../lib/analyzer/jelly-project.js'

const files = {
  'join.ts': `
export async function join(work: () => Promise<number>): Promise<number> {
  try { return await work() }
  catch (cause) { if (cause instanceof Error) return 0; throw cause }
}

declare function retain(work: () => Promise<number>): void
export async function escape(work: () => Promise<number>): Promise<number> {
  try { return await work() }
  catch (cause) {
    class Holder extends (retain(work), Object) {}
    return 0
  }
}

export async function mutable(work: () => Promise<number>): Promise<number> {
  try { return await work() }
  catch { return 0 }
}
// @ts-expect-error The emitted binding is writable.
mutable = async (work) => { void work(); return 0 }
`,
  'forward.ts': "export { join as wrapped, escape, mutable } from './join.js'",
  'main.ts': `
import { callback, defineComponent, defineService, operation } from 'cordis-safe'
import { wrapped, escape, mutable } from './forward.js'

const File = defineService('owned file', { size: operation<() => number>() })
const Routes = defineService('routes', { go: callback<[string], string, number>() })
const driver = { acquire: () => ({ size: () => 3 }), release() {} }
const join = wrapped
defineComponent({ name: 'routes', requires: [Routes], resources: [File] }, ctx => {
  const routes = ctx.use(Routes)
  routes.go('direct', async (_request, scope) => {
    const { acquire } = scope
    const file = await acquire(File, driver)
    return file.size()
  })
  routes.go('joined', (_request, scope) =>
    join(async () => {
      const file = await scope.acquire(File, driver)
      return file.size()
    }),
  )
  routes.go('escape', (_request, scope) =>
    escape(async () => {
      const file = await scope.acquire(File, driver)
      return file.size()
    }),
  )
  routes.go('mutable', (_request, scope) =>
    mutable(async () => {
      const file = await scope.acquire(File, driver)
      return file.size()
    }),
  )
  routes.go('discarded', (_request, scope) => {
    void join(async () => (await scope.acquire(File, driver)).size())
    return 0
  })
  routes.go('lookalike', (_request, scope) => {
    const substituted = { acquire: () => ({ size: () => 0 }) } as unknown as typeof scope
    void substituted.acquire(File, driver)
    return 0
  })
})
`,
}

test('authentic resource work propagates through a joined callback in another module', (context) => {
  const root = mkdtempSync(join(fileURLToPath(new URL('.', import.meta.url)), '.cordis-test-resource-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  for (const [name, text] of Object.entries(files)) writeFileSync(join(root, name), text)
  const main = join(root, 'main.ts')
  const program = ts.createProgram([main], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
    types: ['node'],
  })
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map((item) => item.messageText),
    [],
  )
  const report = analyzeEffectsSource(program, program.getSourceFile(main))
  const lines = files['main.ts'].split('\n')
  const facts = report.obligations.filter(({ check }) => check === 'async-work-ownership')
  assert.deepEqual(
    facts.map(({ verdict }) => verdict),
    ['verified', 'verified', 'unknown', 'unknown'],
  )
  const [direct, joined] = facts
  for (const obligation of [direct, joined]) {
    assert.equal(obligation.evidence.ownership, 'framework-resource')
    assert.equal(obligation.conditionalOn, 'admitted-invocation')
    assert.equal(obligation.evidence.admission, 'conditional-on-success')
  }
  assert.equal(direct.evidence.helpers.length, 0)
  assert.equal(joined.evidence.helpers.length, 1)
  assert.match(lines[joined.line - 1], /join\(async/)
  assert.match(lines[joined.evidence.site.line - 1], /scope\.acquire/)
  assert.match(lines[facts[2].line - 1], /void join/)
  assert.match(lines[facts[3].line - 1], /substituted\.acquire/)
})

test('managed process evidence identifies the installed driver across startup and a child scope', (context) => {
  const root = mkdtempSync(join(fileURLToPath(new URL('.', import.meta.url)), '.cordis-test-process-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  const main = join(root, 'main.ts')
  writeFileSync(
    main,
    `
import {
  callback,
  defineComponent,
  defineService,
} from 'cordis-safe'
import { processDriver as ownedProcess, ProcessResource as Child } from 'cordis-safe/process'

const Process = Child
const Routes = defineService('process routes', { go: callback<[string], string, number>() })
const driver = ownedProcess('node', ['-e', 'process.stdin.resume()'])

function processDriver(_command: string): ReturnType<typeof ownedProcess> {
  return {
    async acquire() {
      return {
        pid: () => 42,
        write: async () => {},
        end: async () => {},
        read: async () => null,
        wait: async () => ({ code: 0, signal: null }),
      }
    },
    release() {},
  }
}

defineComponent({ name: 'routes', requires: [Routes], resources: [Process] }, ctx => {
  ctx.start(async startup => {
    await startup.acquire(driver)
    await startup.acquire(processDriver('node'))
  })
  const routes = ctx.use(Routes)
  routes.go('echo', async (_request, scope) =>
    scope.withScope(async child => {
      const worker = await child.acquire(Process, ownedProcess('node'))
      return worker.pid()
    }),
  )
  routes.go('counterfeit', async (_request, scope) => {
    const worker = await scope.acquire(Process, processDriver('node'))
    return worker.pid()
  })
})
`,
  )
  const program = ts.createProgram([main], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
    types: ['node'],
  })
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map((item) => item.messageText),
    [],
  )
  const source = program.getSourceFile(main)
  const report = analyzeEffectsSource(program, source)
  const lines = source.text.split('\n')
  const facts = report.obligations.filter(({ check }) => check === 'async-work-ownership')
  const installed = facts.filter(({ evidence }) => evidence.builtInDriver)
  assert.deepEqual(
    installed.map(({ phase, verdict, conditionalOn }) => [phase, verdict, conditionalOn]),
    [
      ['startup-scope', 'verified', 'admitted-startup-resource'],
      ['local-scope', 'verified', 'admitted-invocation'],
    ],
  )
  for (const { evidence } of installed) {
    assert.equal(evidence.ownership, 'framework-resource')
    assert.equal(evidence.admission, 'conditional-on-success')
    assert.deepEqual(
      [
        evidence.builtInDriver.kind,
        evidence.builtInDriver.completion,
        evidence.builtInDriver.assumption,
      ],
      [
        'node-child-process',
        'successful-release-observes-direct-child-close',
        'standard-node-child-process-intrinsics',
      ],
    )
    assert.match(lines[evidence.builtInDriver.factory.line - 1], /ownedProcess\('node'/)
  }
  assert.match(lines[installed[0].evidence.site.line - 1], /startup\.acquire\(driver\)/)
  assert.match(lines[installed[1].evidence.site.line - 1], /child\.acquire\(Process, ownedProcess/)

  const { pairs, demands } = inspectBuiltInResources(
    program,
    new Map([[realpathSync(main), source]]),
    report.obligations,
  )
  assert.deepEqual(
    pairs.map(({ factory }) => factory.argument),
    [0, 1],
  )
  assert.deepEqual(
    pairs.map(({ site }) => source.text.slice(site.start, site.end)),
    ['startup.acquire(driver)', "child.acquire(Process, ownedProcess('node'))"],
  )
  assert.deepEqual(
    demands.map(({ relation, evidence }) => [relation, evidence.kind]),
    [
      ['javascript', 'known'],
      ['resource-acquire', 'known'],
      ['private-release', 'known'],
      ['javascript', 'known'],
      ['resource-acquire', 'known'],
      ['private-release', 'known'],
    ],
  )

  const [custom] = report.obligations.filter(({ check }) => check === 'resource-driver-contract')
  assert.equal(custom.verdict, 'unknown')
  assert.equal(custom.evidence.kind, 'unproved-resource-driver')
  assert.equal(classifyLifecycleObligation(custom).unknownReason, 'missing-contract')
  const independent = facts.find(({ line }) => line === custom.line)
  assert.equal(independent.verdict, 'verified')
  assert.equal(independent.evidence.ownership, 'framework-resource')
  assert.equal(independent.evidence.builtInDriver, undefined)
  const diagnostic = report.diagnostics.find(({ stableCode }) => stableCode === 'CL6024')
  assert.equal(diagnostic.category, 'unknown')
  assert.match(lines[diagnostic.line - 1], /scope\.acquire\(Process, processDriver/)

  writeFileSync(
    join(root, 'tsconfig.json'),
    JSON.stringify({
      compilerOptions: { module: 'NodeNext', target: 'ES2022', strict: true, types: ['node'] },
      files: ['main.ts'],
    }),
  )
  const cli = fileURLToPath(new URL('../bin/cordis-lint.mjs', import.meta.url))
  const checked = spawnSync(
    process.execPath,
    [cli, 'check', '--effects', '--strict', '--format', 'json'],
    { cwd: root, encoding: 'utf8', timeout: 15000 },
  )
  assert.equal(checked.status, 1, checked.stderr)
  const output = JSON.parse(checked.stdout)
  assert.ok(
    output.diagnostics.some(({ code, category }) => code === 'CL6024' && category === 'unknown'),
  )
  const [contract] = output.obligations.filter(({ check }) => check === 'resource-driver-contract')
  assert.equal(contract.evidence.driver.file, 'main.ts')
  const locations = output.obligations.flatMap(({ evidence }) =>
    evidence.builtInDriver ? [evidence.builtInDriver.factory.file] : [],
  )
  assert.deepEqual(locations, ['main.ts', 'main.ts'])
})

test('managed Worker evidence authenticates the exact factory and resource across owning scopes', async (context) => {
  const root = mkdtempSync(join(fileURLToPath(new URL('.', import.meta.url)), '.cordis-test-worker-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  const main = join(root, 'main.ts')
  const tsconfig = join(root, 'tsconfig.json')
  const options = {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
    skipLibCheck: true,
    noEmit: true,
    types: ['node'],
  }
  const code = `
import { callback, defineComponent, defineService } from 'cordis-safe'
import { processDriver } from 'cordis-safe/process'
import { workerDriver as installedThread, WorkerResource as Thread } from 'cordis-safe/worker'

const Worker = Thread
const startWorker = installedThread
const script = new URL('./worker.mjs', import.meta.url)
const startup = startWorker(script)
const Routes = defineService('worker routes', { task: callback<[string], string, number>() })

function workerDriver(): ReturnType<typeof installedThread> {
  return installedThread(script)
}

defineComponent({ name: 'worker callers', requires: [Routes], resources: [Worker] }, ctx => {
  ctx.acquire(startWorker(script))
  ctx.start(async phase => {
    await phase.acquire(startup)
    await phase.acquire(workerDriver())
  })
  const routes = ctx.use(Routes)
  routes.task('worker', async (_input, scope) =>
    scope.withScope(async child => {
      const instance = await child.acquire(Worker, startWorker(script, { data: { name: 'test' } }))
      return instance.threadId()
    }),
  )
  routes.task('counterfeit', async (_input, scope) => {
    const instance = await scope.acquire(Worker, workerDriver())
    return instance.threadId()
  })
  routes.task('wrong host kind', async (_input, scope) => {
    const instance = await scope.acquire(Worker, processDriver('node') as unknown as ReturnType<typeof installedThread>)
    return instance.threadId()
  })
})
`
  writeFileSync(main, code)
  writeFileSync(
    tsconfig,
    JSON.stringify({
      compilerOptions: { ...options, module: 'NodeNext', target: 'ES2022' },
      files: ['main.ts'],
    }),
  )
  const program = ts.createProgram([main], options)
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map(({ messageText }) => messageText),
    [],
  )
  const source = program.getSourceFile(main)
  const report = analyzeEffectsSource(program, source)
  const authenticated = report.obligations.filter(({ evidence }) => evidence.builtInDriver)
  assert.deepEqual(
    authenticated.map(({ phase, verdict, conditionalOn }) => [phase, verdict, conditionalOn]),
    [
      ['startup-scope', 'verified', 'admitted-startup-resource'],
      ['local-scope', 'verified', 'admitted-invocation'],
    ],
  )
  for (const { evidence } of authenticated) {
    assert.equal(evidence.ownership, 'framework-resource')
    assert.equal(evidence.builtInDriver.kind, 'node-worker-thread')
    assert.equal(evidence.builtInDriver.completion, 'successful-release-observes-worker-exit')
    assert.equal(evidence.builtInDriver.assumption, 'standard-node-worker-thread-intrinsics')
    assert.match(code.split('\n')[evidence.builtInDriver.factory.line - 1], /startWorker\(script/)
  }
  const contracts = report.obligations.filter(({ check }) => check === 'resource-driver-contract')
  assert.deepEqual(
    contracts.map(({ verdict, evidence }) => [verdict, evidence.contract]),
    [
      ['unknown', 'node-worker-thread'],
      ['unknown', 'node-worker-thread'],
    ],
  )
  assert.equal(report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6024').length, 2)

  const engineDir = process.env.CORDIS_JELLY_ROOT
  await context.test(
    'pinned Jelly retains the installed Worker factory, acquired record and private release',
    { skip: !engineDir && 'Set CORDIS_JELLY_ROOT to test with pinned Jelly' },
    async () => {
      const baseDir = fileURLToPath(new URL('../../../', import.meta.url))
      const project = await inspectJellyProject(tsconfig, { baseDir, engineDir, entry: main })
      assert.equal(
        project.engine.diagnostics.incomplete,
        false,
        JSON.stringify(project.engine.diagnostics.issues),
      )
      assert.deepEqual(
        project.builtInResources.map(({ jellyCoverage }) => jellyCoverage),
        [{ verdict: 'covered' }, { verdict: 'covered' }],
      )
      assert.equal(project.engine.resourceTransfers.length, 2)
      for (const { factory, lease, status, values } of project.engine.resourceTransfers) {
        assert.match(factory.entry.file, /[/\\]effects[/\\]worker-resource\.js$/)
        assert.equal(status, 'fulfilled-candidate')
        assert.deepEqual(values, [lease])
      }
    },
  )
})
