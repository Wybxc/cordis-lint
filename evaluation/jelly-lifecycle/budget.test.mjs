import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { realpathSync } from 'node:fs'
import { mkdir, mkdtemp, rm, symlink, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'

const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const engineDir = process.env.CORDIS_JELLY_ROOT && resolve(root, process.env.CORDIS_JELLY_ROOT)
const pinned = { skip: !engineDir && 'Set CORDIS_JELLY_ROOT to test the pinned Jelly execution budget' }

function absentObservations(report) {
  for (const field of [
    'raw',
    'augmented',
    'modeledCalls',
    'resourceTransfers',
    'reactionDeliveries',
    'startupDeliveries',
    'timerDeliveries',
    'middlewareDeliveries',
    'multicastDeliveries',
  ]) {
    assert.deepEqual(report[field], [], field)
  }
}

test(
  'a timed-out Jelly run is Unknown even for a project with no evidence demands',
  pinned,
  async (context) => {
    const directory = await mkdtemp(join(tmpdir(), 'cordis-jelly-budget-'))
    context.after(() => rm(directory, { recursive: true, force: true }))
    const modules = join(directory, 'node_modules')
    await mkdir(modules)
    await symlink(join(root, 'packages/cordis-safe'), join(modules, 'cordis-safe'), 'junction')
    await Promise.all([
      writeFile(join(directory, 'package.json'), JSON.stringify({ type: 'module' })),
      writeFile(
        join(directory, 'tsconfig.json'),
        JSON.stringify({
          compilerOptions: { module: 'NodeNext', strict: true, types: [] },
          files: ['main.ts'],
        }),
      ),
      writeFile(
        join(directory, 'main.ts'),
        "import { defineComponent } from 'cordis-safe'\n" +
          "export const Root = defineComponent({ name: 'budget fixture' }, () => {})\n",
      ),
    ])
    function run(command, ...flags) {
      const result = spawnSync(
        process.execPath,
        [
          join(root, 'packages/eslint-plugin-cordis/bin/cordis-lint.mjs'),
          command,
          ...(command === 'check' ? ['--effects'] : []),
          '--jelly',
          engineDir,
          '--project',
          'tsconfig.json',
          '--entry',
          'main.ts',
          '--format',
          'json',
          ...flags,
        ],
        { cwd: directory, encoding: 'utf8', timeout: 30000 },
      )
      if (result.error) throw result.error
      assert.equal(result.signal, null, result.stderr)
      assert.equal(result.stderr, '')
      return { status: result.status, report: JSON.parse(result.stdout) }
    }

    const clock = ['--jelly-timeout', '0.001']
    const { status, report } = run('candidates', ...clock, '--strict')
    assert.equal(status, 1)
    assert.equal(report.engine.diagnostics.stopped, 'timeout')
    assert.equal(report.engine.diagnostics.incomplete, true)
    assert.equal(report.coverage.status, 'unknown')
    assert.equal(report.coverage.engineIncomplete, true)
    assert.deepEqual(report.coverage.slots, [])
    assert.deepEqual(report.refinements, [])
    absentObservations(report.engine)

    for (const strict of [false, true]) {
      const checked = run('check', ...clock, ...(strict ? ['--strict'] : []))
      assert.equal(checked.status, strict ? 1 : 0)
      const [issue, ...others] = checked.report.diagnostics
      assert.deepEqual(others, [])
      assert.equal(issue?.category, 'unknown')
      assert.equal(issue.code, 'CL6023')
      assert.equal(issue.file, 'main.ts')
    }

    const fresh = run('check', '--strict')
    assert.equal(fresh.status, 0)
    assert.equal(fresh.report.diagnostics.length, 0)
  },
)

test('pin-authenticated Jelly heap exhaustion discards all observations', pinned, async () => {
  const notebook = 'examples/lifecycle-effects'
  const request = {
    engineDir,
    baseDir: root,
    projectConfig: join(notebook, 'tsconfig.json'),
    entries: [join(notebook, 'main.ts')],
    timeoutSeconds: 45,
  }
  const exhausted = await analyzeJelly({ ...request, memoryLimitMiB: 32 })
  assert.equal(exhausted.diagnostics.stopped, 'memory-limit')
  assert.equal(exhausted.diagnostics.incomplete, true)
  assert.ok(exhausted.diagnostics.issues.length)
  absentObservations(exhausted)

  const healthy = await analyzeJelly(request)
  assert.equal(healthy.diagnostics.stopped, undefined)
  assert.equal(healthy.diagnostics.incomplete, false)
  assert.ok(healthy.diagnostics.modules > 0)
})

test(
  'an exited Jelly worker is incomplete and a failed worker launch is still an IO error',
  {
    skip: pinned.skip || (process.platform === 'win32' && 'Requires the standard POSIX false utility'),
  },
  async () => {
    const notebook = 'examples/lifecycle-effects'
    const request = {
      engineDir,
      baseDir: root,
      projectConfig: join(notebook, 'tsconfig.json'),
      entries: [join(notebook, 'main.ts')],
      timeoutSeconds: 30,
    }
    const node = process.execPath
    try {
      process.execPath = '/usr/bin/false'
      const exited = await analyzeJelly(request)
      assert.equal(exited.diagnostics.stopped, 'worker-exit')
      assert.equal(exited.diagnostics.incomplete, true)
      absentObservations(exited)

      process.execPath = join(root, 'missing-jelly-worker')
      await assert.rejects(analyzeJelly(request), { code: 'ENOENT' })
    } finally {
      process.execPath = node
    }
  },
)
