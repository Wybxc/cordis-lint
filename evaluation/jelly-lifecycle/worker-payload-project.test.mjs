import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { existsSync, mkdtempSync, realpathSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { prepareJellyEffectsProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-project.js'

const engineDir = process.env.CORDIS_JELLY_ROOT
const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const launcher = fileURLToPath(
  new URL('../../packages/eslint-plugin-cordis/bin/cordis-lint.mjs', import.meta.url),
)

test(
  'the shared Worker audit invalidates payload edits and refuses an open strict run',
  {
    skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge',
  },
  async (context) => {
    const directory = mkdtempSync(join(root, 'evaluation/jelly-lifecycle/.cordis-test-worker-project-'))
    context.after(() => rmSync(directory, { recursive: true, force: true }))
    const file = join(directory, 'host.mts')
    const worker = join(directory, 'worker.mjs')
    const config = join(directory, 'tsconfig.json')
    const marker = join(directory, 'never-run-worker.txt')
    writeFileSync(
      file,
      `
import { defineComponent } from 'cordis-safe'
import { workerDriver } from 'cordis-safe/worker'
defineComponent({ name: 'Worker oracle' }, ctx => {
  ctx.start(async startup => {
    await startup.acquire(workerDriver(new URL('./worker.mjs', import.meta.url)))
  })
})
`,
    )
    writeFileSync(
      config,
      JSON.stringify({
        compilerOptions: {
          module: 'NodeNext',
          target: 'ES2022',
          allowJs: true,
          noEmit: true,
          types: ['node'],
        },
        files: [file, worker],
      }),
    )
    writeFileSync(
      worker,
      `
import { parentPort } from 'node:worker_threads'
parentPort?.postMessage('read-only')
`,
    )
    const project = await prepareJellyEffectsProject(config, {
      engineDir,
      baseDir: root,
      entry: file,
      workers: true,
    })
    const checked = project.projectReport().obligations.find(({ kind }) => kind === 'worker-read-only')
    assert.equal(checked.verdict, 'verified')
    assert.equal(checked.evidence.entry, worker)
    assert.equal(checked.evidence.launch, 'covered')
    assert.equal(project.current(), true)
    writeFileSync(
      worker,
      `
import { writeFileSync } from 'node:fs'
writeFileSync(${JSON.stringify(marker)}, 'external write')
`,
    )
    assert.equal(project.current(), false)
    assert.ok(project.projectReport().diagnostics.some(({ stableCode }) => stableCode === 'CL6019'))

    const args = [
      '--workers',
      '--strict',
      '--format',
      'json',
      '--jelly',
      engineDir,
      '--base-dir',
      root,
      '--project',
      config,
      '--entry',
      file,
    ]
    const result = spawnSync(process.execPath, [launcher, 'candidates', ...args], { encoding: 'utf8' })
    assert.equal(result.status, 1, result.stderr)
    const [sample] = JSON.parse(result.stdout).workerPayloads
    assert.equal(sample.readOnly.verdict, 'refuted')
    assert.equal(sample.verdict, 'unknown')
    assert.equal(sample.launch, 'covered')
    assert.equal(sample.graph.loads[0].kind, 'builtin')
    assert.equal(sample.graph.loads[0].specifier, 'node:fs')

    const lint = spawnSync(process.execPath, [launcher, 'check', '--effects', ...args], {
      encoding: 'utf8',
    })
    assert.equal(lint.status, 1, lint.stderr)
    const report = JSON.parse(lint.stdout)
    assert.ok(report.diagnostics.some(({ stableCode, code }) => (stableCode ?? code) === 'CL6026'))
    assert.equal(existsSync(marker), false, 'Worker source is analyzed without executing it.')
  },
)
