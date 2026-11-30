import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import * as api from 'cordis-safe'
import { runManagedProcessSourceEvidence } from '../../verification/conformance/managed-process-source.mjs'
import {
  runManagedDaemonEvidence,
  runManagedInvocationProcessEvidence,
} from '../../verification/conformance/managed-process.mjs'

test(
  'managed daemon finishes its pinned old request after traffic has moved',
  { timeout: 25_000 },
  async () => {
    await runManagedDaemonEvidence(api)
  },
)

test(
  'cancelled subprocess scope drains the real child before releasing ownership',
  { timeout: 25_000 },
  async () => {
    await runManagedInvocationProcessEvidence(api)
  },
)

test('the TypeScript process example runs a native transform and identifies its installed driver', () => {
  const root = fileURLToPath(new URL('../../', import.meta.url))
  const source = 'examples/managed-process/app.ts'
  const run = (...args) =>
    spawnSync(process.execPath, args, { cwd: root, encoding: 'utf8', timeout: 15_000 })

  const transformed = run('--experimental-strip-types', source, 'héllo, cordis!')
  assert.ifError(transformed.error)
  assert.equal(transformed.status, 0, transformed.stderr)
  assert.equal(transformed.stdout.trim(), 'HÉLLO, CORDIS!')

  const checked = run(
    'packages/eslint-plugin-cordis/bin/cordis-lint.mjs',
    'check',
    '--project',
    'examples/managed-process/tsconfig.json',
    '--effects',
    '--strict',
    '--format',
    'json',
  )
  assert.ifError(checked.error)
  assert.equal(checked.status, 1, checked.stderr)
  const report = JSON.parse(checked.stdout)
  const builtIn = report.obligations.filter(({ evidence }) => evidence.builtInDriver)
  assert.equal(builtIn.length, 1)
  const [{ phase, verdict, conditionalOn, evidence }] = builtIn
  assert.deepEqual([phase, verdict, conditionalOn], ['local-scope', 'verified', 'admitted-invocation'])
  assert.equal(evidence.builtInDriver.factory.file, source)
  assert.equal(evidence.builtInDriver.kind, 'node-child-process')
  assert.equal(report.diagnostics.filter(({ code }) => code === 'CL6024').length, 0)

  const { scenarios, probes, acquire, factory } = runManagedProcessSourceEvidence()
  assert.deepEqual(
    scenarios.map(({ summary }) => summary.role),
    ['completed', 'cancelled'],
  )
  assert.equal(probes.length, 5)
  for (const [observed, claim] of [
    [acquire, evidence.site],
    [factory, evidence.builtInDriver.factory],
  ]) {
    assert.equal(claim.file, source)
    assert.deepEqual([observed.line, observed.column], [claim.line, claim.column])
  }
})
