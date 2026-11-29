import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { test } from 'node:test'
import * as cordisSafe from 'cordis-safe'
import { createNotesApplication } from '../../examples/lifecycle-effects/app.ts'
import {
  runManagedNotebookTimerEvidence,
  runManagedTimerFenceEvidence,
} from '../../verification/conformance/managed-timer-evidence.mjs'

test('a selected native timer notification cannot enter after close or failed publication', () =>
  runManagedTimerFenceEvidence(cordisSafe))

test(
  'a managed Notebook timer drains the admitted batch before SQLite restarts',
  { timeout: 10_000 },
  () => runManagedNotebookTimerEvidence(createNotesApplication),
)

test('an unreferenced managed interval leaves an otherwise idle Node process free to exit', () => {
  const module = import.meta.resolve('cordis-safe')
  const source = `
    import { createLifecycleRuntime, defineComponent } from ${JSON.stringify(module)}
    const Worker = defineComponent({ name:'unreferenced worker' }, (ctx) => {
      ctx.interval(5_000, () => process.stdout.write('fired'), { ref: false })
    })
    const runtime = createLifecycleRuntime({roots:[Worker]})
    runtime.install(Worker, undefined)
    process.stdout.write('installed')
  `
  const output = execFileSync(process.execPath, ['--input-type=module', '--eval', source], {
    encoding: 'utf8',
    timeout: 4_000,
  })
  assert.equal(output, 'installed')
})
