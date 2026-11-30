import assert from 'node:assert/strict'
import fs, { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { syncBuiltinESMExports } from 'node:module'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { setImmediate } from 'node:timers/promises'
import { pathToFileURL } from 'node:url'
import ts from 'typescript'

const cases = [
  { name: 'complete', method: 'execute', input: false, success: true, attempts: 1 },
  { name: 'prepare throws', method: 'execute', input: true, success: false, attempts: 0 },
  {
    name: 'cancel while preparing',
    method: 'execute',
    input: false,
    cancel: true,
    success: false,
    attempts: 0,
  },
  {
    name: 'repeat after cancellation',
    method: 'repeated',
    input: 2,
    cancel: true,
    success: true,
    attempts: 2,
  },
]

const directory = await mkdtemp(join(tmpdir(), 'cordis-shared-source-'))
const open = fs.open
try {
  await writeFile(join(directory, 'package.json'), '{"type":"module"}\n')
  const payload = join(directory, 'file.txt')
  await writeFile(payload, 'source fixture\n')
  for (const file of ['prepare', 'workflow']) {
    const url = new URL('fixture/' + file + '.ts', import.meta.url)
    const { outputText } = ts.transpileModule(await readFile(url, 'utf8'), {
      fileName: file + '.ts',
      compilerOptions: { module: ts.ModuleKind.ES2022, target: ts.ScriptTarget.ES2022 },
    })
    await writeFile(join(directory, file + '.js'), outputText)
  }

  let attach
  fs.open = async (...args) => attach(await open(...args))
  syncBuiltinESMExports()
  const source = await import(pathToFileURL(join(directory, 'workflow.js')))
  const outputs = []
  for (const scenario of cases) {
    const controller = new AbortController()
    const reason = new Error('cancel at prepare settlement')
    const closing = Promise.withResolvers()
    const release = Promise.withResolvers()
    const events = []
    let file
    let closed
    attach = (raw) => {
      assert.equal(file, undefined, 'The scenario creates one physical handle.')
      file = raw
      events.push('open')
      const stat = raw.stat.bind(raw)
      const close = raw.close.bind(raw)
      raw.stat = async (...args) => {
        events.push('prepare-start')
        const value = await stat(...args)
        if (scenario.cancel && !controller.signal.aborted) {
          controller.abort(reason)
          events.push('cancel')
        }
        events.push('prepare-finish')
        return value
      }
      raw.close = () => {
        events.push('close-start')
        assert.equal(closed, undefined, 'The scenario calls the exact close once.')
        closed = release.promise.then(close).then(() => events.push('close-finish'))
        closing.resolve()
        return closed
      }
      return raw
    }
    const run = source[scenario.method](
      payload,
      controller.signal,
      async (selected) => {
        assert.equal(selected, file)
        assert.notEqual(selected.fd, -1)
        events.push(controller.signal.aborted ? 'next-after-cancel' : 'next')
        return 7
      },
      scenario.input,
    ).then(
      (value) => {
        events.push('return')
        return { success: true, value }
      },
      (error) => {
        events.push('throw')
        return { success: false, error }
      },
    )
    try {
      const frontier = await Promise.race([
        closing.promise.then(() => 'cleanup'),
        run.then(() => 'settled'),
      ])
      assert.equal(frontier, 'cleanup', scenario.name)
      await setImmediate()
      const settled = events.includes('return') || events.includes('throw')
      assert.equal(settled, scenario.method === 'repeated', scenario.name)
      assert.notEqual(file.fd, -1)
      release.resolve()
      const result = await run
      await closed
      assert.equal(file.fd, -1)
      assert.equal(result.success, scenario.success, scenario.name)
      if (scenario.cancel && scenario.method === 'execute') assert.equal(result.error, reason)
      const attempts = events.filter((event) => event === 'next' || event === 'next-after-cancel')
      assert.equal(attempts.length, scenario.attempts)
      if (scenario.cancel) assert.ok(attempts.every((event) => event === 'next-after-cancel'))
      assert.ok(events.lastIndexOf('prepare-finish') < events.indexOf('close-start'))
      outputs.push({
        scenario: scenario.name,
        events,
        observed: {
          affine: attempts.length <= 1,
          resource: file.fd === -1,
          cleanupJoined: !settled,
          noNewWorkAfterCancellation: !events.includes('next-after-cancel'),
        },
      })
    } finally {
      release.resolve()
      await run
      await closed
    }
  }
  console.log(JSON.stringify(outputs, null, 2))
} finally {
  fs.open = open
  syncBuiltinESMExports()
  await rm(directory, { recursive: true, force: true })
}
