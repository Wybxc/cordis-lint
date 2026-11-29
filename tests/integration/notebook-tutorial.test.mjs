import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import { fileURLToPath } from 'node:url'

const cwd = fileURLToPath(new URL('../../', import.meta.url))
const example = 'examples/notebook-tutorial/'
const cli = 'packages/eslint-plugin-cordis/bin/cordis-lint.mjs'

function run(args, status = 0) {
  const result = spawnSync(process.execPath, args, { cwd, encoding: 'utf8', timeout: 30_000 })
  assert.ifError(result.error)
  assert.equal(result.status, status, result.stdout + result.stderr)
  return result.stdout.trimEnd()
}

const stages = [
  '01-first-plugin.ts',
  '02-remove-plugin.ts',
  '03-share-notes.ts',
  '04-read-in-a-handler.ts',
  '05-own-a-database.ts',
  '06-prepare-a-database.ts',
  '07-restart-with-a-held-read.ts',
  '08-combine-plugins.ts',
  '09-publish-a-note-event.ts',
  'lint/unknown.ts',
]
const tutorial = readFileSync(
  new URL('../../docs/tutorials/getting-started.md', import.meta.url),
  'utf8',
)
const outputs = Array.from(tutorial.matchAll(/^```text\n([\s\S]*?)\n```$/gm), ([, output]) => output)
assert.equal(outputs.length, stages.length, 'Every executable stage has a tutorial output block')

for (const [index, stage] of stages.entries()) {
  test('Notebook tutorial output for ' + stage, () => {
    assert.equal(run([example + stage]), outputs[index])
  })
}

test('Notebook tutorial checks every TypeScript stage', () => {
  run(['node_modules/typescript/bin/tsc', '-p', example + 'tsconfig.json'])
})

test('Notebook tutorial distinguishes admitted, refused, and unknown effects', () => {
  function check(name, status, ...flags) {
    return JSON.parse(
      run(
        [
          cli,
          'check',
          '--effects',
          '--project',
          example + 'tsconfig.' + name + '.json',
          '--format',
          'json',
          ...flags,
        ],
        status,
      ),
    )
  }

  const first = check('first', 0)
  assert.equal(first.verdict, 'admitted')
  assert.ok(first.coverage.verified > 0)
  assert.equal(first.coverage.unknown, 0)

  const refused = check('refused', 1)
  assert.equal(refused.verdict, 'refused')
  assert.ok(
    refused.diagnostics.some(({ code, category }) => code === 'CL6003' && category === 'refusal'),
  )

  const unknown = check('unknown', 0)
  assert.equal(unknown.verdict, 'unknown')
  assert.equal(unknown.coverage.refuted, 0)
  assert.ok(
    unknown.diagnostics.some(({ code, category }) => code === 'CL6000' && category === 'unknown'),
  )
  assert.equal(check('unknown', 1, '--strict').verdict, 'unknown')
})
