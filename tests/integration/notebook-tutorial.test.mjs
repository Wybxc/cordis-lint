import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import test from 'node:test'
import { fileURLToPath } from 'node:url'

const cwd = fileURLToPath(new URL('../../', import.meta.url))
const example = 'examples/notebook-tutorial/'
const cli = 'packages/eslint-plugin-cordis/bin/cordis-lint.mjs'

function run(args, status = 0, directory = cwd) {
  const result = spawnSync(process.execPath, args, {
    cwd: directory,
    encoding: 'utf8',
    timeout: 30_000,
  })
  assert.ifError(result.error)
  assert.equal(result.status, status, result.stdout + result.stderr)
  return result.stdout.trimEnd()
}

// Each marked program is an independent file. The scratch directory is a
// sibling of examples/, just like the reader's tutorial-work/ directory.
// Keep the original standalone example tests below: some lessons teach a
// focused excerpt and run an existing checkpoint instead of duplicating it.
const lessons = [
  'getting-started.md',
  'connecting-components.md',
  'setup-and-execution.md',
  'composing-notebook-plugins.md',
  'owning-resources.md',
  'checking-notebook-plugins.md',
  'building-an-agent.md',
]

test('each marked tutorial program runs independently and matches its printed output', (t) => {
  const scratch = mkdtempSync(join(cwd, '.cordis-test-notebook-'))
  t.after(() => rmSync(scratch, { recursive: true, force: true }))
  let index = 0
  for (const lesson of lessons) {
    const page = readFileSync(join(cwd, 'docs/tutorials', lesson), 'utf8')
    const excerpt = /^<!-- notebook: (program|expect) -->\s+^```(ts|text)\n([\s\S]*?)\n^```$/gm
    let program
    let checked = 0
    for (const [, label, language, content] of page.matchAll(excerpt)) {
      if (label === 'program') {
        assert.equal(language, 'ts', lesson + ': program must be TypeScript')
        assert.equal(program, undefined, lesson + ': missing expected output')
        program = content
        continue
      }
      assert.equal(language, 'text', lesson + ': expected output must be text')
      assert.notEqual(program, undefined, lesson + ': expected output without a program')
      const filename = 'tutorial-' + index++ + '.ts'
      writeFileSync(join(scratch, filename), program + '\n')
      assert.equal(run([filename], 0, scratch), content, lesson + ': example ' + checked)
      program = undefined
      checked++
    }
    assert.equal(program, undefined, lesson + ': missing expected output')
    assert.ok(checked, lesson + ' should have at least one runnable program')
  }

  const config = join(scratch, 'tsconfig.json')
  writeFileSync(
    config,
    JSON.stringify({
      extends: '../tsconfig.base.json',
      compilerOptions: { noEmit: true, lib: ['ES2024'] },
      include: ['tutorial-*.ts'],
    }),
  )
  run(['node_modules/typescript/bin/tsc', '-p', config])
})

const exampleOutputs = {
  '01-first-plugin.ts': '{"kind":"value","value":"Available commands: help"}',
  '02-remove-plugin.ts': '{"kind":"value","value":"Available commands: help"}\n{"kind":"absent"}',
  '03-share-notes.ts':
    'Before storage {"kind":"absent"}\nList {"kind":"value","value":"Learn Cordis\\nWrite a plugin"}',
  '04-read-in-a-handler.ts':
    'First preview {"kind":"value","value":"Notebook\\n- Learn Cordis"}\nSecond preview {"kind":"value","value":"Notebook\\n- Learn Cordis\\n- Write a plugin"}',
  '05-own-a-database.ts': [
    'With storage removed {"kind":"absent"}',
    'After reopening the file {"kind":"value","value":"Saved to SQLite"}',
    'Connections ["open 1","close 1","open 2","close 2"]',
  ].join('\n'),
  '06-prepare-a-database.ts': [
    'While opening storage {"kind":"absent"}',
    'After startup {"kind":"value","value":"Ready after startup"}',
    'Connections ["open 1","close 1"]',
  ].join('\n'),
  '07-restart-with-a-held-read.ts': [
    'New request during restart {"kind":"absent"}',
    'While the old preview waits {"drained":false,"connections":["open 1"]}',
    'Admitted preview {"kind":"value","value":"Before restart -> Before restart"}',
    'After restart {"kind":"value","value":"Before restart"}',
    'Connections ["open 1","close 1","open 2"]',
  ].join('\n'),
  '08-combine-plugins.ts': [
    'Two help plugins {"kind":"conflict"}',
    'One help plugin {"kind":"value","value":"Available commands: help"}',
    'Limit with override {"kind":"value","value":5}',
    'Add with override {"kind":"value","value":"Maximum note length is 5."}',
    'Limit after unloading override {"kind":"value","value":20}',
    'Add after unloading override {"kind":"value","value":"Note added."}',
  ].join('\n'),
  '09-publish-a-note-event.ts': [
    'First add {"kind":"value","value":"Notified 2 listeners."}',
    'Second add {"kind":"value","value":"Notified 1 listeners."}',
    'Delivered notes ["first: Learn Cordis","second: Learn Cordis","second: Write a plugin"]',
  ].join('\n'),
  'lint/unknown.ts': 'Imported {"kind":"value","value":"Notes from a real file"}',
}

for (const [stage, output] of Object.entries(exampleOutputs)) {
  test('Standalone notebook checkpoint ' + stage, () => {
    assert.equal(run([example + stage]), output)
  })
}

test('Notebook checkpoints pass TypeScript', () => {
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
