import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { existsSync, mkdtempSync, realpathSync, rmSync, symlinkSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { analyzeEffectsSource } from 'eslint-plugin-cordis/analyzer'
import { inspectWorkerSource } from '../lib/analyzer/worker-source.js'

function fixture(context) {
  const directory = realpathSync(
    mkdtempSync(fileURLToPath(new URL('./.worker-source-', import.meta.url))),
  )
  context.after(() => rmSync(directory, { recursive: true, force: true }))
  const author = join(directory, 'host.mts')
  const entry = join(directory, 'worker.mjs')
  const moduleUrl = "new URL('./worker.mjs', import.meta.url)"
  function prepare(payload, script = moduleUrl, options = '', extra = '', includeEntry = true) {
    writeFileSync(entry, payload)
    writeFileSync(
      author,
      `import { defineComponent } from 'cordis-safe'
       import { workerDriver as launch } from 'cordis-safe/worker'
       ${extra}
       defineComponent({ name: 'source fixture' }, ctx => {
         ctx.start(async startup => {
           await startup.acquire(launch(${script}${options}))
         })
       })`,
    )
    const program = ts.createProgram(includeEntry ? [author, entry] : [author], {
      allowJs: true,
      checkJs: false,
      noEmit: true,
      module: ts.ModuleKind.NodeNext,
      target: ts.ScriptTarget.ES2022,
      types: ['node'],
      strict: true,
      skipLibCheck: true,
    })
    const source = program.getSourceFile(author)
    const claims = analyzeEffectsSource(program, source).obligations.filter(
      ({ evidence }) => evidence.builtInDriver?.kind === 'node-worker-thread',
    )
    assert.equal(claims.length, 1)
    const [claim] = claims
    return {
      inspect: (selected = claim) => inspectWorkerSource(program, source, selected, directory),
      claim,
    }
  }
  return { directory, entry, prepare }
}

const readPayload = `
import { parentPort as host, workerData as data } from 'node:worker_threads'
import { readFile as fetchFile } from 'node:fs/promises'
const read = fetchFile
const path = data.path
const text = await read(path, 'utf8')
host?.postMessage({ text })
`

test('exact Worker module provenance binds a closed read-only Node payload', (context) => {
  const { prepare, entry } = fixture(context)
  const { inspect, claim } = prepare(readPayload)
  const report = inspect()
  assert.equal(report.source, claim)
  assert.equal(report.entry.status, 'bound')
  assert.equal(report.entry.mode, 'module-url')
  assert.equal(report.entry.path, entry)
  assert.equal(report.entry.file, entry)
  assert.equal(report.entry.sha256, createHash('sha256').update(readPayload).digest('hex'))
  assert.equal(report.readOnly.verdict, 'verified')
  assert.deepEqual(
    report.readOnly.effects.map(({ kind, module, member }) => [kind, module, member]),
    [
      ['filesystem-read', 'node:fs/promises', 'readFile'],
      ['worker-message', 'node:worker_threads', 'parentPort.postMessage'],
    ],
  )
  assert.equal(
    inspect({ ...claim }),
    undefined,
    'facts from outside the bound compiler report are not accepted',
  )
  assert.equal(prepare(readPayload, JSON.stringify(entry)).inspect().entry.mode, 'absolute-path')
})

test('read-only Worker evidence requires current source and an independently resolved path', (context) => {
  const { prepare, entry, directory } = fixture(context)
  const unattached = prepare(readPayload, undefined, '', '', false).inspect()
  assert.equal(unattached.entry.status, 'bound')
  assert.equal(unattached.readOnly.verdict, 'unknown')
  const { inspect } = prepare(readPayload)
  writeFileSync(entry, readPayload + '\n// application edit\n')
  assert.equal(inspect().readOnly.verdict, 'unknown')

  const alias = join(directory, 'alias.mjs')
  symlinkSync(entry, alias)
  const symlink = prepare(readPayload, "new URL('./alias.mjs', import.meta.url)").inspect()
  assert.equal(symlink.entry.status, 'bound')
  assert.equal(symlink.entry.path, alias)
  assert.equal(symlink.entry.file, entry)
  assert.equal(symlink.readOnly.verdict, 'verified')

  for (const expression of [
    "'./worker.mjs'",
    'computed()',
    "new URL('./worker.mjs?other', import.meta.url)",
  ]) {
    const report = prepare(readPayload, expression, '', 'declare function computed(): string').inspect()
    assert.equal(report.entry.status, 'unknown', expression)
    assert.equal(report.readOnly.verdict, 'unknown', expression)
  }
  const dynamicOptions = prepare(
    readPayload,
    undefined,
    ', options',
    'const options = { data: { sample: 1 } }',
  ).inspect()
  assert.equal(dynamicOptions.entry.status, 'unknown')
})

test('authenticated writes are reported without certifying opaque or unsupported Worker behavior', (context) => {
  const { prepare, directory } = fixture(context)
  const output = join(directory, 'expected-output.txt')
  const writer = `
import { writeFileSync as save } from 'node:fs'
const write = save
write(${JSON.stringify(output)}, 'example')
`
  const report = prepare(writer).inspect()
  assert.equal(report.entry.status, 'bound')
  assert.equal(report.readOnly.verdict, 'refuted')
  assert.equal(report.readOnly.witness.kind, 'filesystem-write')
  assert.equal(report.readOnly.witness.member, 'writeFileSync')
  assert.equal(report.readOnly.conditionalOn, 'worker-entry-and-normal-prefix')
  assert.equal(existsSync(output), false, 'the payload was inspected without executing it')
  const conditional = prepare(writer.replace('write(', 'if (false) write(')).inspect()
  assert.equal(conditional.readOnly.verdict, 'unknown')
  assert.deepEqual(
    conditional.readOnly.effects.map(({ kind }) => kind),
    ['filesystem-write'],
  )
  const unsupportedFlags = prepare(readPayload.replace("'utf8'", "{ flag: 'r+' }")).inspect()
  assert.equal(unsupportedFlags.readOnly.verdict, 'unknown')
  assert.deepEqual(
    unsupportedFlags.readOnly.effects.map(({ kind }) => kind),
    ['filesystem-access', 'worker-message'],
  )
  const local = "const save = (path) => path; save('./expected-output.txt')"
  assert.equal(prepare(local).inspect().readOnly.verdict, 'unknown')
  assert.deepEqual(prepare(local).inspect().readOnly.effects, [])
  writeFileSync(join(directory, 'external.mjs'), 'export const placeholder = 1')
  const imported = prepare("import './external.mjs';" + readPayload).inspect()
  assert.equal(imported.readOnly.verdict, 'unknown')
  assert.match(imported.readOnly.reason, /imports/)
})
