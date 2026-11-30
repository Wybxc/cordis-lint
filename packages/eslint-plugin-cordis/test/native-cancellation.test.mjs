import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'
import ts from 'typescript'
import { nativeCancellationSlices } from '../lib/analyzer/native-cancellation.js'

function scan(file, code) {
  writeFileSync(file, code)
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    noEmit: true,
    types: [],
  })
  return nativeCancellationSlices(program, program.getSourceFile(file))
}

test('a cancellation fence checks the same private phase and cannot invoke the selected work', (context) => {
  const directory = mkdtempSync(join(tmpdir(), 'cordis-cancellation-slice-'))
  context.after(() => rmSync(directory, { recursive: true, force: true }))
  const file = join(directory, 'queue.mts')
  const source = `
export function openQueue(host: { ready(): Promise<string[]> }) {
  const marker = { status: 'idle' }
  function stop() {
    if (marker.status !== 'running') return false
    marker.status = 'stopped'
    return true
  }
  async function consume() {
    marker.status = 'running'
    const entries = await host.ready()
    for (const entry of entries) {
      /* FENCE */
      const result = await deliver(entry)
      if (result.accepted !== true) continue
    }
  }
  async function deliver(_entry: string): Promise<{ accepted: boolean }> {
    return { accepted: false }
  }
  return { stop, consume }
}`
  const states = (fence) => scan(file, source.replace('/* FENCE */', fence))
  const phases = (slices) => slices.map(({ path, status }) => [path, status])
  const paths = (status) => [
    ['first-iteration', status],
    ['next-iteration', status],
  ]
  assert.deepEqual(phases(states('')), paths('unfenced'))
  const safe = states("if (marker.status !== 'running') return")
  assert.deepEqual(phases(safe), paths('fenced'))
  assert.ok(
    safe.every(({ assumptions }) => assumptions.includes('cancel-write-during-selected-suspension')),
  )
  const nested = states("if (marker.status !== 'running') { if (false) {} else { return false } }")
  assert.deepEqual(phases(nested), paths('fenced'))
  const caught = states(
    "if (marker.status !== 'running') { try { throw 0 } catch (caught) { return false } finally {} }",
  )
  assert.deepEqual(phases(caught), paths('fenced'))
  const overridden = states(
    "if (marker.status !== 'running') { try { return false } finally { return deliver(entry) } }",
  )
  assert.deepEqual(phases(overridden), paths('unresolved'))
  const opaque = states("if (marker.status !== 'running') { if (entry.length === 0) return false }")
  assert.deepEqual(phases(opaque), paths('unresolved'))
  assert.ok(opaque.every(({ reason }) => reason.includes('opaque guard')))
  for (const exit of ['break', 'continue']) {
    assert.deepEqual(phases(states("if (marker.status !== 'running') " + exit)), paths('fenced'))
  }
  assert.deepEqual(
    phases(states("if (marker.status !== 'running') return deliver(entry)")),
    paths('unresolved'),
  )
  const escaped = states(
    "const envelope = { marker }; void envelope; if (marker.status !== 'running') return",
  )
  assert.deepEqual(phases(escaped), paths('unresolved'))
  assert.ok(escaped.every(({ reason }) => reason.includes('escape')))
})
