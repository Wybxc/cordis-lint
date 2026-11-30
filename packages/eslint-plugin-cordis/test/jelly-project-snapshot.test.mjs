import assert from 'node:assert/strict'
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import test from 'node:test'
import { createJellyProjectSnapshot } from '../lib/analyzer/jelly-project-snapshot.js'

function fixture(t) {
  const root = mkdtempSync(join(tmpdir(), 'cordis-compiler-snapshot-'))
  t.after(() => rmSync(root, { recursive: true, force: true }))
  const path = (name) => join(root, name)
  function write(name, value) {
    mkdirSync(dirname(path(name)), { recursive: true })
    writeFileSync(path(name), typeof value === 'string' ? value : JSON.stringify(value))
  }
  const options = { noLib: true, module: 'NodeNext', types: [] }
  return { path, write, options }
}

test('compiler snapshot retains absent module probes and inherited config inputs', (t) => {
  const { path, write, options } = fixture(t)
  write('base.json', { compilerOptions: { ...options, strict: true } })
  write('tsconfig.json', { extends: './base.json', files: ['main.ts'] })
  write('main.ts', "import { value } from './choice'; export const result = value")
  write('choice/index.ts', 'export const value = 1')

  const inherited = createJellyProjectSnapshot(path('tsconfig.json'))
  assert.ok(inherited.program.getSourceFile(path('choice/index.ts')))
  assert.equal(inherited.current(), true)

  write('choice.ts', 'export const value = 2')
  assert.equal(inherited.current(), false)
  rmSync(path('choice.ts'))
  assert.equal(inherited.current(), false)

  const restored = createJellyProjectSnapshot(path('tsconfig.json'))
  assert.equal(restored.digest, inherited.digest)
  assert.equal(restored.current(), true)
  write('base.json', { compilerOptions: { ...options, strict: false } })
  assert.equal(restored.current(), false)
  assert.notEqual(createJellyProjectSnapshot(path('tsconfig.json')).digest, restored.digest)
})

test('compiler snapshot retains installed declarations and their nearest provenance manifest', (t) => {
  const { path, write, options } = fixture(t)
  const declaration = 'node_modules/peer/internal/value.d.ts'
  write('tsconfig.json', { compilerOptions: options, files: ['main.ts'] })
  write('main.ts', "export { value } from './node_modules/peer/internal/value'")
  write('node_modules/peer/package.json', { name: 'peer', version: '1.0.0' })
  write(declaration, 'export const value: number')

  const original = createJellyProjectSnapshot(path('tsconfig.json'))
  assert.ok(original.program.getSourceFile(path(declaration)))
  assert.equal(original.current(), true)
  write('node_modules/peer/internal/package.json', { name: 'other', version: '2.0.0' })
  assert.equal(original.current(), false)

  const afterManifest = createJellyProjectSnapshot(path('tsconfig.json'))
  assert.equal(afterManifest.current(), true)
  write(declaration, 'export const value: string')
  assert.equal(afterManifest.current(), false)
})
