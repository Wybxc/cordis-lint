import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { once } from 'node:events'
import {
  mkdirSync,
  mkdtempSync,
  readFileSync,
  readdirSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from 'node:fs'
import { createRequire } from 'node:module'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { createCertifiedSite } from '../../examples/basic/serve-certified.mjs'

const fromRoot = createRequire(import.meta.url)
const cli = fileURLToPath(
  new URL('../../packages/eslint-plugin-cordis/bin/cordis-lint.mjs', import.meta.url),
)
const sample = readFileSync(new URL('../../examples/basic/certified.ts', import.meta.url), 'utf8')
const sentinel = 'The selected fixture was executed as JavaScript.'

function sourceFixture(context, source = sample) {
  const root = mkdtempSync(join(tmpdir(), 'cordis-certified-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  mkdirSync(join(root, 'node_modules'))
  symlinkSync(
    dirname(dirname(fromRoot.resolve('cordis-safe'))),
    join(root, 'node_modules', 'cordis-safe'),
    'junction',
  )
  writeFileSync(join(root, 'package.json'), JSON.stringify({ type: 'module' }))
  writeFileSync(
    join(root, 'tsconfig.json'),
    JSON.stringify({
      compilerOptions: {
        module: 'NodeNext',
        moduleResolution: 'NodeNext',
        target: 'ES2022',
        strict: true,
        types: [],
        outDir: 'emitted-js',
      },
      files: ['certified.ts'],
    }),
  )
  writeFileSync(join(root, 'certified.ts'), `${source}\nthrow new Error(${JSON.stringify(sentinel)})\n`)
  return root
}

function compile(root, ...options) {
  const args = [
    'compile',
    '--project',
    'tsconfig.json',
    '--entry',
    'certified.ts',
    '--export',
    'sitePlan',
    '--format',
    'json',
    ...options,
  ]
  const result = spawnSync(process.execPath, [cli, ...args], { cwd: root, encoding: 'utf8' })
  if (result.error) throw result.error
  assert.equal(result.stderr, '', result.stderr)
  assert.ok(!result.stdout.includes(sentinel))
  return { status: result.status, report: JSON.parse(result.stdout) }
}

async function listen(context, server) {
  const listening = once(server, 'listening')
  server.listen(0, '127.0.0.1')
  await listening
  context.after(async () => {
    const closed = once(server, 'close')
    server.close()
    await closed
  })
  const { port } = server.address()
  return async (route) => {
    const response = await fetch(`http://127.0.0.1:${port}${route}`)
    return { status: response.status, body: await response.json() }
  }
}

const ok = (status) => ({ status: 200, body: { status } })
const missing = { status: 404, body: { error: 'route-unavailable' } }

test('compile statically renders a typed helper, immutable configuration, and optional effects into a runnable HTTP plan', async (context) => {
  const root = sourceFixture(context)
  const before = readdirSync(root).sort()
  const result = compile(root, '--output', 'site.plan.json')
  assert.equal(result.status, 0, JSON.stringify(result.report))
  assert.equal(result.report.formatVersion, 1)
  assert.equal(result.report.verdict, 'admitted')
  assert.equal(result.report.evidence.kind, 'interpreted-elaboration')
  assert.deepEqual(result.report.diagnostics, [])
  assert.deepEqual(readdirSync(root).sort(), [...before, 'site.plan.json'].sort())
  const declaration = JSON.parse(readFileSync(join(root, 'site.plan.json'), 'utf8'))
  const inline = compile(root)
  assert.equal(inline.status, 0)
  assert.deepEqual(inline.report.plan, declaration)
  assert.deepEqual(declaration.components.extension.requires, ['routes'])
  assert.deepEqual(declaration.components.extension.optional, ['search'])
  assert.deepEqual(
    declaration.components.extension.variants.map(({ when }) => when),
    [['search']],
  )

  const { runtime, server, extension } = createCertifiedSite(declaration)
  // The host keeps the admitted values even after its original JSON changes.
  declaration.components.extension.program.find(({ slot }) => slot === '/ready').value.status =
    'changed'
  const get = await listen(context, server)
  assert.deepEqual(await get('/ready'), ok('ready'))
  assert.deepEqual(await get('/help'), ok('help'))
  assert.deepEqual(await get('/search'), ok('local lookup'))

  const search = runtime.install('searchProvider')
  runtime.settle()
  assert.deepEqual(await get('/search'), ok('search enabled'))
  assert.deepEqual(runtime.read('search', 'queryable'), { kind: 'value', value: 'available' })
  runtime.dispose(search)
  runtime.settle()
  assert.deepEqual(await get('/search'), ok('local lookup'))
  runtime.dispose(extension)
  runtime.settle()
  assert.deepEqual(await Promise.all(['/ready', '/help', '/search'].map(get)), [
    missing,
    missing,
    missing,
  ])
})

test('an unsupported ambient operation in an optional projection leaves its destinations untouched', (context) => {
  const staticBranch = "{ status: 'search enabled' }"
  assert.ok(sample.includes(staticBranch))
  const root = sourceFixture(context, sample.replace(staticBranch, '{ status: String(Date.now()) }'))
  const original = readdirSync(root).sort()
  const result = compile(root, '--output', 'rejected.plan.json')
  assert.equal(result.status, 1)
  assert.equal(result.report.verdict, 'unknown')
  assert.equal(result.report.plan, undefined)
  assert.ok(result.report.diagnostics.length > 0)
  assert.deepEqual(readdirSync(root).sort(), original)

  const existing = 'previous output\n'
  writeFileSync(join(root, 'saved.plan.json'), existing)
  const preserved = compile(root, '--output', 'saved.plan.json')
  assert.equal(preserved.status, 1)
  assert.equal(preserved.report.verdict, 'unknown')
  assert.equal(readFileSync(join(root, 'saved.plan.json'), 'utf8'), existing)
})
