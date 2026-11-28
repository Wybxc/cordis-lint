import assert from 'node:assert/strict'
import { once } from 'node:events'
import { mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from 'node:fs'
import { open } from 'node:fs/promises'
import { createRequire } from 'node:module'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { test } from 'node:test'
import { pathToFileURL } from 'node:url'
import { componentsOf, createResourceRuntime, createRuntime } from 'cordis-safe'
import ts from 'typescript'
import { createRouteServer } from '../../examples/http-server/http-host.mjs'

const fromRoot = createRequire(import.meta.url)

const authoringSource = `import { createComponentAuthoring, defineRenderService } from 'cordis-safe'

type Response = { status: string }
type Page = { path: string; response: Response }
type SiteConfig = { pages: readonly Page[]; searchLabel: string }

const routes = defineRenderService('routes', {
  register: (path: string, value: Response) => ({ slot: path, value }),
})
const search = defineRenderService('search', {
  index: (label: string) => ({ slot: 'queryable', value: label }),
})
const site = createComponentAuthoring({ routes, search })

function registerRoutes(service: { register(path: string, response: Response): void }, pages: readonly Page[]) {
  for (const page of pages) service.register(page.path, page.response)
}

const web = site.defineComponent({ provides: ['routes'] }, (ctx) => ctx.provide('routes'))
const searchProvider = site.defineComponent({ provides: ['search'] }, (ctx) => ctx.provide('search'))
const plugin = site.defineComponent({ requires: ['routes'], optional: ['search'] }, (ctx, config: SiteConfig) => {
  const http = ctx.use('routes')
  registerRoutes(http, config.pages)
  const extension = ctx.optional('search')
  if (extension) {
    extension.index(config.searchLabel)
    http.register('/search', { status: 'search enabled' })
  } else {
    http.register('/search', { status: 'local lookup' })
  }
})

export const sitePlan = site.elaboratePlan({
  config: { pages: [{ path: '/ready', response: { status: 'ready' } }, { path: '/help', response: { status: 'help' } }], searchLabel: 'available' },
  components: { web, searchProvider, plugin },
}, { trust: 'execute-render-callbacks' })

const jobs = defineRenderService('jobs', {
  announce: (name: string) => ({ slot: 'owner', value: name }),
})
const resources = createComponentAuthoring({ jobs })
type JobConfig = { filename: string; name: string }
const host = resources.defineComponent({ provides: ['jobs'] }, (ctx) => ctx.provide('jobs'))
const reporter = resources.defineComponent({ requires: ['jobs'] }, (ctx, config: JobConfig) => {
  ctx.use('jobs').announce(config.name)
  ctx.acquire('jobs', 'open-report', { slot: 'report', value: config.filename })
})
export const resourcePlan = resources.elaboratePlan({
  config: { filename: 'report.txt', name: 'report-worker' },
  components: { host, reporter },
}, { trust: 'execute-render-callbacks' })
`

async function compileFixture(context) {
  const directory = mkdtempSync(join(tmpdir(), 'cordis-constructed-effects-'))
  context.after(() => rmSync(directory, { recursive: true, force: true }))
  const modules = join(directory, 'node_modules')
  mkdirSync(modules)
  symlinkSync(
    dirname(dirname(fromRoot.resolve('cordis-safe'))),
    join(modules, 'cordis-safe'),
    'junction',
  )
  writeFileSync(join(directory, 'package.json'), JSON.stringify({ type: 'module' }))
  const source = join(directory, 'effects.ts')
  const outDir = join(directory, 'compiled')
  writeFileSync(source, authoringSource)
  const program = ts.createProgram([source], {
    module: ts.ModuleKind.NodeNext,
    moduleResolution: ts.ModuleResolutionKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
    types: [],
    outDir,
  })
  const diagnostics = ts.getPreEmitDiagnostics(program)
  assert.deepEqual(
    diagnostics.map((issue) => ts.flattenDiagnosticMessageText(issue.messageText, '\n')),
    [],
  )
  assert.equal(program.emit().emitSkipped, false)
  const compiled = await import(pathToFileURL(join(outDir, 'effects.js')).href)
  return { directory, ...compiled }
}

async function openHttp(context, runtime) {
  const server = createRouteServer((path) => runtime.read('routes', path))
  const listening = once(server, 'listening')
  server.listen(0, '127.0.0.1')
  await listening
  context.after(async () => {
    const closed = once(server, 'close')
    server.close()
    await closed
  })
  const { port } = server.address()
  return async (path) => {
    const response = await fetch(`http://127.0.0.1:${port}${path}`)
    return { status: response.status, body: await response.json() }
  }
}

const response = (status) => ({ status: 200, body: { status } })
const missing = { status: 404, body: { error: 'route-unavailable' } }
const absent = { kind: 'absent' }
const value = (value) => ({ kind: 'value', value })

test('a TypeScript helper loop renders domain route effects and optional worlds before HTTP activation', async (context) => {
  const { sitePlan } = await compileFixture(context)
  const declaration = componentsOf(sitePlan).plugin
  assert.deepEqual(declaration.requires, ['routes'])
  assert.deepEqual(declaration.optional, ['search'])
  assert.ok(declaration.variants.some(({ when }) => when.includes('search')))
  const runtime = createRuntime(sitePlan)
  runtime.install('web')
  const plugin = runtime.install('plugin')
  runtime.settle()
  const get = await openHttp(context, runtime)
  assert.deepEqual(await get('/ready'), response('ready'))
  assert.deepEqual(await get('/help'), response('help'))
  assert.deepEqual(await get('/search'), response('local lookup'))

  const search = runtime.install('searchProvider')
  runtime.settle()
  assert.deepEqual(await get('/search'), response('search enabled'))
  assert.deepEqual(runtime.read('search', 'queryable'), value('available'))
  assert.deepEqual(await get('/help'), response('help'))

  runtime.dispose(search)
  runtime.settle()
  assert.deepEqual(await get('/search'), response('local lookup'))
  assert.deepEqual(runtime.read('search', 'queryable'), absent)
  runtime.dispose(plugin)
  runtime.settle()
  assert.deepEqual(await Promise.all(['/ready', '/help', '/search'].map(get)), [
    missing,
    missing,
    missing,
  ])
})

test('a rendered acquisition opens a real file only when the bound driver runs and closes it on retirement', async (context) => {
  const { resourcePlan, directory } = await compileFixture(context)
  const filename = 'report.txt'
  const payload = 'rendered effect fixture\n'
  writeFileSync(join(directory, filename), payload)
  const handles = []
  const tokens = []
  const runtime = createResourceRuntime(resourcePlan, {
    'open-report': async ({ value, token }) => {
      assert.equal(value, filename)
      const handle = await open(join(directory, filename), 'r')
      handles.push(handle)
      tokens.push(token)
      return () => handle.close()
    },
  })
  try {
    await runtime.install('host')
    const reporter = await runtime.install('reporter')
    assert.deepEqual(handles, [])
    await runtime.settle()
    assert.equal(handles.length, 1)
    assert.deepEqual(runtime.inspect().held, tokens)
    assert.equal(await handles[0].readFile('utf8'), payload)
    assert.deepEqual(runtime.read('jobs', 'owner'), value('report-worker'))
    assert.deepEqual(runtime.read('jobs', 'report'), value(filename))

    await runtime.dispose(reporter)
    await runtime.settle()
    assert.deepEqual(runtime.read('jobs', 'owner'), absent)
    assert.deepEqual(runtime.read('jobs', 'report'), absent)
    assert.deepEqual(runtime.inspect().held, [])
    assert.deepEqual(runtime.inspect().released, tokens)
    assert.deepEqual(runtime.inspect().leaked, [])
    await assert.rejects(() => handles[0].stat(), { code: 'EBADF' })
  } finally {
    for (const handle of handles) await handle.close()
  }
})
