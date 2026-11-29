import assert from 'node:assert/strict'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { test } from 'node:test'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'
import { providerEntry, providerSource, providerSubjects } from './provider-oracle.mjs'

const engineDir = process.env.CORDIS_JELLY_ROOT
const source = `
const host = {}
function skippedKey() {}
function actualArgument() {}
function unopenedLease() {}
function child(scope) { return scope }
function provider(scope, callback) {
  const record = { fork: scope.withScope }
  const { fork } = record
  fork(child)
  callback()
}
function driver(signal) { return unopenedLease }
host.dispatch(skippedKey, actualArgument)
const resource = host.acquire('example', { acquire: driver, release() {} })
resource()
throw new Error('Static analysis must never run the source.')
`

test(
  'the installed Jelly solver propagates exact framework operands and scope callback candidates',
  {
    skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge',
  },
  async () => {
    const baseDir = await mkdtemp(join(tmpdir(), 'cordis-jelly-model-'))
    const file = join(baseDir, 'driver.mjs')
    await writeFile(file, source)
    function span(text) {
      const start = source.indexOf(text)
      assert.ok(start >= 0 && start === source.lastIndexOf(text))
      return { file, start, end: start + text.length }
    }
    const dispatch = span('host.dispatch(skippedKey, actualArgument)')
    const provider = span(
      source.slice(source.indexOf('function provider'), source.indexOf('\nfunction driver')),
    )
    const child = span('function child(scope) { return scope }')
    const fork = span('fork(child)')
    const argument = span('function actualArgument() {}')
    const invoke = span('  callback()'.trim())
    const acquire = span("host.acquire('example', { acquire: driver, release() {} })")
    const driver = span('function driver(signal) { return unopenedLease }')
    const resourceResult = span('resource()')
    try {
      const report = await analyzeJelly({
        engineDir,
        baseDir,
        entries: [file],
        queries: [dispatch, fork, invoke, acquire, resourceResult],
        frameworkCalls: [
          {
            kind: 'provider-operation',
            site: dispatch,
            entry: provider,
            argumentOffset: 1,
            scopeIndex: 0,
          },
          { kind: 'resource-acquire', site: acquire, entry: driver, argumentOffset: 2 },
        ],
      })
      assert.equal(report.diagnostics.errors, 0)
      assert.equal(report.diagnostics.incomplete, false)
      assert.deepEqual(report.unresolved, [])
      assert.ok(
        report.raw.every(({ status, targets }) => status === 'mapped' && targets.length === 0),
        JSON.stringify(report.raw),
      )
      assert.deepEqual(
        report.augmented.map(({ targets }) => targets.map(({ start, end }) => [start, end])),
        [provider, child, argument, driver].map(({ start, end }) => [[start, end]]).concat([[]]),
      )
      assert.ok(
        report.modeledCalls.some(
          ({ kind, site, entry }) =>
            kind === 'with-scope' && site.start === fork.start && entry.start === child.start,
        ),
      )
      await assert.rejects(
        analyzeJelly({
          engineDir,
          baseDir,
          entries: [file],
          queries: [{ ...dispatch, sha256: 'wrong' }],
        }),
        /Invalid Jelly source span/,
      )
    } finally {
      await rm(baseDir, { recursive: true, force: true })
    }
  },
)

test(
  'a named NodeNext project resolves the original ProviderScope fixture in the workspace',
  {
    skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge',
  },
  async () => {
    const baseDir = fileURLToPath(new URL('../../', import.meta.url))
    const directory = await mkdtemp(join(tmpdir(), 'cordis-jelly-project-'))
    const projectConfig = join(directory, 'provider-analysis.json')
    await writeFile(
      projectConfig,
      JSON.stringify({
        extends: resolve(baseDir, 'tsconfig.base.json'),
        files: [resolve(baseDir, providerSource)],
      }),
    )
    const { hostRoute, routeHandler, providerCall, providerHandler, fork, child, helpers } =
      providerSubjects(baseDir)
    try {
      const report = await analyzeJelly({
        engineDir,
        baseDir,
        projectConfig,
        entries: [providerEntry],
        queries: [hostRoute, providerCall, ...helpers, fork],
        frameworkCalls: [
          {
            kind: 'callback-dispatch',
            site: hostRoute,
            entry: routeHandler,
            argumentOffset: 1,
            scopeIndex: 1,
          },
          {
            kind: 'provider-operation',
            site: providerCall,
            entry: providerHandler,
            argumentOffset: 0,
            scopeIndex: 0,
          },
        ],
      })
      assert.equal(report.diagnostics.incomplete, false, JSON.stringify(report.diagnostics.issues))
      assert.deepEqual(report.unresolved, [])
      assert.deepEqual(
        report.raw.map(({ targets }) => targets.length),
        [0, 0, 1, 1, 1],
      )
      assert.deepEqual(
        report.augmented.map(({ targets }) => targets.length),
        [1, 1, 1, 1, 1],
      )
      assert.deepEqual(
        report.modeledCalls.map(({ kind, site, entry }) => [kind, site.start, entry.start]),
        [
          ['callback-dispatch', hostRoute.start, routeHandler.start],
          ['provider-operation', providerCall.start, providerHandler.start],
          ['with-scope', fork.start, child.start],
        ],
      )
    } finally {
      await rm(directory, { recursive: true, force: true })
    }
  },
)
