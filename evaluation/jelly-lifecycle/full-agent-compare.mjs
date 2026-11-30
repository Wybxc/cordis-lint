import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync, writeFileSync } from 'node:fs'
import { relative, resolve } from 'node:path'
import { parseArgs } from 'node:util'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'

const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const entry = 'examples/agent-harness/main.ts'
const native = 'examples/agent-harness/native.ts'
const app = 'examples/agent-harness/app.ts'
const domain = 'examples/agent-harness/domain.ts'
const config = 'examples/agent-harness/tsconfig.json'
const cli = 'packages/eslint-plugin-cordis/bin/cordis-lint.mjs'
const memoryLimitMiB = 640
const timeoutSeconds = 30
const opaquePackages = ['cordis']

function sources() {
  return new Map(
    [entry, native, app, domain, config].map((file) => {
      const name = realpathSync(resolve(root, file))
      const text = readFileSync(name, 'utf8')
      const sha256 = createHash('sha256').update(text).digest('hex')
      return [file, { sha256, node: ts.createSourceFile(name, text, ts.ScriptTarget.Latest, true) }]
    }),
  )
}

function span({ node, sha256 }, target) {
  return { file: node.fileName, start: target.getStart(node), end: target.end, sha256 }
}

function matching(source, test) {
  const matches = []
  function visit(node) {
    if (test(node)) matches.push(node)
    ts.forEachChild(node, visit)
  }
  visit(source.node)
  assert.equal(matches.length, 1)
  return span(source, matches[0])
}

function call(source, expression) {
  return matching(
    source,
    (node) =>
      (ts.isCallExpression(node) || ts.isNewExpression(node)) &&
      node.expression.getText(source.node) === expression,
  )
}

function declaration(source, name) {
  return matching(source, (node) => ts.isFunctionDeclaration(node) && node.name?.text === name)
}

function sameSite(left, right) {
  return (
    left.file === right.file &&
    left.start === right.start &&
    left.end === right.end &&
    left.sha256 === right.sha256
  )
}

function showSite(site) {
  return { ...site, file: relative(root, site.file) }
}

function runCandidates(engineDir, flags) {
  const start = performance.now()
  const child = spawnSync(
    process.execPath,
    [
      cli,
      'candidates',
      '--jelly',
      engineDir,
      '--entry',
      entry,
      '--base-dir',
      '.',
      '--project',
      config,
      '--jelly-memory',
      String(memoryLimitMiB),
      '--jelly-timeout',
      String(timeoutSeconds),
      '--multicast',
      '--middleware',
      '--strict',
      '--format',
      'json',
      ...flags,
    ],
    { cwd: root, encoding: 'utf8', maxBuffer: 8 * 1024 * 1024, timeout: 45_000 },
  )
  if (child.error) throw child.error
  assert.equal(child.status, 1, child.stderr)
  return { elapsedMs: Math.round(performance.now() - start), report: JSON.parse(child.stdout) }
}

const { values } = parseArgs({
  options: { jelly: { type: 'string' }, output: { type: 'string' } },
})
if (!values.jelly) throw new Error('Expected --jelly pointing to the pinned Jelly checkout.')
const engineDir = realpathSync(values.jelly)
const inputs = sources()
const importSite = call(inputs.get(entry), 'import')
const createSite = call(inputs.get(entry), 'create')
const externalConstructor = call(inputs.get(native), 'Context')
const multicastSite = call(inputs.get(app), 'turn.use(SessionPublish).completed')
const pipelineSite = call(inputs.get(app), 'turn.use(PipelineRun).pipeline')
const queries = [importSite, createSite, externalConstructor]

const full = runCandidates(engineDir, [])
assert.equal(full.report.engine.diagnostics.stopped, 'memory-limit')
assert.equal(full.report.coverage.status, 'unknown')
assert.deepEqual(full.report.engine.modeledCalls, [])

const cut = runCandidates(engineDir, ['--jelly-opaque-package', ...opaquePackages])
const { engine, coverage } = cut.report
assert.equal(engine.diagnostics.stopped, undefined)
assert.equal(engine.diagnostics.errors, 0)
assert.equal(engine.diagnostics.incomplete, true)
assert.deepEqual(engine.diagnostics.opaquePackages, opaquePackages)
assert.equal(coverage.status, 'unknown')

const dispatches = [
  ['multicast', 'multicast-dispatch', multicastSite],
  ['middleware', 'middleware-dispatch', pipelineSite],
].map(([profile, kind, site]) => {
  const rows = engine.modeledCalls.filter((row) => row.kind === kind && sameSite(row.site, site))
  assert.equal(rows.length, 1)
  const decision = cut.report[profile].find((item) => sameSite(item.source.site, site))
  assert.equal(decision?.verdict, 'unknown')
  return { kind, site: showSite(site), target: showSite(rows[0].entry), verdict: decision.verdict }
})

const start = performance.now()
const raw = await analyzeJelly({
  engineDir,
  baseDir: root,
  projectConfig: config,
  entries: [entry],
  timeoutSeconds,
  memoryLimitMiB,
  opaquePackages,
  observeInputs: true,
  queries,
})
const rawElapsedMs = Math.round(performance.now() - start)
assert.deepEqual(raw.engine, engine.engine)
assert.equal(raw.diagnostics.stopped, undefined)
assert.equal(raw.diagnostics.errors, 0)
assert.deepEqual(raw.diagnostics.opaquePackages, opaquePackages)

const parsed = new Map(raw.inputs.map((input) => [input.canonical, input.sha256]))
for (const file of [entry, native, app, domain]) {
  const { node, sha256 } = inputs.get(file)
  assert.equal(parsed.get(node.fileName), sha256)
}

const [loading, creation, constructor] = raw.raw
assert.equal(loading.status, 'mapped')
assert.equal(loading.native, true)
assert.equal(creation.status, 'mapped')
assert.equal(creation.targets.length, 2)
for (const [file, name] of [
  [app, 'createManagedHarness'],
  [native, 'createNativeHarness'],
]) {
  const authored = declaration(inputs.get(file), name)
  assert.ok(
    creation.targets.some(
      (target) =>
        target.file === authored.file &&
        target.sha256 === authored.sha256 &&
        authored.start <= target.start &&
        target.end === authored.end,
    ),
  )
}
assert.equal(constructor.status, 'mapped')
assert.equal(constructor.external, true)
assert.deepEqual(constructor.targets, [])

const hashes = (rows) => Object.fromEntries([...rows].map(([file, source]) => [file, source.sha256]))
assert.deepEqual(hashes(sources()), hashes(inputs))
const result = {
  schema: 'cordis-full-agent-jelly-budget-comparison-v1',
  node: process.versions.node,
  engine: engine.engine,
  entry,
  inputDigests: hashes(inputs),
  limits: { memoryLimitMiB, timeoutSeconds },
  full: { elapsedMs: full.elapsedMs, diagnostics: full.report.engine.diagnostics, strictExit: 1 },
  opaque: {
    elapsedMs: cut.elapsedMs,
    diagnostics: engine.diagnostics,
    coverage: coverage.status,
    strictExit: 1,
    dispatches,
  },
  rawOpaque: {
    elapsedMs: rawElapsedMs,
    diagnostics: raw.diagnostics,
    dynamicImport: showSite(loading.site),
    createTargets: creation.targets.map(showSite),
    nativeConstructor: { site: showSite(constructor.site), external: constructor.external },
  },
}
const json = JSON.stringify(result, null, 2) + '\n'
if (values.output) writeFileSync(values.output, json)
else process.stdout.write(json)
