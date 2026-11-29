import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { mkdtempSync, readdirSync, readFileSync, realpathSync, rmSync, writeFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { tmpdir } from 'node:os'
import { dirname, isAbsolute, join, relative, resolve, sep } from 'node:path'
import { performance } from 'node:perf_hooks'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { parseArgs } from 'node:util'
import { runFixture } from '../examples/dsh-free-search-settings/fixture/run.mjs'

const root = fileURLToPath(new URL('../', import.meta.url))
const script = fileURLToPath(import.meta.url)
const corpus = 'benchmarks/corpora/recovery/'
const { values } = parseArgs({
  options: {
    analyzer: {
      type: 'string',
      default: join(root, 'packages/eslint-plugin-cordis/lib/analyzer/index.js'),
    },
    baseline: { type: 'string' },
    'report-only': { type: 'boolean' },
    worker: { type: 'string' },
  },
})
const analyzer = realpathSync(resolve(values.analyzer))
const digest = (bytes) => createHash('sha256').update(bytes).digest('hex')

function child(args) {
  const result = spawnSync(process.execPath, args, {
    cwd: root,
    encoding: 'utf8',
    timeout: 120_000,
    maxBuffer: 16 * 1024 * 1024,
  })
  if (result.error) throw result.error
  assert.equal(result.status, 0, result.stderr || result.stdout)
  return JSON.parse(result.stdout)
}

function anchor(text, marker) {
  const start = text.indexOf(marker)
  assert.ok(
    start >= 0 && text.lastIndexOf(marker) === start,
    'Expected one source occurrence: ' + marker,
  )
  return { start, end: start + marker.length, line: text.slice(0, start).split('\n').length }
}

function includesSite(item, range, site) {
  if (!site?.file || !site.line || !site.column || site.line > item.lineStarts.length) return false
  if (realpathSync(site.file) !== item.file) return false
  const offset = item.lineStarts[site.line - 1] + site.column - 1
  return offset >= range.start && offset < range.end
}

function readCases(manifest, observed) {
  assert.equal(observed.property, manifest.property)
  const skipped = new Set(observed.skipped.map(({ id }) => id))
  const receipts = new Map(observed.cases.map((row) => [row.id, row]))
  assert.equal(receipts.size, observed.cases.length)
  assert.equal(receipts.size + skipped.size, manifest.cases.length)
  return manifest.cases.flatMap((item) => {
    if (skipped.has(item.id)) return []
    const file = realpathSync(join(root, item.source))
    const bytes = readFileSync(file)
    const text = bytes.toString('utf8')
    const position = anchor(text, item.anchor)
    const sourceSha256 = digest(bytes)
    if (item.fixture === 'dsh-settings' && item.profile === 'native') {
      assert.equal(sourceSha256, manifest.published.sha256)
    }
    if (item.fixture === 'report-c2') assert.equal(sourceSha256, manifest.report.sha256)
    const receipt = receipts.get(item.id)
    assert.ok(receipt)
    assert.equal(receipt.source, item.source)
    assert.equal(receipt.line, position.line)
    assert.equal(receipt.truth, item.truth)
    const lineStarts = [0]
    for (const lineBreak of text.matchAll(/\n/g)) lineStarts.push(lineBreak.index + 1)
    return [{ ...item, file, text, position, receipt, lineStarts, sourceSha256 }]
  })
}

const routeRegistration = {
  'dsh-settings': { operation: 'inject', marker: 'ctx.inject(["webServer", "settings"], (sctx) => {' },
  'report-c2': { operation: 'effect', marker: 'ctx.effect(() => release)' },
}

function reportLoader(pin) {
  // Query Node from the fixture's own pinned host anchor, independently of the analyzer.
  const anchorFile = realpathSync(join(root, pin.host, 'package.json'))
  const hostRequire = createRequire(pathToFileURL(anchorFile))
  const entryFile = realpathSync(hostRequire.resolve('cordis'))
  const manifestFile = realpathSync(hostRequire.resolve('cordis/package.json'))
  const installed = JSON.parse(readFileSync(manifestFile, 'utf8'))
  assert.equal(installed.name, 'cordis')
  assert.equal(installed.version, pin.version)
  const declarationFile = realpathSync(join(dirname(manifestFile), installed.types))
  const insidePackage = (path) => {
    const offset = relative(dirname(manifestFile), path)
    return !isAbsolute(offset) && offset !== '..' && !offset.startsWith('..' + sep)
  }
  assert.ok(insidePackage(entryFile) && insidePackage(declarationFile))
  return {
    kind: 'node-cordis-resolution',
    package: installed.name,
    version: installed.version,
    anchorFile,
    entryFile,
    declarationFile,
    entrySha256: digest(readFileSync(entryFile)),
  }
}

function sameLoader(observed, expected) {
  if (!observed || !expected) return false
  return (
    observed.kind === expected.kind &&
    observed.package === expected.package &&
    observed.version === expected.version &&
    observed.anchorFile === expected.anchorFile &&
    observed.entryFile === expected.entryFile &&
    observed.declarationFile === expected.declarationFile &&
    observed.entrySha256 === expected.entrySha256
  )
}

function reportPremises(item, pin) {
  assert.equal(item.receipt.observed.kind, 'passed-test-assertions')
  const assertionLines = [
    "assert.deepEqual(await nativeGet(path), serving('native-settings-1'))",
    'assert.equal(contexts.length, 2)',
    'assert.equal(contexts[0], contexts[1])',
    'assert.equal(generations.length, 2)',
    "assert.deepEqual(generations[0].resolve(path), { kind: 'absent' })",
    "assert.deepEqual(generations[1].resolve(path), { kind: 'absent' })",
    "assert.equal(host.get('reportSettingsRunning'), true)",
    'assert.deepEqual(await nativeGet(path), unavailable)',
  ].map((marker) => anchor(item.text, marker).line)
  return {
    kind: 'pinned-executed-assertions',
    loader: reportLoader(pin),
    assertionLines,
    sameContext: true,
    dependencyReplaced: true,
    consumerReapplied: true,
    oldRouteWithdrawn: true,
  }
}

function nativePremises(items, manifest) {
  const result = new Map()
  const published = items.find(
    ({ fixture, profile }) => fixture === 'dsh-settings' && profile === 'native',
  )
  if (published) {
    const { status, recovery } = runFixture('settings', {
      observeRecovery: true,
      observeRecoveryPremises: true,
    })
    assert.equal(status, 0, 'The DSH premise run failed.')
    const { premises, ...http } = recovery.native
    assert.deepEqual({ kind: 'http-receipt', ...http }, published.receipt.observed)
    assert.equal(premises.sameContext, true)
    assert.equal(premises.samePublishedApply, true)
    assert.equal(premises.dependencyReplaced, true)
    assert.equal(premises.consumerReapplied, true)
    assert.equal(premises.guardTaken, true)
    assert.equal(premises.withdrawnStatus, 404)
    result.set(published.id, {
      kind: 'published-loader-receipt',
      ...http,
      ...premises,
      oldRouteWithdrawn: true,
    })
  }
  for (const item of items) {
    if (item.fixture === 'report-c2' && item.profile === 'native') {
      result.set(item.id, reportPremises(item, manifest.report))
    }
  }
  return result
}

function outcome(item, report, hostEvidence) {
  const scopes = report.obligations.filter(
    (obligation) =>
      obligation.kind === 'native-recovery' && includesSite(item, item.position, obligation),
  )
  const warnings = report.diagnostics.filter(
    (finding) => finding.stableCode === 'CL4003' && includesSite(item, item.position, finding),
  )
  assert.ok(scopes.length <= 1 && warnings.length <= 1, item.id + ' has ambiguous static subjects.')
  const [scope] = scopes
  const [warning] = warnings
  if (scope) {
    assert.equal(scope.verdict, 'unknown')
    assert.equal(scope.evidence.kind, 'context-keyed-setup-guard')
  }

  let outcome
  if (item.profile === 'managed') {
    outcome = warning || scope ? 'native-candidate-at-control' : 'no-native-candidate-at-control'
  } else if (!scope && !warning) {
    outcome = 'unrecognized'
  } else {
    const registration = routeRegistration[item.fixture]
    const registrationRange = anchor(item.text, registration.marker)
    const reportsExactSkippedRoute = scope?.evidence.skipped.some(
      ({ operation, site }) =>
        operation === registration.operation && includesSite(item, registrationRange, site),
    )
    const expectedEntry = item.fixture === 'dsh-settings' ? 'plugin-exports' : 'cordis-registration'
    const matchesHost =
      hostEvidence &&
      (item.fixture !== 'report-c2' || sameLoader(scope?.evidence.loader, hostEvidence.loader))
    outcome =
      warning && reportsExactSkippedRoute && scope.evidence.entry === expectedEntry && matchesHost
        ? 'oracle-backed-detection'
        : 'source-candidate'
  }
  return {
    id: item.id,
    stratum: item.stratum,
    profile: item.profile,
    truth: item.truth,
    source: item.source,
    line: item.position.line,
    sourceSha256: item.sourceSha256,
    outcome,
    static: { warning: warning ?? null, obligation: scope ?? null },
    oracle: item.receipt.observed,
    hostEvidence: hostEvidence ?? null,
  }
}

function summarize(rows) {
  const native = rows.filter(({ profile }) => profile === 'native')
  const controls = rows.filter(({ profile }) => profile === 'managed')
  const count = (items, outcome) => items.filter((item) => item.outcome === outcome).length
  const detected = count(native, 'oracle-backed-detection')
  const sourceOnly = count(native, 'source-candidate')
  return {
    nativeSubjects: native.length,
    oracleBackedDetections: detected,
    sourceCandidatesOnly: sourceOnly,
    unrecognized: count(native, 'unrecognized'),
    detectionRecall: native.length ? detected / native.length : null,
    sourceRecognition: native.length ? (detected + sourceOnly) / native.length : null,
    managedControls: controls.length,
    nativeCandidatesAtControls: count(controls, 'native-candidate-at-control'),
  }
}

function run() {
  const bytes = readFileSync(join(root, corpus, 'manifest.json'))
  const manifest = JSON.parse(bytes)
  const observed = child([
    join(root, corpus, 'oracle.mjs'),
    ...(values['report-only'] ? ['--report-only'] : []),
  ])
  const items = readCases(manifest, observed)
  const premises = nativePremises(items, manifest)
  const scratch = mkdtempSync(join(tmpdir(), 'cordis-recovery-analysis-'))
  try {
    const projects = new Map()
    for (const item of items) {
      if (projects.has(item.file)) continue
      const project = join(scratch, String(projects.size) + '.json')
      writeFileSync(
        project,
        JSON.stringify({
          compilerOptions: {
            allowJs: true,
            checkJs: false,
            noEmit: true,
            target: 'ES2024',
            module: 'NodeNext',
            moduleResolution: 'NodeNext',
            skipLibCheck: true,
            types: ['node'],
            typeRoots: [join(root, 'node_modules/@types')],
          },
          files: [item.file],
        }),
      )
      projects.set(item.file, project)
    }

    const evaluate = (entry) => {
      const trials = new Map(
        [...projects].map(([file, project]) => [
          file,
          child([script, '--analyzer', entry, '--worker', project]),
        ]),
      )
      const rows = items.map((item) =>
        outcome(item, trials.get(item.file).report, premises.get(item.id)),
      )
      const files = readdirSync(dirname(entry))
        .filter((name) => name.endsWith('.js'))
        .sort()
      const fingerprint = createHash('sha256').update(readFileSync(entry))
      for (const file of files)
        fingerprint.update(file).update(readFileSync(join(dirname(entry), file)))
      return {
        analyzer: relative(root, entry),
        analyzerSha256: fingerprint.digest('hex'),
        overall: summarize(rows),
        byStratum: Object.fromEntries(
          [...new Set(rows.map(({ stratum }) => stratum))].map((stratum) => [
            stratum,
            summarize(rows.filter((row) => row.stratum === stratum)),
          ]),
        ),
        cases: rows,
        trials: [...trials].map(([file, { ms, peakRssKb, typescript }]) => ({
          source: items.find((item) => item.file === file).source,
          ms,
          peakRssKb,
          typescript,
        })),
      }
    }
    const candidate = evaluate(analyzer)
    const baseline = values.baseline ? evaluate(realpathSync(resolve(values.baseline))) : undefined
    console.log(
      JSON.stringify(
        {
          schema: 1,
          property: observed.property,
          manifestSha256: digest(bytes),
          candidate,
          ...(baseline && { baseline }),
          skipped: observed.skipped,
        },
        null,
        2,
      ),
    )
  } finally {
    rmSync(scratch, { recursive: true, force: true })
  }
}

if (values.worker) {
  const { analyzeProject } = await import(pathToFileURL(analyzer).href)
  const typescript = createRequire(analyzer)('typescript').version
  const start = performance.now()
  const report = analyzeProject(values.worker, { mode: 'native' })
  const errors = report.diagnostics.filter(
    ({ code, category }) => /^TS[0-9]+$/.test(code) && category === 'refusal',
  )
  assert.deepEqual(errors, [], 'Recovery evaluation requires a well-formed TypeScript program.')
  console.log(
    JSON.stringify({
      report,
      ms: performance.now() - start,
      peakRssKb: process.resourceUsage().maxRSS,
      typescript,
    }),
  )
} else {
  run()
}
