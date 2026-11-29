import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { existsSync, readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { runFixture } from '../../../examples/dsh-free-search-settings/fixture/run.mjs'

const root = fileURLToPath(new URL('../../../', import.meta.url))
const read = (file) => readFileSync(resolve(root, file), 'utf8')
const json = (file) => JSON.parse(read(file))
const actualSha256 = (file) =>
  createHash('sha256')
    .update(readFileSync(resolve(root, file)))
    .digest('hex')
const manifest = json('benchmarks/corpora/recovery/manifest.json')
assert.equal(manifest.schema, 1)
assert.equal(new Set(manifest.cases.map(({ id }) => id)).size, manifest.cases.length)

const [flag, ...extra] = process.argv.slice(2)
assert.ok(
  !extra.length && (flag === undefined || flag === '--report-only'),
  'Use --report-only to skip the optional DSH install.',
)
const reportOnly = flag === '--report-only'

function locate(text, subject) {
  const offset = text.indexOf(subject)
  assert.ok(
    offset >= 0 && text.lastIndexOf(subject) === offset,
    'Expected one exact source anchor: ' + subject,
  )
  return text.slice(0, offset).split('\n').length
}

function assertPublishedProvenance(origin) {
  const lock = json(origin.fixture + '/package-lock.json')
  const packageRoot = origin.fixture + '/node_modules/' + origin.package
  const locked = lock.packages['node_modules/' + origin.package]
  assert.equal(locked.version, origin.version)
  assert.equal(locked.integrity, origin.integrity)
  assert.equal(locked.license, origin.license)
  assert.ok(
    existsSync(resolve(root, packageRoot, 'package.json')),
    'Install the pinned DSH fixture dependencies or run with --report-only.',
  )
  const installed = json(packageRoot + '/package.json')
  assert.equal(installed.name, origin.package)
  assert.equal(installed.version, origin.version)
  assert.equal(installed.license, origin.license)
  assert.equal(actualSha256(packageRoot + '/' + origin.source), origin.sha256)
  for (const [name, version] of Object.entries(origin.host)) {
    assert.equal(lock.packages['node_modules/' + name].version, version)
    assert.equal(json(origin.fixture + '/node_modules/' + name + '/package.json').version, version)
  }
}

function verifyReportOracle(origin) {
  assert.equal(json(origin.host + '/package.json').dependencies.cordis, origin.version)
  assert.equal(json(origin.host + '/node_modules/cordis/package.json').version, origin.version)
  assert.equal(actualSha256(origin.test), origin.sha256)
  const result = spawnSync(
    process.execPath,
    ['--test', '--test-reporter=tap', '--test-name-pattern=^' + origin.name + '$', origin.test],
    { cwd: root, encoding: 'utf8', timeout: 30_000 },
  )
  if (result.error) throw result.error
  assert.equal(result.status, 0, result.stdout + result.stderr)
  assert.ok(result.stdout.split('\n').includes('ok 1 - ' + origin.name), result.stdout)
  assert.match(result.stdout, /^# pass 1$/m)
}

let published
if (!reportOnly) {
  assertPublishedProvenance(manifest.published)
  const result = runFixture('settings', { observeRecovery: true })
  assert.equal(result.status, 0, 'The isolated DSH recovery oracle failed.')
  published = result.recovery
  assert.ok(published)
}
verifyReportOracle(manifest.report)

const cases = []
const skipped = []
for (const entry of manifest.cases) {
  if (reportOnly && entry.fixture === 'dsh-settings') {
    skipped.push({ id: entry.id, reason: 'Published DSH fixture explicitly skipped.' })
    continue
  }
  const source = read(entry.source)
  const line = locate(source, entry.anchor)
  let observed
  if (entry.fixture === 'dsh-settings') {
    const receipt = published[entry.profile]
    assert.ok(receipt)
    for (const [key, value] of Object.entries(entry.expected))
      assert.equal(receipt[key], value, entry.id)
    if (entry.profile === 'managed') {
      assert.ok(Number.isSafeInteger(receipt.retiredGeneration))
      assert.ok(Number.isSafeInteger(receipt.freshGeneration))
      assert.notEqual(receipt.retiredGeneration, receipt.freshGeneration)
    }
    const label = receipt.afterStatus === 200 ? 'satisfies' : 'violates'
    assert.equal(label, entry.truth, entry.id)
    observed = { kind: 'http-receipt', ...receipt }
  } else {
    assert.equal(entry.fixture, 'report-c2')
    const fixture = read(manifest.report.test)
    const assertions = entry.expectedAssertions.map((assertion) => locate(fixture, assertion))
    observed = { kind: 'passed-test-assertions', file: manifest.report.test, lines: assertions }
  }
  cases.push({
    id: entry.id,
    stratum: entry.stratum,
    source: entry.source,
    line,
    truth: entry.truth,
    observed,
  })
}
console.log(JSON.stringify({ property: manifest.property, cases, skipped }, null, 2))
