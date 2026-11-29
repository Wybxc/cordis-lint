import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readdirSync, readFileSync, realpathSync } from 'node:fs'
import { createRequire } from 'node:module'
import { dirname, isAbsolute, join, relative, resolve } from 'node:path'
import { performance } from 'node:perf_hooks'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { parseArgs } from 'node:util'

const root = fileURLToPath(new URL('../', import.meta.url))
const script = fileURLToPath(import.meta.url)
const defaults = {
  analyzer: resolve(root, 'packages/eslint-plugin-cordis/lib/analyzer/index.js'),
  manifest: resolve(root, 'benchmarks/corpora/lifecycle/manifest.json'),
  split: 'development',
}
const properties = new Map(
  Object.entries(
    JSON.parse(readFileSync(new URL('./corpora/lifecycle/properties.json', import.meta.url))),
  ),
)
const truths = ['satisfies', 'violates', 'contract-dependent', 'out-of-scope']
const verdicts = ['verified', 'refuted', 'unknown', 'unrecognized']
const splits = ['development', 'holdout']

const digest = (input) => createHash('sha256').update(input).digest('hex')

function anchorPosition(source, { text, column }, name) {
  assert.ok(typeof text === 'string' && text.length > 0, name + ' needs a source anchor')
  const offset = source.indexOf(text)
  assert.ok(offset >= 0 && offset === source.lastIndexOf(text), name + ' has no unique source anchor')
  if (column !== undefined) assert.ok(Number.isSafeInteger(column) && column > 0, name)
  const line = source.slice(0, offset).split('\n').length
  return { line, column }
}

function casePath(value, name) {
  assert.equal(typeof value, 'string', name)
  assert.ok(value && !isAbsolute(value), name + ' must be a relative path')
  const path = realpathSync(resolve(root, value))
  const inside = relative(root, path)
  assert.ok(
    inside && !inside.startsWith('..') && !isAbsolute(inside),
    name + ' must be inside the source tree',
  )
  return path
}

function readCases(path, split) {
  const manifest = JSON.parse(readFileSync(path, 'utf8'))
  assert.equal(manifest.schema, 1)
  assert.ok(Array.isArray(manifest.cases) && manifest.cases.length > 0)
  const ids = new Map()
  for (const item of manifest.cases) {
    const { id, group, property, phase, truth, anchor, oracle, rationale } = item
    assert.ok(typeof id === 'string' && id && !ids.has(id), 'Each case needs a unique ID')
    assert.ok(typeof group === 'string' && group, id)
    assert.ok(splits.includes(item.split), id)
    assert.ok(properties.has(property), id + ' has no semantic property')
    assert.ok(typeof phase === 'string' && phase, id + ' needs a framework phase')
    assert.ok(truths.includes(truth), id)
    assert.ok(typeof rationale === 'string' && rationale, id + ' needs an independent rationale')
    assert.ok(
      typeof oracle?.kind === 'string' &&
        oracle.kind &&
        typeof oracle.detail === 'string' &&
        oracle.detail,
      id + ' needs an oracle',
    )
    const project = casePath(item.project, id + ' project')
    const file = casePath(item.file, id + ' source')
    const source = readFileSync(file, 'utf8')
    const position = anchorPosition(source, anchor, id)
    ids.set(id, { ...item, project, file, position, sourceDigest: digest(source) })
  }
  for (const item of ids.values()) {
    if (item.variantOf === undefined) continue
    const original = ids.get(item.variantOf)
    assert.ok(original && original.id !== item.id, item.id + ' needs an existing original')
    for (const field of ['split', 'property', 'truth']) {
      assert.equal(item[field], original[field], item.id + ' must preserve ' + field)
    }
  }
  const selected = [...ids.values()].filter((item) => split === 'all' || split === item.split)
  assert.ok(selected.length > 0, 'No cases selected')
  return selected
}

function trial(analyzer, project) {
  const worker = spawnSync(process.execPath, [script, '--analyzer', analyzer, '--worker', project], {
    cwd: root,
    encoding: 'utf8',
    timeout: 120_000,
    maxBuffer: 16 * 1024 * 1024,
  })
  if (worker.error) throw worker.error
  assert.equal(worker.status, 0, worker.stderr || worker.stdout)
  return JSON.parse(worker.stdout)
}

function ratio(part, total) {
  return total === 0 ? null : part / total
}

function summarize(rows) {
  const matrix = Object.fromEntries(
    truths.map((truth) => [truth, Object.fromEntries(verdicts.map((verdict) => [verdict, 0]))]),
  )
  for (const { truth, verdict } of rows) matrix[truth][verdict]++
  const [positive, negative] = [matrix.satisfies, matrix.violates]
  const unrecognized = truths.reduce((total, truth) => total + matrix[truth].unrecognized, 0)
  return {
    cases: rows.length,
    matrix,
    falseCertifications: negative.verified,
    falseRefutations: positive.refuted,
    detectionRecall: ratio(
      negative.refuted,
      Object.values(negative).reduce((a, b) => a + b, 0),
    ),
    certificationCoverage: ratio(
      positive.verified,
      Object.values(positive).reduce((a, b) => a + b, 0),
    ),
    recognitionCoverage: ratio(rows.length - unrecognized, rows.length),
  }
}

function summarizeBy(rows, field) {
  const groups = new Map()
  for (const row of rows) {
    const key = row[field]
    if (!groups.has(key)) groups.set(key, [])
    groups.get(key).push(row)
  }
  return Object.fromEntries([...groups].map(([key, items]) => [key, summarize(items)]))
}

function relativeLocation(site) {
  return { ...site, file: relative(root, site.file) }
}

function reportedEvidence(evidence) {
  if (!evidence) return null
  if (evidence.kind === 'host-contract') {
    return {
      ...evidence,
      site: relativeLocation(evidence.site),
      borrowed: evidence.borrowed.map(relativeLocation),
    }
  }
  if (evidence.kind === 'async-work-ownership') {
    return {
      ...evidence,
      site: relativeLocation(evidence.site),
      helpers: evidence.helpers.map(relativeLocation),
    }
  }
  const continuation = evidence.continuationCandidate
  return {
    ...evidence,
    ...(evidence.sites && { sites: evidence.sites.map(relativeLocation) }),
    ...(continuation && {
      continuationCandidate: {
        ...continuation,
        attempts: continuation.attempts.map(({ site, via }) => ({
          site: relativeLocation(site),
          via: via.map(relativeLocation),
        })),
      },
    }),
  }
}

function outcome(item, report, scopes) {
  const spec = properties.get(item.property)
  const { line, column } = item.position
  const matches =
    spec.check === null
      ? []
      : report.obligations.filter(
          (obligation) =>
            obligation.kind === spec.kind &&
            obligation.check === spec.check &&
            obligation.phase === item.phase &&
            obligation.file === item.file &&
            obligation.line === line &&
            (column === undefined || obligation.column === column),
        )
  assert.ok(matches.length <= 1, item.id + ' matches multiple obligations. Add an exact anchor column.')
  const [observed] = matches
  if (observed) scopes?.set(item.id, observed)
  const evidence = observed?.evidence
  return {
    id: item.id,
    split: item.split,
    group: item.group,
    property: item.property,
    layer: spec.layer,
    truth: item.truth,
    oracle: item.oracle,
    rationale: item.rationale,
    sourceDigest: item.sourceDigest,
    file: relative(root, item.file),
    line,
    ...(column === undefined ? {} : { column }),
    verdict: observed?.verdict ?? 'unrecognized',
    ...(observed?.conditionalOn ? { conditionalOn: observed.conditionalOn } : {}),
    evidence: reportedEvidence(evidence),
    ...(item.variantOf ? { variantOf: item.variantOf } : {}),
  }
}

function evaluate(analyzer, cases, scopes) {
  const projects = new Map()
  const rows = []
  for (const item of cases) {
    if (!projects.has(item.project)) projects.set(item.project, trial(analyzer, item.project))
    rows.push(outcome(item, projects.get(item.project).report, scopes))
  }
  const index = new Map(rows.map((row) => [row.id, row]))
  const directory = dirname(analyzer)
  const compiled = createHash('sha256')
  for (const entry of readdirSync(directory)
    .filter((name) => name.endsWith('.js'))
    .sort()) {
    compiled.update(entry).update(readFileSync(join(directory, entry)))
  }
  return {
    analyzerDigest: compiled.digest('hex'),
    cases: rows,
    overall: summarize(rows),
    byProperty: summarizeBy(rows, 'property'),
    byLayer: summarizeBy(rows, 'layer'),
    bySplit: summarizeBy(rows, 'split'),
    variants: rows
      .filter(({ variantOf }) => variantOf)
      .map((row) => ({
        original: row.variantOf,
        variant: row.id,
        originalVerdict: index.get(row.variantOf).verdict,
        variantVerdict: row.verdict,
      })),
    projects: [...projects].map(([path, { ms, peakRssKb, typescript }]) => ({
      project: relative(root, path),
      ms,
      peakRssKb,
      typescript,
    })),
  }
}

const { values } = parseArgs({
  options: {
    analyzer: { type: 'string', default: defaults.analyzer },
    baseline: { type: 'string' },
    deployment: { type: 'boolean' },
    'deployment-expressions': { type: 'boolean' },
    'source-replay-input': { type: 'boolean' },
    manifest: { type: 'string', default: defaults.manifest },
    split: { type: 'string', default: defaults.split },
    worker: { type: 'string' },
  },
})
const analyzer = realpathSync(resolve(values.analyzer))
if (values.worker) {
  const { analyzeProject } = await import(pathToFileURL(analyzer))
  const requireAnalyzer = createRequire(analyzer)
  const requireProject = createRequire(values.worker)
  assert.equal(
    realpathSync(requireAnalyzer.resolve('cordis-safe')),
    realpathSync(requireProject.resolve('cordis-safe')),
    'The analyzer and the project must use the same runtime package identity.',
  )
  const typescript = requireAnalyzer('typescript').version
  const start = performance.now()
  const report = analyzeProject(values.worker, { mode: 'effects' })
  assert.ok(
    !report.diagnostics.some(({ code, category }) => /^TS[0-9]+$/.test(code) && category === 'refusal'),
    'The benchmark project must typecheck.',
  )
  process.stdout.write(
    JSON.stringify({
      report,
      ms: performance.now() - start,
      peakRssKb: process.resourceUsage().maxRSS,
      typescript,
    }),
  )
} else {
  assert.ok([...splits, 'all'].includes(values.split), 'Expected development, holdout or all')
  const manifestPath = resolve(values.manifest)
  const cases = readCases(manifestPath, values.split)
  const manifestDigest = digest(readFileSync(manifestPath))
  const deploymentRequested = values.deployment || values['deployment-expressions']
  const scopes = deploymentRequested ? new Map() : undefined
  const candidate = evaluate(analyzer, cases, scopes)
  const baseline = values.baseline ? evaluate(realpathSync(resolve(values.baseline)), cases) : undefined
  const changes = baseline?.cases.flatMap((row, index) =>
    row.verdict === candidate.cases[index].verdict
      ? []
      : [
          {
            id: row.id,
            baseline: row.verdict,
            candidate: candidate.cases[index].verdict,
          },
        ],
  )
  let deployment
  let orderedSourceReplay
  if (values['source-replay-input']) {
    assert.ok(values['deployment-expressions'] && values.split !== 'holdout')
  }
  if (deploymentRequested) {
    const { joinContinuationDeployments } = await import('./corpora/lifecycle/deployment-join.mjs')
    const { runCorpusContinuationEvidence } =
      await import('./corpora/lifecycle/deployment-evidence.mjs')
    const captured =
      values.split === 'holdout'
        ? { observations: [] }
        : await runCorpusContinuationEvidence(await import('cordis-safe'), {
            expressions: values['deployment-expressions'],
          })
    deployment = joinContinuationDeployments({ manifestDigest, cases, scopes, ...captured })
    if (values['source-replay-input']) {
      const { buildOrderedSourceScenarios } =
        await import('../verification/conformance/ordered-source-evidence.mjs')
      orderedSourceReplay = buildOrderedSourceScenarios(
        deployment,
        captured.observations,
        manifestDigest,
      )
    }
  }
  process.stdout.write(
    JSON.stringify(
      {
        schema: 1,
        split: values.split,
        manifestDigest,
        node: process.version,
        candidate,
        ...(baseline ? { baseline, changes } : {}),
        ...(deployment ? { deployment } : {}),
        ...(orderedSourceReplay ? { orderedSourceReplay } : {}),
      },
      null,
      2,
    ) + '\n',
  )
}
