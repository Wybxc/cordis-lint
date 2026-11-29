import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync, readdirSync, realpathSync } from 'node:fs'
import { createRequire } from 'node:module'
import { dirname, isAbsolute, join, relative, resolve } from 'node:path'
import { performance } from 'node:perf_hooks'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { parseArgs } from 'node:util'

const root = fileURLToPath(new URL('../../../', import.meta.url))
const script = fileURLToPath(import.meta.url)
const defaults = resolve(root, 'packages/eslint-plugin-cordis/lib/analyzer/index.js')
const { values } = parseArgs({
  options: {
    analyzer: { type: 'string', default: defaults },
    baseline: { type: 'string' },
    worker: { type: 'string' },
  },
})
const cases = JSON.parse(readFileSync(new URL('manifest.json', import.meta.url))).cases
const sha = (data) => createHash('sha256').update(data).digest('hex')
const relativeSources = (value) => {
  if (Array.isArray(value)) return value.map(relativeSources)
  if (!value || typeof value !== 'object') return value
  return Object.fromEntries(
    Object.entries(value).map(([key, item]) => [
      key,
      key === 'file' && typeof item === 'string' && isAbsolute(item)
        ? relative(root, item)
        : relativeSources(item),
    ]),
  )
}

if (values.worker) {
  const analyzer = resolve(values.worker)
  const require = createRequire(analyzer)
  const requireFixture = createRequire(script)
  assert.equal(
    realpathSync(require.resolve('cordis-safe')),
    realpathSync(requireFixture.resolve('cordis-safe')),
  )
  const { analyzeProject } = await import(pathToFileURL(analyzer))
  const start = performance.now()
  const report = analyzeProject(resolve(root, cases[0].project), { mode: 'effects' })
  const ms = performance.now() - start
  const peakRssKiB = process.resourceUsage().maxRSS
  assert.ok(
    !report.diagnostics.some(({ code, category }) => /^TS[0-9]+$/.test(code) && category === 'refusal'),
    'Benchmark must typecheck.',
  )
  const digest = createHash('sha256')
  for (const file of readdirSync(dirname(analyzer))
    .filter((name) => name.endsWith('.js'))
    .sort()) {
    digest.update(file).update(readFileSync(join(dirname(analyzer), file)))
  }
  const obligations = report.obligations.filter(
    ({ kind, phase, check }) =>
      kind === 'direct-effects' && phase === 'handler' && check === 'native-file-release',
  )
  process.stdout.write(
    JSON.stringify({
      obligations: relativeSources(obligations),
      ms,
      peakRssKiB,
      typescript: require('typescript').version,
      analyzerDigest: digest.digest('hex'),
    }) + '\n',
  )
} else {
  const node = (args) =>
    JSON.parse(
      execFileSync(process.execPath, args, {
        cwd: root,
        encoding: 'utf8',
        timeout: 120000,
        maxBuffer: 16 * 1024 * 1024,
      }),
    )
  const runtime = node([fileURLToPath(new URL('oracle.mjs', import.meta.url))])
  assert.equal(
    runtime.artifacts['manifest.json'],
    sha(readFileSync(new URL('manifest.json', import.meta.url))),
  )
  const run = (analyzer) => {
    const { obligations, ...measurements } = node([script, '--worker', resolve(analyzer)])
    const matrix = Object.fromEntries(
      ['satisfies', 'violates', 'contract-dependent'].map((truth) => [
        truth,
        { verified: 0, refuted: 0, unknown: 0, unrecognized: 0 },
      ]),
    )
    const outcomes = runtime.results.map(({ id, truth, file, line, column }, index) => {
      assert.deepEqual(
        { id, truth, file },
        { id: cases[index].id, truth: cases[index].truth, file: cases[index].file },
      )
      assert.equal(runtime.artifacts['programs.ts'], sha(readFileSync(resolve(root, file))))
      const matches = obligations.filter(
        (item) => item.file === file && item.line === line && item.column === column,
      )
      assert.ok(
        matches.length <= 1,
        `Expected at most one selected release subject at ${file}:${line}:${column}.`,
      )
      const [claim] = matches
      const verdict = claim?.verdict ?? 'unrecognized'
      matrix[truth][verdict]++
      return {
        id,
        truth,
        file,
        line,
        column,
        verdict,
        conditionalOn: claim?.conditionalOn,
        evidence: claim?.evidence ?? null,
      }
    })
    return {
      matrix,
      outcomes,
      measurements,
      falseCertifications: matrix.violates.verified,
      falseRefutations: matrix.satisfies.refuted,
    }
  }
  const baseline = values.baseline ? run(values.baseline) : undefined
  const candidate = run(values.analyzer)
  const changes = baseline?.outcomes.flatMap(({ id, verdict }, index) =>
    verdict === candidate.outcomes[index].verdict
      ? []
      : [{ id, baseline: verdict, candidate: candidate.outcomes[index].verdict }],
  )
  process.stdout.write(JSON.stringify({ runtime, baseline, candidate, changes }, null, 2) + '\n')
}
