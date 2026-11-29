import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { isAbsolute, join, relative, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { parseArgs } from 'node:util'

const root = fileURLToPath(new URL('../../../', import.meta.url))
const here = (name) => fileURLToPath(new URL(name, import.meta.url))
const { values } = parseArgs({
  options: { analyzer: { type: 'string' }, baseline: { type: 'string' } },
})
const baseline = values.baseline && resolve(values.baseline)
const candidate = resolve(
  values.analyzer ?? join(root, 'packages/eslint-plugin-cordis/lib/analyzer/index.js'),
)
const node = (args) =>
  JSON.parse(
    execFileSync(process.execPath, args, {
      cwd: root,
      encoding: 'utf8',
      timeout: 120_000,
      maxBuffer: 16 * 1024 * 1024,
    }),
  )
const runtime = node([here('oracle.mjs')])
const digest = (text) => createHash('sha256').update(text).digest('hex')
const manifestBytes = readFileSync(here('manifest.json'))
const source = readFileSync(here('programs.ts'), 'utf8')
assert.equal(digest(manifestBytes), runtime.artifacts['manifest.json'])
assert.equal(digest(source), runtime.artifacts['programs.ts'])
const manifest = JSON.parse(manifestBytes)
function location(anchor) {
  const start = source.indexOf(anchor)
  assert.ok(start >= 0 && start === source.lastIndexOf(anchor), anchor)
  const prefix = source.slice(0, start).split('\n')
  return { line: prefix.length, column: prefix.at(-1).length + 1 }
}
const cases = manifest.cases.map((row) => ({
  ...row,
  anchor: { ...row.anchor, column: location(row.anchor.text).column },
}))
const view = JSON.stringify({ ...manifest, cases })
const scratch = mkdtempSync(join(tmpdir(), 'cordis-native-work-comparison-'))
const portable = (site) => ({
  ...site,
  file: isAbsolute(site.file) ? relative(root, site.file) : site.file,
})
try {
  const path = join(scratch, 'exact-subjects.json')
  writeFileSync(path, view)
  const staticAnalysis = node([
    'benchmarks/lifecycle-accuracy.mjs',
    '--manifest',
    path,
    '--split',
    'holdout',
    '--analyzer',
    candidate,
    ...(baseline ? ['--baseline', baseline] : []),
  ])
  assert.equal(staticAnalysis.manifestDigest, digest(view))
  for (const analysis of [staticAnalysis.baseline, staticAnalysis.candidate].filter(Boolean)) {
    assert.deepEqual(
      analysis.cases.map(({ id, truth, file, line, column, sourceDigest }) => ({
        id,
        truth,
        file,
        line,
        column,
        sourceDigest,
      })),
      runtime.results.map(({ id, truth, file, line }, index) => ({
        id,
        truth,
        file,
        line,
        column: cases[index].anchor.column,
        sourceDigest: runtime.artifacts['programs.ts'],
      })),
    )
    for (const row of analysis.cases) {
      if (row.evidence?.kind !== 'native-file-work') continue
      const evidence = row.evidence
      row.evidence = {
        ...evidence,
        site: portable(evidence.site),
        boundary: portable(evidence.boundary),
        helpers: evidence.helpers.map(portable),
      }
    }
    analysis.uncertain = analysis.cases.flatMap(({ id, truth, verdict, evidence }) => {
      if (truth === 'out-of-scope')
        return [{ id, verdict, reason: 'separate-resource-release-property' }]
      if (verdict === 'unrecognized') return [{ id, verdict, reason: 'no-matching-obligation' }]
      if (verdict !== 'unknown') return []
      return [
        {
          id,
          verdict,
          reason:
            truth === 'contract-dependent'
              ? 'external-promise-handoff'
              : (evidence?.unknownReason ?? 'source-analysis-inconclusive'),
        },
      ]
    })
  }
  const handoff = cases.find(({ id }) => id === 'native-file/external-handoff')
  const hostAt = location('handoff(nativeArchive(externalWork))')
  async function hostContract(analyzer) {
    const { analyzeProject } = await import(pathToFileURL(analyzer))
    const report = analyzeProject(resolve(root, handoff.project), { mode: 'effects' })
    const matches = report.obligations.filter(
      (item) =>
        item.check === 'async-work-ownership' &&
        item.phase === 'handler' &&
        portable(item).file === handoff.file &&
        item.line === hostAt.line &&
        item.column === hostAt.column,
    )
    assert.ok(matches.length <= 1)
    if (!matches.length) return { verdict: 'unrecognized' }
    const [matched] = matches
    assert.equal(matched.evidence.kind, 'host-contract')
    return {
      verdict: matched.verdict,
      site: portable(matched.evidence.site),
      contracts: matched.evidence.contracts,
    }
  }
  const externalHostContract = {
    ...(baseline && { baseline: await hostContract(baseline) }),
    candidate: await hostContract(candidate),
  }
  process.stdout.write(
    JSON.stringify({ runtime, static: staticAnalysis, externalHostContract }, null, 2) + '\n',
  )
} finally {
  rmSync(scratch, { recursive: true, force: true })
}
