import { readFileSync } from 'node:fs'
import { analyzer, corpus, relativeFile } from './corpus.mjs'

const selected = new Set([
  'notebook-app',
  'agent-harness',
  'agent-all',
  'lifecycle-effects',
  'dsh-cache',
  'dsh-settings-adapters',
])

function locationKey({ kind, phase, check, file, line, column, endLine, endColumn }) {
  return JSON.stringify([
    kind,
    phase,
    check,
    file && relativeFile(file),
    line,
    column,
    endLine,
    endColumn,
  ])
}

const results = []
for (const { name, project, releaseRoot } of corpus.filter(({ name }) => selected.has(name))) {
  const baseline = JSON.parse(readFileSync(new URL('./raw/' + name + '.json', import.meta.url)))
  const current = analyzer.analyzeProject(project, { mode: 'effects' })
  const compilerErrors = current.diagnostics.filter(({ stableCode }) => stableCode === 'CL2006')
  if (compilerErrors.length && releaseRoot) {
    results.push({ name, status: 'compiler-error', compilerErrors })
    continue
  }
  if (compilerErrors.length) throw new Error(JSON.stringify({ name, compilerErrors }))

  const previous = new Map(baseline.obligations.map((item) => [locationKey(item), item.verdict]))
  const changes = []
  for (const item of current.obligations) {
    const key = locationKey(item)
    const verdict = previous.get(key)
    previous.delete(key)
    if (verdict === item.verdict) continue
    changes.push({
      property: item.check ?? item.kind,
      file: item.file && relativeFile(item.file),
      line: item.line,
      previous: verdict ?? null,
      verdict: item.verdict,
      evidence: item.evidence,
    })
  }
  results.push({
    name,
    baseline: baseline.coverage,
    current: current.coverage,
    missing: [...previous.keys()].map((key) => JSON.parse(key)),
    changes,
  })
}

console.log(JSON.stringify(results, null, 2))
