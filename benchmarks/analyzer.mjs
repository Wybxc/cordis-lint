import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { realpathSync } from 'node:fs'
import { createRequire } from 'node:module'
import { cpus } from 'node:os'
import { dirname, relative } from 'node:path'
import { performance } from 'node:perf_hooks'
import { fileURLToPath, pathToFileURL } from 'node:url'
import ts from 'typescript'

const workspace = fileURLToPath(new URL('../', import.meta.url))
const project = fileURLToPath(new URL('../examples/lifecycle-effects/tsconfig.json', import.meta.url))
const cli = fileURLToPath(
  new URL('../packages/eslint-plugin-cordis/bin/cordis-lint.mjs', import.meta.url),
)
const requireWorkspace = createRequire(import.meta.url)
const requireAnalyzer = createRequire(
  new URL('../packages/eslint-plugin-cordis/package.json', import.meta.url),
)
assert.equal(
  realpathSync(requireWorkspace.resolve('typescript')),
  realpathSync(requireAnalyzer.resolve('typescript')),
  'The baseline and analyzer must use the same workspace TypeScript.',
)
const tsc = requireWorkspace.resolve('typescript/bin/tsc')
const { analyzeEffectsSource } = await import(
  pathToFileURL(requireAnalyzer.resolve('eslint-plugin-cordis/analyzer')).href
)

function count(input, fallback, name, minimum = 1) {
  const value = input === undefined ? fallback : Number(input)
  if (!Number.isSafeInteger(value) || value < minimum) {
    throw new RangeError(`${name} must be an integer of at least ${minimum}.`)
  }
  return value
}

function timed(run) {
  const start = performance.now()
  const value = run()
  return { value, ms: performance.now() - start }
}

function assertTypeChecks(diagnostics) {
  const failures = diagnostics.filter(({ category }) => category === ts.DiagnosticCategory.Error)
  assert.equal(
    failures.length,
    0,
    failures.map(({ messageText }) => ts.flattenDiagnosticMessageText(messageText, '\n')).join('\n'),
  )
}

function checkedProgram() {
  const input = ts.readConfigFile(project, ts.sys.readFile)
  assertTypeChecks(input.error ? [input.error] : [])
  const parsed = ts.parseJsonConfigFileContent(
    input.config,
    ts.sys,
    dirname(project),
    { noEmit: true },
    project,
  )
  assertTypeChecks(parsed.errors)
  assert.equal(parsed.projectReferences?.length ?? 0, 0, 'This benchmark uses one project.')
  const program = ts.createProgram({ rootNames: parsed.fileNames, options: parsed.options })
  return { program, diagnostics: ts.getPreEmitDiagnostics(program) }
}

function sourcesOf(program) {
  return program
    .getSourceFiles()
    .filter((source) => !source.isDeclarationFile && !program.isSourceFileFromExternalLibrary(source))
}

function audit(program, sources) {
  return sources.map((source) => analyzeEffectsSource(program, source))
}

function summary(reports) {
  return {
    components: reports.reduce((sum, report) => sum + (report.components ?? 0), 0),
    sources: reports.length,
    obligations: reports.reduce((sum, report) => sum + report.obligations.length, 0),
    refuted: reports.reduce((sum, report) => sum + report.coverage.refuted, 0),
  }
}

function command(script, args) {
  const measurement = timed(() =>
    spawnSync(process.execPath, [script, ...args], {
      cwd: workspace,
      encoding: 'utf8',
      maxBuffer: 4 * 1024 * 1024,
    }),
  )
  const result = measurement.value
  if (result.error) throw result.error
  assert.equal(result.status, 0, result.stderr || result.stdout)
  return { ms: measurement.ms, stdout: result.stdout }
}

function verifyCli(output, baseline) {
  const report = JSON.parse(output)
  assert.equal(report.mode, 'effects')
  assert.deepEqual(
    {
      components: report.components,
      sources: report.coverage.sources,
      obligations: report.obligations.length,
      refuted: report.coverage.refuted,
    },
    baseline,
  )
  return report.verdict
}

function oncePerProcess() {
  const typeScript = command(tsc, ['--noEmit', '--project', project])
  assert.equal(typeScript.stdout, '')
  return typeScript.ms
}

function effectsPerProcess(expected) {
  const effects = command(cli, ['check', '--effects', '--format', 'json', '--project', project])
  const verdict = verifyCli(effects.stdout, expected)
  return { elapsed: effects.ms, verdict }
}

function stats(values) {
  const sorted = values.toSorted((a, b) => a - b)
  const middle = Math.floor(sorted.length / 2)
  const median = sorted.length % 2 ? sorted[middle] : (sorted[middle - 1] + sorted[middle]) / 2
  const round = (value) => Number(value.toFixed(6))
  return {
    medianMs: round(median),
    p95SampleMs: round(sorted[Math.ceil(sorted.length * 0.95) - 1]),
    sampleMs: values.map(round),
  }
}

function repeat(run, iterations) {
  let value
  for (let index = 0; index < iterations; index++) value = run()
  return value
}

function main() {
  const [sampleCount, queryCount, ...extra] = process.argv.slice(2)
  if (extra.length) {
    throw new TypeError('Usage: node benchmarks/analyzer.mjs [samples] [warm queries per sample]')
  }
  const samples = count(sampleCount, 5, 'samples', 2)
  const warmQueries = count(queryCount, 100, 'warm queries per sample')
  const initial = checkedProgram()
  assertTypeChecks(initial.diagnostics)
  const warmProgram = initial.program
  const warmSources = sourcesOf(warmProgram)
  const firstReport = audit(warmProgram, warmSources)
  const expected = summary(firstReport)
  assert.ok(expected.components > 0 && expected.obligations > 0)
  assert.equal(expected.refuted, 0)

  // Warm both executable paths once. Each measured CLI query still starts a fresh Node process.
  oncePerProcess()
  const verdict = effectsPerProcess(expected).verdict

  const freshProcess = { typeScript: [], checkEffects: [] }
  const freshProgram = { typeScript: [], firstAudit: [] }
  const reusedProgram = { typeScript: [], cachedAudit: [] }
  for (let index = 0; index < samples; index++) {
    const typeScriptProcess = () => freshProcess.typeScript.push(oncePerProcess())
    const effectsProcess = () => {
      const result = effectsPerProcess(expected)
      assert.equal(result.verdict, verdict)
      freshProcess.checkEffects.push(result.elapsed)
    }
    const order =
      index % 2 === 0 ? [typeScriptProcess, effectsProcess] : [effectsProcess, typeScriptProcess]
    for (const run of order) run()

    const checked = timed(checkedProgram)
    assertTypeChecks(checked.value.diagnostics)
    freshProgram.typeScript.push(checked.ms)
    const { program } = checked.value
    const sources = sourcesOf(program)
    const first = timed(() => audit(program, sources))
    assert.deepEqual(summary(first.value), expected)
    freshProgram.firstAudit.push(first.ms)

    const checkedAgain = timed(() => repeat(() => ts.getPreEmitDiagnostics(warmProgram), warmQueries))
    assertTypeChecks(checkedAgain.value)
    reusedProgram.typeScript.push(checkedAgain.ms / warmQueries)
    const cached = timed(() => repeat(() => audit(warmProgram, warmSources), warmQueries))
    assert.deepEqual(cached.value, firstReport)
    reusedProgram.cachedAudit.push(cached.ms / warmQueries)
  }

  const summarize = (group) =>
    Object.fromEntries(Object.entries(group).map(([name, values]) => [name, stats(values)]))
  console.log(
    JSON.stringify(
      {
        project: relative(workspace, project),
        environment: {
          node: process.version,
          typeScript: ts.version,
          platform: process.platform,
          arch: process.arch,
          cpu: cpus()[0]?.model,
        },
        samples,
        warmQueriesPerSample: warmQueries,
        audit: { verdict, ...expected },
        freshProcess: summarize(freshProcess),
        freshProgram: summarize(freshProgram),
        reusedProgram: summarize(reusedProgram),
      },
      null,
      2,
    ),
  )
}

main()
