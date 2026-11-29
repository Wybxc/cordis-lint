import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readdirSync, readFileSync, realpathSync } from 'node:fs'
import { createRequire } from 'node:module'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { parseArgs } from 'node:util'
import ts from 'typescript'
import { readCorpus } from './corpus.mjs'

const { values } = parseArgs({
  options: { analyzer: { type: 'string' }, baseline: { type: 'string' } },
})
const root = fileURLToPath(new URL('../../../', import.meta.url))
const project = fileURLToPath(new URL('tsconfig.json', import.meta.url))
const installed = createRequire(project)
const runtime = realpathSync(installed.resolve('cordis-safe'))
const typescript = realpathSync(installed.resolve('typescript'))
const corpus = readCorpus()
const oracle = JSON.parse(
  execFileSync(process.execPath, [fileURLToPath(new URL('oracle.mjs', import.meta.url))], {
    cwd: root,
    encoding: 'utf8',
    timeout: 30_000,
  }),
).evidence
assert.deepEqual(
  oracle.map(({ suite, name, truth }) => [suite, name, truth]),
  corpus.flatMap(({ suite, cases }) => cases.map(({ name, truth }) => [suite, name, truth])),
)

const configuration = ts.readConfigFile(project, ts.sys.readFile)
assert.equal(configuration.error, undefined)
const parsed = ts.parseJsonConfigFileContent(configuration.config, ts.sys, dirname(project))
assert.deepEqual(parsed.errors, [])
const compiler = ts.createCompilerHost(parsed.options)
compiler.getCurrentDirectory = () => root
const program = ts.createProgram(parsed.fileNames, parsed.options, compiler)
assert.deepEqual(
  ts.getPreEmitDiagnostics(program).map(({ code, messageText }) => [code, messageText]),
  [],
)

function inspectHandlers(file) {
  const source = program.getSourceFile(file)
  assert.ok(source, 'Expected exact project source ' + file)
  const handlers = new Map()
  function visit(node) {
    if (
      ts.isCallExpression(node) &&
      ts.isPropertyAccessExpression(node.expression) &&
      node.expression.name.text === 'get' &&
      node.arguments[0] &&
      ts.isStringLiteral(node.arguments[0]) &&
      node.arguments[0].text.startsWith('/')
    ) {
      const name = node.arguments[0].text.slice(1)
      const input = node.arguments[1]
      assert.ok(input && ts.isArrowFunction(input))
      assert.ok(!handlers.has(name))
      handlers.set(name, input)
    }
    ts.forEachChild(node, visit)
  }
  visit(source)
  return { source, handlers }
}

const programs = corpus.map(({ file, cases, suite }) => {
  const { source, handlers } = inspectHandlers(file)
  assert.deepEqual(
    [...handlers.keys()],
    cases.map(({ name }) => name),
  )
  return { suite, source, subjects: cases.map((row) => ({ ...row, handler: handlers.get(row.name) })) }
})

async function compare(engine) {
  const entry = realpathSync(resolve(engine))
  const fromAnalyzer = createRequire(entry)
  assert.equal(realpathSync(fromAnalyzer.resolve('cordis-safe')), runtime)
  assert.equal(realpathSync(fromAnalyzer.resolve('typescript')), typescript)
  const { analyzeProject, inspectAsyncSourceWitness } = await import(pathToFileURL(entry).href)
  const report = analyzeProject(project, { mode: 'effects' })
  assert.deepEqual(
    report.diagnostics.filter(({ code }) => /^TS[0-9]+$/.test(code)),
    [],
  )
  const compiled = createHash('sha256')
  for (const name of readdirSync(dirname(entry))
    .filter((name) => name.endsWith('.js'))
    .sort()) {
    compiled.update(name).update(readFileSync(join(dirname(entry), name)))
  }
  const cases = programs.flatMap(({ suite, source, subjects }) =>
    subjects.map(({ name, truth, handler }, registration) => {
      const inside = ({ file, line, column }) => {
        if (file !== source.fileName) return false
        const offset = source.getPositionOfLineAndCharacter(line - 1, column - 1)
        return offset >= handler.getStart(source) && offset < handler.getEnd()
      }
      const facts = report.obligations.filter(
        (obligation) => obligation.check === 'async-work-ownership' && inside(obligation),
      )
      const outcomes = new Set(facts.map(({ verdict }) => verdict))
      assert.ok(!(outcomes.has('verified') && outcomes.has('refuted')), name)
      const verdict = ['refuted', 'verified', 'unknown'].find((verdict) => outcomes.has(verdict))
      const inspected = inspectAsyncSourceWitness(program, source, {
        component: 'Exporter',
        registration,
      })
      const observed = oracle.find((row) => row.suite === suite && row.name === name)
      return {
        suite,
        name,
        truth,
        observedChildren: observed.children.length,
        ...(observed.late && { observedLateRefusal: observed.late.message }),
        verdict: verdict ?? 'unrecognized',
        facts: facts.map(({ line, column, evidence }) => ({
          line,
          column,
          kind: evidence.ownership ?? evidence.property ?? evidence.kind,
        })),
        diagnostics: report.diagnostics
          .filter((finding) => finding.stableCode === 'CL6008' && inside(finding))
          .map(({ stableCode }) => stableCode),
        sourceConformanceCandidate: inspected.status,
        ...(inspected.status === 'unknown' && { sourceConformanceObstruction: inspected.reason }),
      }
    }),
  )
  const count = (predicate) => cases.filter(predicate).length
  return {
    analyzerDigest: compiled.digest('hex'),
    summary: {
      satisfying: count(({ truth }) => truth === 'satisfies'),
      safeVerified: count(({ truth, verdict }) => truth === 'satisfies' && verdict === 'verified'),
      violating: count(({ truth }) => truth === 'violates'),
      violationsRefuted: count(({ truth, verdict }) => truth === 'violates' && verdict === 'refuted'),
      falseCertifications: count(
        ({ truth, verdict }) => truth === 'violates' && verdict === 'verified',
      ),
      falseRefutations: count(({ truth, verdict }) => truth === 'satisfies' && verdict === 'refuted'),
      sourceConformanceCandidates: count(
        ({ sourceConformanceCandidate }) => sourceConformanceCandidate === 'candidate',
      ),
    },
    cases,
  }
}
const candidate = await compare(
  values.analyzer ?? join(root, 'packages/eslint-plugin-cordis/lib/analyzer/index.js'),
)
const baseline = values.baseline ? await compare(values.baseline) : undefined
process.stdout.write(
  JSON.stringify(
    {
      schema: 1,
      node: process.version,
      typescript: ts.version,
      fixtures: corpus.map(({ suite, manifestDigest, sourceDigest }) => ({
        suite,
        manifestDigest,
        sourceDigest,
      })),
      candidate,
      ...(baseline && { baseline }),
    },
    null,
    2,
  ) + '\n',
)
