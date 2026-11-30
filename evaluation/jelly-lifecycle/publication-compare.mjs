import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join, relative, resolve } from 'node:path'
import { performance } from 'node:perf_hooks'
import { parseArgs } from 'node:util'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import {
  analyzeEffectsSource,
  auditJellyCoverage,
  inspectJellyProject,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'
import {
  inspectPublicationCoverage,
  refinePublications,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-publication-coverage.js'
import { parseProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/project.js'
import { runFixture } from '../../examples/dsh-free-search-settings/fixture/run.mjs'

const script = fileURLToPath(import.meta.url)
const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const fixture = 'examples/dsh-free-search-settings/fixture/'
const entry = fixture + 'coupled.mjs'
const authored = fixture + 'managed-tools.ts'
const digest = (text) => createHash('sha256').update(text).digest('hex')
const sameSpan = (left, right) =>
  left?.file === right.file &&
  left.start === right.start &&
  left.end === right.end &&
  left.sha256 === right.sha256

function authoredSubjects(source) {
  const file = realpathSync(source.fileName)
  const sha256 = digest(source.text)
  const span = (node) => ({ file, sha256, start: node.getStart(source), end: node.getEnd() })
  const calls = []
  const visit = (node) => {
    if (ts.isCallExpression(node)) calls.push(node)
    ts.forEachChild(node, visit)
  }
  visit(source)
  const [derive] = calls.filter(({ expression }) => expression.getText(source) === 'ctx.derive')
  const [lease] = calls.filter(
    ({ expression }) => expression.getText(source) === 'scope.withPublication',
  )
  assert.ok(derive && lease)
  const build = derive.arguments[2]
  const body = lease.arguments[1]
  assert.ok(ts.isArrowFunction(build) && ts.isBlock(build.body) && ts.isArrowFunction(body))

  const definitions = build.body.statements.filter(ts.isReturnStatement)
  assert.equal(definitions.length, 1)
  const record = definitions[0].expression
  assert.ok(record && ts.isObjectLiteralExpression(record))
  const operations = new Map(
    record.properties.map((property) => {
      assert.ok(ts.isMethodDeclaration(property) || ts.isPropertyAssignment(property))
      assert.ok(ts.isIdentifier(property.name))
      return [property.name.text, ts.isMethodDeclaration(property) ? property : property.initializer]
    }),
  )
  const members = calls.filter(
    ({ expression }) =>
      ts.isPropertyAccessExpression(expression) && expression.expression.getText(source) === 'selected',
  )
  assert.deepEqual(
    members.map(({ expression }) => expression.name.text),
    ['schema', 'query', 'schema'],
  )
  assert.ok(
    members.every(
      (call) => call.getStart(source) > body.getStart(source) && call.getEnd() < body.getEnd(),
    ),
  )
  return [
    { id: 'builder', kind: 'derivation-build', site: span(derive), target: span(build) },
    { id: 'lease-body', kind: 'publication-scope', site: span(lease), target: span(body) },
    ...members.map((site, index) => {
      const member = site.expression.name.text
      const target = operations.get(member)
      assert.ok(target)
      return {
        id: ['before', 'query', 'after'][index],
        kind: 'publication-operation',
        site: span(site),
        target: span(target),
        member,
      }
    }),
  ]
}

async function measure(run) {
  const start = performance.now()
  const result = await run()
  return { result, elapsedMs: Number((performance.now() - start).toFixed(1)) }
}

function relativeSpan(span) {
  return { ...span, file: relative(root, span.file) }
}

function projectGraph(graph, subjects, modeled = []) {
  const rows = subjects.map(({ id, kind, site, target, member }) => {
    const observation = graph.find((row) => sameSpan(row.site, site))
    const targets = observation?.targets ?? []
    return {
      id,
      kind,
      ...(member && { member }),
      site: relativeSpan(site),
      target: relativeSpan(target),
      mapping: observation?.status ?? 'unmapped',
      matched: targets.some((candidate) => sameSpan(candidate, target)),
      modeled: modeled.some(
        (edge) => edge.kind === kind && sameSpan(edge.site, site) && sameSpan(edge.entry, target),
      ),
      targets: targets.map(relativeSpan),
    }
  })
  return {
    rows,
    expected: rows.length,
    matched: rows.filter(({ matched }) => matched).length,
    typedDeliveries: rows.filter(({ modeled }) => modeled).length,
    additionalTargets: rows.reduce((total, row) => total + row.targets.length - Number(row.matched), 0),
  }
}

function summarizeDecision(row) {
  return {
    verdict: row.verdict,
    ...(row.conditionalOn && { conditionalOn: row.conditionalOn, assumptions: row.assumptions }),
    ...(row.missing && { missing: row.missing }),
    slots: row.slots.map(({ kind, status, demand }) => ({
      kind,
      status,
      site: relativeSpan(demand.site),
    })),
  }
}

function runtimeProbe(directory) {
  const output = join(directory, 'chronology.json')
  const scenario = spawnSync(process.execPath, [script, '--runtime-oracle', output], {
    encoding: 'utf8',
    timeout: 90_000,
    maxBuffer: 4 * 1024 * 1024,
  })
  if (scenario.error) throw scenario.error
  assert.equal(scenario.status, 0, scenario.stderr + scenario.stdout)
  const trace = JSON.parse(readFileSync(output, 'utf8'))
  const [initial, held, fresh, ...extra] = trace.filter(({ kind }) => kind === 'publication-open')
  assert.ok(initial && held && fresh)
  assert.deepEqual(extra, [])
  assert.equal(initial.draft, held.draft)
  assert.notEqual(held.draft, fresh.draft)
  assert.ok(
    [held, fresh].every(
      ({ provider, watch, lane }) =>
        provider === initial.provider && watch === initial.watch && lane === initial.lane,
    ),
  )
  const turns = [initial, held, fresh].map((opening, index) => {
    const { draft, lease, scope, provider, watch, lane } = opening
    const openedAt = trace.indexOf(opening)
    const [close, ...otherCloses] = trace.flatMap((row, position) => {
      if (row.kind !== 'publication-close' || row.lease !== lease) return []
      assert.deepEqual(
        { draft: row.draft, scope: row.scope, watch: row.watch },
        { draft, scope, watch },
      )
      return [position]
    })
    assert.deepEqual(otherCloses, [])
    assert.ok(close > openedAt)
    const membership = trace.flatMap((row, position) => {
      if (row.kind !== 'publication-member-start' || row.lease !== lease) return []
      assert.ok(position > openedAt && position < close)
      assert.deepEqual(
        {
          draft: row.draft,
          scope: row.scope,
          provider: row.provider,
          watch: row.watch,
          lane: row.lane,
        },
        { draft, scope, provider, watch, lane },
      )
      return [{ position, member: row.member }]
    })
    assert.equal(membership.length, 3)
    assert.equal(membership[0].member, membership[2].member)
    assert.notEqual(membership[0].member, membership[1].member)
    return {
      role: ['initial', 'held', 'fresh'][index],
      draft,
      lease,
      scope,
      provider,
      watch,
      lane,
      membership,
      close,
    }
  })
  const declared = trace.filter(
    ({ kind, watch, lane, provider }) =>
      kind === 'publication-declare' &&
      watch === initial.watch &&
      lane === initial.lane &&
      provider === initial.provider,
  )
  assert.equal(declared.length, 1)
  const memberWord = ({ membership }) => membership.map(({ member }) => member)
  assert.deepEqual(memberWord(turns[0]).slice(0, 2), declared[0].members)
  assert.deepEqual(memberWord(turns[1]), memberWord(turns[0]))
  assert.deepEqual(memberWord(turns[2]), memberWord(turns[0]))
  assert.ok(turns[1].membership.some(({ position }) => position > turns[2].close))
  assert.ok(turns[1].close > turns[2].close)
  return {
    scenario: 'isolated DSH settings editor and Free Search tool',
    receipts: trace.length,
    turns,
  }
}

export async function compareDshPublication(engineDir, { candidateOutput } = {}) {
  const directory = mkdtempSync(join(tmpdir(), 'cordis-jelly-publication-'))
  try {
    const config = join(directory, 'tsconfig.json')
    writeFileSync(
      config,
      JSON.stringify({
        extends: resolve(root, 'tsconfig.base.json'),
        compilerOptions: {
          allowJs: true,
          checkJs: false,
          types: ['node'],
          typeRoots: [resolve(root, 'node_modules/@types')],
          allowImportingTsExtensions: true,
        },
        files: [entry, authored].map((file) => resolve(root, file)),
      }),
    )
    const parsed = parseProject(config)
    const program = ts.createProgram({ rootNames: parsed.fileNames, options: parsed.options })
    assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
    const source = program.getSourceFile(resolve(root, authored))
    assert.ok(source)
    const subjects = authoredSubjects(source)
    const a = await measure(() => analyzeEffectsSource(program, source))
    const ownership = a.result.obligations.find(
      ({ check, evidence }) =>
        check === 'async-work-ownership' && evidence.ownership === 'framework-publication',
    )
    const scopeLifetime = a.result.obligations.find(
      ({ check, phase }) => check === 'scope-lifetime' && phase === 'publication-scope',
    )
    assert.equal(ownership?.verdict, 'verified')
    assert.equal(scopeLifetime?.verdict, 'unknown')
    const sourceGrounds = inspectPublicationCoverage(program)
    assert.equal(
      sourceGrounds.publications.length,
      1,
      'Expected one authored Free Search publication lease',
    )

    const b = await measure(() =>
      analyzeJelly({
        engineDir,
        baseDir: root,
        projectConfig: config,
        entries: [entry],
        queries: subjects.map(({ site }) => site),
        timeoutSeconds: 90,
      }),
    )
    const raw = b.result
    const c = await measure(() =>
      inspectJellyProject(config, {
        engineDir,
        baseDir: root,
        entry,
        publications: true,
        timeoutSeconds: 90,
      }),
    )
    const augmented = c.result
    assert.deepEqual(augmented.engine.engine, raw.engine)
    assert.equal(raw.diagnostics.incomplete, false)
    assert.equal(augmented.engine.diagnostics.incomplete, false)
    const rawGraph = projectGraph(raw.raw, subjects)
    const supplementedGraph = projectGraph(
      augmented.engine.augmented,
      subjects,
      augmented.engine.modeledCalls,
    )
    assert.equal(supplementedGraph.typedDeliveries, subjects.length)
    assert.equal(supplementedGraph.matched, subjects.length)
    assert.ok(rawGraph.matched < supplementedGraph.matched)
    assert.deepEqual(projectGraph(augmented.engine.raw, subjects).rows, rawGraph.rows)

    function refine(graph) {
      const coverage = auditJellyCoverage(sourceGrounds.demands, graph)
      const [result, ...extra] = refinePublications(sourceGrounds.publications, coverage)
      assert.deepEqual(extra, [])
      assert.ok(result)
      return summarizeDecision(result)
    }
    const d = await measure(() => refine(augmented.engine))
    assert.equal(d.result.verdict, 'verified')
    assert.equal(d.result.conditionalOn, 'admitted-exact-publication')
    assert.deepEqual(
      augmented.publications.map(summarizeDecision),
      [d.result],
      'Project inspection must return the independently audited result for this engine.',
    )
    const controls = subjects.map(({ id, kind, site }) => {
      const retainedGraph = augmented.engine.modeledCalls.filter(
        (edge) => edge.kind !== kind || !sameSpan(edge.site, site),
      )
      assert.equal(retainedGraph.length, augmented.engine.modeledCalls.length - 1)
      const result = refine({ ...augmented.engine, modeledCalls: retainedGraph })
      assert.equal(
        result.verdict,
        'unknown',
        'Removing the typed candidate must prevent verification: ' + id,
      )
      assert.equal(result.missing, kind)
      return { removed: id, missing: result.missing, verdict: result.verdict }
    })
    const schema = subjects.find(({ id }) => id === 'before')
    const builder = subjects.find(({ id }) => id === 'builder')
    assert.ok(schema && builder)
    const substitutions = [
      { replaced: 'member', change: { member: 'query' } },
      { replaced: 'operation-record', change: { operationRecord: builder.target } },
    ]
    for (const { replaced, change } of substitutions) {
      const altered = augmented.engine.modeledCalls.map((edge) =>
        edge.kind === 'publication-operation' && sameSpan(edge.site, schema.site)
          ? { ...edge, ...change }
          : edge,
      )
      const result = refine({ ...augmented.engine, modeledCalls: altered })
      assert.equal(result.verdict, 'unknown')
      assert.equal(result.missing, 'publication-operation')
      controls.push({ replaced, missing: result.missing, verdict: result.verdict })
    }

    const oracle = runtimeProbe(directory)
    if (candidateOutput) writeFileSync(candidateOutput, JSON.stringify(augmented) + '\n')
    return {
      schema: 1,
      node: process.version,
      typescript: ts.version,
      jelly: raw.engine,
      inputDigests: Object.fromEntries(
        [
          entry,
          authored,
          fixture + 'package-lock.json',
          'packages/cordis-safe/lib/effects/runtime.js',
          'packages/cordis-safe/lib/effects/reactive.js',
          'packages/cordis-safe/lib/effects/definitions.js',
        ].map((file) => [file, digest(readFileSync(resolve(root, file)))]),
      ),
      A: {
        ownership: { verdict: ownership.verdict, conditionalOn: ownership.conditionalOn },
        completeScopeLifetime: scopeLifetime.verdict,
        elapsedMs: a.elapsedMs,
      },
      B: {
        property: 'unknown',
        graph: rawGraph,
        elapsedMs: b.elapsedMs,
        diagnostics: raw.diagnostics,
      },
      C: {
        property: 'unknown',
        graph: supplementedGraph,
        projectElapsedMs: c.elapsedMs,
        diagnostics: augmented.engine.diagnostics,
      },
      D: { ...d.result, completeScopeLifetime: 'unknown', elapsedMs: d.elapsedMs, controls },
      oracle,
    }
  } finally {
    rmSync(directory, { recursive: true, force: true })
  }
}

if (process.argv[1] && realpathSync(process.argv[1]) === script) {
  if (process.argv[2] === '--runtime-oracle') {
    const { status, chronology } = runFixture('coupled', { traceChronological: true })
    assert.equal(status, 0, 'The DSH coupled run must succeed.')
    assert.ok(chronology)
    writeFileSync(process.argv[3], JSON.stringify(chronology))
  } else {
    const { values } = parseArgs({
      options: {
        jelly: { type: 'string' },
        output: { type: 'string' },
        'candidate-output': { type: 'string' },
      },
    })
    if (!values.jelly) throw new TypeError('Supply --jelly <checkout> for the pinned Jelly engine.')
    const report = await compareDshPublication(resolve(values.jelly), {
      candidateOutput: values['candidate-output'],
    })
    const encoded = JSON.stringify(report, null, 2) + '\n'
    if (values.output) writeFileSync(values.output, encoded)
    else process.stdout.write(encoded)
  }
}
