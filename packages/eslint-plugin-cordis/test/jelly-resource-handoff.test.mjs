import assert from 'node:assert/strict'
import { realpathSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { analyzeEffectsSource } from '../lib/analyzer/effects-source.js'
import { auditJellyCoverage, auditJellyCoverageFacts } from '../lib/analyzer/jelly-coverage.js'
import { analyzeJelly } from '../lib/analyzer/jelly-engine.js'
import {
  inspectResourceHandoffCoverage,
  refineResourceHandoffs,
} from '../lib/analyzer/jelly-resource-handoff.js'
import { inspectStartupCoverage } from '../lib/analyzer/jelly-startup-coverage.js'
import { parseProject } from '../lib/analyzer/project.js'

const root = realpathSync(fileURLToPath(new URL('../../../', import.meta.url)))
const app = join(root, 'examples/lifecycle-effects/app.ts')
const config = join(root, 'examples/lifecycle-effects/tsconfig.json')

function notebook(edit) {
  const parsed = parseProject(config)
  const host = ts.createCompilerHost(parsed.options)
  if (edit) {
    const readFile = host.readFile.bind(host)
    host.readFile = (path) => {
      const bytes = readFile(path)
      return path === app && bytes !== undefined ? edit(bytes) : bytes
    }
  }
  const program = ts.createProgram({
    host,
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
  })
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map(({ messageText }) => messageText),
    [],
  )
  const source = program.getSourceFile(app)
  assert.ok(source)
  return {
    source,
    program,
    startup: inspectStartupCoverage(program),
    obligations: analyzeEffectsSource(program, source).obligations,
  }
}

test('SQLite handoff requires separate exact startup, fulfillment and compensation roles', () => {
  const { program, source, startup, obligations } = notebook()
  const { demands, handoffs } = inspectResourceHandoffCoverage(program, startup.demands, obligations)
  assert.equal(handoffs.length, 1)
  assert.equal(handoffs[0].source.verdict, 'verified')
  assert.deepEqual(
    demands.map(({ relation }) => relation),
    ['startup-task', 'startup-acquire', 'startup-release', 'javascript'],
  )
  assert.equal(source.text.slice(demands[3].site.start, demands[3].site.end), 'release(lease)')
  assert.deepEqual(demands[3].callers, [demands[1].site, demands[1].evidence.target])
  assert.deepEqual(demands[3].evidence.target, demands[2].evidence.target)
  assert.equal(
    source.text.slice(demands[2].evidence.lease.start, demands[2].evidence.lease.end),
    '{ connection, generation }',
  )

  const [verified] = refineResourceHandoffs(handoffs, auditJellyCoverageFacts(demands, demands))
  assert.equal(verified.verdict, 'verified')
  for (const [index, absent] of demands.entries()) {
    const supplied = demands.filter((demand) => demand !== absent)
    const [unknown] = refineResourceHandoffs(handoffs, auditJellyCoverageFacts(demands, supplied))
    assert.equal(unknown.verdict, 'unknown')
    assert.equal(unknown.missing, verified.slots[index].kind)
  }
  const substituted = demands.map((demand) =>
    demand.relation === 'startup-release'
      ? { ...demand, evidence: { ...demand.evidence, lease: demands[3].site } }
      : demand,
  )
  const [wrongLease] = refineResourceHandoffs(handoffs, auditJellyCoverageFacts(demands, substituted))
  assert.equal(wrongLease.verdict, 'unknown')
  assert.equal(wrongLease.missing, 'startup-release')
  const [incomplete] = refineResourceHandoffs(handoffs, auditJellyCoverageFacts(demands, demands, true))
  assert.equal(incomplete.verdict, 'unknown')
  assert.equal(incomplete.missing, 'startup-task')

  const noStartup = inspectResourceHandoffCoverage(program, [], obligations)
  const [stillOpen] = refineResourceHandoffs(
    noStartup.handoffs,
    auditJellyCoverageFacts(noStartup.demands, noStartup.demands),
  )
  assert.equal(stillOpen.verdict, 'unknown')
  assert.equal(stillOpen.missing, 'startup-task')

  const sourceObligation = handoffs[0].source
  const unresolved = {
    ...sourceObligation,
    verdict: 'unknown',
    evidence: { ...sourceObligation.evidence, disposition: 'unresolved' },
  }
  const openSource = inspectResourceHandoffCoverage(program, startup.demands, [unresolved])
  assert.equal(openSource.demands.length, 1)
  assert.equal(openSource.demands[0].evidence.kind, 'open')
  const [unknownSource] = refineResourceHandoffs(
    openSource.handoffs,
    auditJellyCoverageFacts(openSource.demands, openSource.demands),
  )
  assert.equal(unknownSource.verdict, 'unknown')
  assert.equal(unknownSource.missing, 'source')

  const witness = {
    ...sourceObligation,
    verdict: 'refuted',
    evidence: { ...sourceObligation.evidence, disposition: 'abandoned-before-transfer' },
  }
  const refutedSource = inspectResourceHandoffCoverage(program, [], [witness])
  assert.deepEqual(refutedSource.demands, [])
  const [refuted] = refineResourceHandoffs(
    refutedSource.handoffs,
    auditJellyCoverageFacts([], [], true),
  )
  assert.equal(refuted.verdict, 'refuted')
})

test('SQLite source distinguishes a feasible abandoned allocation from uncovered paths', () => {
  const variants = [
    [
      'const lease = { connection, generation }',
      'throw "failure"\n          const lease = { connection, generation }',
      'refuted',
      'throw "failure"',
    ],
    [
      'const lease = { connection, generation }',
      [
        'try {',
        '            try { throw "initial" } finally {}',
        '          } finally {',
        '            throw "replacement"',
        '          }',
        '          const lease = { connection, generation }',
      ].join('\n'),
      'refuted',
      'throw "replacement"',
    ],
    [
      'const lease = { connection, generation }',
      [
        'try { throw "initial" } catch {',
        '            release({ connection, generation })',
        '          } finally {',
        '            throw "replacement"',
        '          }',
        '          const lease = { connection, generation }',
      ].join('\n'),
      'unknown',
    ],
    ['release(lease)', 'void lease', 'unknown'],
    [
      'release(lease)',
      'release({ ...lease, connection: new DatabaseSync(config.filename) })',
      'unknown',
    ],
  ]
  for (const [before, after, expected, witness] of variants) {
    const { obligations, source, program } = notebook((bytes) => {
      assert.ok(bytes.includes(before))
      return bytes.replace(before, after)
    })
    const [result] = obligations.filter(({ check }) => check === 'native-resource-handoff')
    assert.equal(result.verdict, expected)
    const diagnostics = analyzeEffectsSource(program, source).diagnostics
    assert.equal(
      diagnostics.some(({ stableCode }) => stableCode === 'CL6017'),
      expected === 'refuted',
    )
    if (expected === 'refuted') {
      assert.equal(result.conditionalOn, 'native-resource-opened')
      const offset = source.text.indexOf(witness)
      assert.ok(offset >= 0, witness)
      const { line, character } = source.getLineAndCharacterOfPosition(offset)
      assert.deepEqual(result.evidence.boundary, {
        file: source.fileName,
        line: line + 1,
        column: character + 1,
        endLine: line + 1,
        endColumn: character + witness.length + 1,
      })
    } else {
      assert.equal(result.evidence.disposition, 'unresolved')
    }
  }
})

test('a SQLite driver finalizer must preserve both transfer and compensation', () => {
  const catchTail = 'release(lease)\n            throw error\n          }'
  for (const [finalizer, expected] of [
    ['try { void 0 } finally {}', 'verified'],
    ['return lease', 'unknown'],
  ]) {
    const { obligations } = notebook((bytes) => {
      assert.ok(bytes.includes(catchTail))
      return bytes.replace(catchTail, `${catchTail} finally { ${finalizer} }`)
    })
    const [result] = obligations.filter(({ check }) => check === 'native-resource-handoff')
    assert.equal(result.verdict, expected)
    assert.equal(
      result.evidence.disposition,
      expected === 'verified' ? 'protected-transfer' : 'unresolved',
    )
  }
})

const engineDir = process.env.CORDIS_JELLY_ROOT
test(
  'pinned Jelly binds the unchanged Notebook SQLite compensation and private lease',
  {
    skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge',
  },
  async () => {
    const { program, startup, obligations } = notebook()
    const { demands, handoffs } = inspectResourceHandoffCoverage(program, startup.demands, obligations)
    const engine = await analyzeJelly({
      engineDir,
      baseDir: root,
      projectConfig: config,
      entries: ['examples/lifecycle-effects/main.ts'],
      queries: demands.map(({ site }) => site),
      startupFlows: startup.flows,
    })
    assert.equal(engine.diagnostics.incomplete, false)
    const [decision] = refineResourceHandoffs(handoffs, auditJellyCoverage(demands, engine))
    assert.equal(decision.verdict, 'verified')
    assert.ok(decision.slots.every(({ status }) => status === 'covered'))
    const compensation = demands.find(({ relation }) => relation === 'javascript')
    const raw = engine.raw.find(({ site }) => site.start === compensation.site.start)
    assert.equal(raw.status, 'mapped')
    assert.deepEqual(raw.targets, [compensation.evidence.target])
  },
)
