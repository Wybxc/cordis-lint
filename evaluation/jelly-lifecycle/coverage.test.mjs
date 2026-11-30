import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import test from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { inspectFrameworkModel } from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import {
  auditJellyCoverage,
  auditJellyCoverageFacts,
  projectJellyCoverage,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-coverage.js'
import { inspectNativeHandoffCoverage } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-native-coverage.js'
import { providerCoverageEnvelope } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-provider-coverage.js'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'
import { agentEntry, agentFiles, agentSubjects, observeAgentControl } from './agent-control.mjs'
import {
  providerEntry,
  providerSource,
  providerSubjects,
  runProviderOracle,
} from './provider-oracle.mjs'

const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const engineDir = process.env.CORDIS_JELLY_ROOT
const pinned = { skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly coverage tests' }

function authenticated(span) {
  const file = realpathSync(resolve(root, span.file))
  return {
    file,
    start: span.start,
    end: span.end,
    sha256: createHash('sha256').update(readFileSync(file)).digest('hex'),
  }
}

function sameSpan(left, right) {
  return (
    left.file === right.file &&
    left.start === right.start &&
    left.end === right.end &&
    left.sha256 === right.sha256
  )
}

function unique(rows, predicate, message) {
  const selected = rows.filter(predicate)
  assert.equal(selected.length, 1, message)
  return selected[0]
}

async function analyze(entry, files, queries, collect) {
  const directory = await mkdtemp(join(tmpdir(), 'cordis-jelly-source-coverage-'))
  try {
    const projectConfig = join(directory, 'analysis.json')
    await writeFile(
      projectConfig,
      JSON.stringify({
        extends: resolve(root, 'tsconfig.base.json'),
        compilerOptions: {
          allowJs: true,
          allowImportingTsExtensions: true,
          lib: ['ES2024'],
          noEmit: true,
          typeRoots: [resolve(root, 'node_modules/@types')],
        },
        files: [entry, ...files].map((file) => resolve(root, file)),
      }),
    )
    const { config } = ts.readConfigFile(projectConfig, ts.sys.readFile)
    const parsed = ts.parseJsonConfigFileContent(config, ts.sys, directory)
    assert.deepEqual(parsed.errors, [])
    const program = ts.createProgram({ rootNames: parsed.fileNames, options: parsed.options })
    for (const path of files) {
      const source = program.getSourceFile(resolve(root, path))
      assert.ok(source)
      assert.deepEqual(ts.getPreEmitDiagnostics(program, source), [])
    }
    const model = inspectFrameworkModel(program)
    const { demands, resourcePairs = [] } = collect(program, model)
    const engine = await analyzeJelly({
      engineDir,
      baseDir: root,
      projectConfig,
      entries: [entry],
      resourcePairs,
      queries: [
        ...new Map(
          [...queries, ...demands.map(({ site }) => site)].map((span) => [
            JSON.stringify([span.file, span.start, span.end]),
            span,
          ]),
        ).values(),
      ],
      frameworkCalls: model.calls.map((edge) => ({
        ...edge,
        site: authenticated(edge.site),
        entry: authenticated(edge.entry),
      })),
    })
    assert.equal(engine.diagnostics.errors, 0, JSON.stringify(engine.diagnostics.issues))
    assert.equal(engine.diagnostics.incomplete, false)
    return { engine, demands, resourcePairs }
  } finally {
    await rm(directory, { recursive: true, force: true })
  }
}

function graphTarget(engine, site, target) {
  return engine.augmented.some(
    (row) => sameSpan(row.site, site) && row.targets.some((entry) => sameSpan(entry, target)),
  )
}

function changeObservation(engine, site, change) {
  const amend = (rows) => rows.map((row) => (sameSpan(row.site, site) ? change(row) : row))
  return { ...engine, raw: amend(engine.raw), augmented: amend(engine.augmented) }
}

function slotAt(rows, { site, callers, relation }) {
  return unique(
    rows,
    (row) =>
      row.relation === relation &&
      sameSpan(row.site, site) &&
      row.callers.length === callers.length &&
      row.callers.every((caller, index) => sameSpan(caller, callers[index])),
    `Exact authored ${relation} slot at ${site.start}, context ${callers.map(({ start }) => start)}`,
  )
}

function requireIssue(result, demand, issue) {
  assert.equal(result.status, 'unknown')
  const slot = slotAt(result.slots, demand)
  assert.equal(slot.status, 'unknown')
  assert.ok(
    slot.issues.some(({ kind }) => kind === issue),
    JSON.stringify(slot.issues),
  )
}

test(
  'Provider coverage distinguishes its two real caller contexts and requires typed child delivery',
  pinned,
  async () => {
    const subjects = providerSubjects(root)
    const oracle = runProviderOracle(root, subjects)
    const { engine, demands } = await analyze(
      providerEntry,
      [providerSource],
      [subjects.hostRoute, subjects.providerCall].map(authenticated),
      (program) => ({
        demands: providerCoverageEnvelope(
          program,
          program.getSourceFile(resolve(root, providerSource)),
          {
            component: 'Store',
            provision: 0,
            member: 'read',
          },
        ),
      }),
    )
    assert.equal(demands.length, 4)
    const [held, fresh] = oracle.runs
    const checked = auditJellyCoverage(demands, engine)
    assert.equal(checked.status, 'covered')
    assert.equal(checked.engineIncomplete, false)
    for (const path of [held, fresh]) {
      const helper = authenticated(path.helper)
      const fork = slotAt(demands, {
        site: authenticated(path.fork),
        callers: [helper],
        relation: 'with-scope',
      })
      const relay = slotAt(demands, { site: helper, callers: [], relation: 'javascript' })
      assert.deepEqual(fork.evidence, { kind: 'known', target: authenticated(subjects.child) })
      assert.deepEqual(relay.evidence, { kind: 'known', target: authenticated(subjects.relay) })
    }
    const heldHelper = slotAt(demands, {
      site: authenticated(held.helper),
      callers: [],
      relation: 'javascript',
    })
    const freshHelper = slotAt(demands, {
      site: authenticated(fresh.helper),
      callers: [],
      relation: 'javascript',
    })
    const forkAt = { site: authenticated(held.fork), relation: 'with-scope' }
    const heldFork = slotAt(demands, { ...forkAt, callers: [heldHelper.site] })
    const freshFork = slotAt(demands, { ...forkAt, callers: [freshHelper.site] })

    const omittedHelper = changeObservation(engine, heldHelper.site, (row) => ({ ...row, targets: [] }))
    const omitted = auditJellyCoverage(demands, omittedHelper)
    requireIssue(omitted, heldHelper, 'missing-target')
    assert.equal(slotAt(omitted.slots, freshHelper).status, 'covered')

    const unqualified = {
      ...engine,
      modeledCalls: engine.modeledCalls.filter(({ kind }) => kind !== 'with-scope'),
    }
    assert.ok(graphTarget(unqualified, heldFork.site, heldFork.evidence.target))
    const missingDelivery = auditJellyCoverage(demands, unqualified)
    requireIssue(missingDelivery, heldFork, 'missing-target')
    requireIssue(missingDelivery, freshFork, 'missing-target')

    const proposed = projectJellyCoverage(demands, engine)
    const heldClaim = slotAt(proposed, heldFork)
    const contextualOmission = auditJellyCoverageFacts(
      demands,
      proposed.filter((row) => row !== heldClaim),
    )
    requireIssue(contextualOmission, heldFork, 'missing-target')
    assert.equal(slotAt(contextualOmission.slots, freshFork).status, 'covered')

    const extraTarget = {
      ...heldClaim,
      evidence: { kind: 'known', target: authenticated(subjects.providerHandler) },
    }
    requireIssue(
      auditJellyCoverageFacts(demands, [...proposed, extraTarget]),
      heldFork,
      'unexpected-target',
    )
  },
)

test(
  'Agent coverage retains exact handoff identity and does not close an explicit native premise',
  pinned,
  async () => {
    const subjects = agentSubjects(root)
    const { evidence } = observeAgentControl()
    const failed = unique(evidence.targets, ({ role }) => role === 'failed', 'Actual native refusal')
    const cancelled = unique(
      evidence.targets,
      ({ role }) => role === 'cancelled',
      'Actual owned cleanup',
    )
    assert.deepEqual(failed.word, ['reserve', 'refused'])
    assert.equal(failed.leaseObject, undefined)
    assert.deepEqual(cancelled.word, ['reserve', 'acquired', 'claim', 'released'])
    assert.equal(cancelled.cleanup, 'signal')
    assert.notEqual(failed.fileObject, cancelled.fileObject)

    const { engine, demands, resourcePairs } = await analyze(
      agentEntry,
      agentFiles,
      [],
      (program, model) => {
        const selected = inspectNativeHandoffCoverage(program, model)
        const withoutFrameworkDiscovery = inspectNativeHandoffCoverage(program, {
          ...model,
          calls: [],
          resourcePairs: [],
        })
        assert.equal(withoutFrameworkDiscovery.demands.length, selected.demands.length)
        assert.deepEqual(withoutFrameworkDiscovery.resourcePairs, [])
        const acquisition = slotAt(withoutFrameworkDiscovery.demands, {
          site: authenticated(subjects.acquireSite),
          callers: [],
          relation: 'resource-acquire',
        })
        assert.equal(acquisition.evidence.kind, 'open')
        return selected
      },
    )
    assert.equal(demands.length, 4)
    const pair = {
      site: authenticated(subjects.acquireSite),
      acquire: authenticated(subjects.acquisitionBoundary),
      release: authenticated(subjects.releaseBoundary),
      lease: authenticated(subjects.lease),
    }
    assert.deepEqual(resourcePairs, [pair])
    const transfer = unique(
      engine.resourceTransfers,
      (row) => sameSpan(row.site, pair.site),
      'Actual private transfer',
    )
    assert.deepEqual(transfer, {
      ...pair,
      status: 'fulfilled-candidate',
      values: [pair.lease],
    })
    const expected = [
      ['resource-acquire', subjects.acquireSite, subjects.acquisitionBoundary],
      ['private-release', subjects.acquireSite, subjects.releaseBoundary],
      ['javascript', subjects.acquireCall, subjects.nativeFactory],
      ['javascript', subjects.releaseCall, subjects.leaseClose],
    ].map(([relation, site, target]) => ({
      relation,
      site: authenticated(site),
      callers:
        relation === 'resource-acquire'
          ? []
          : [relation === 'private-release' ? pair.acquire : pair.site],
      evidence: {
        kind: 'known',
        target: authenticated(target),
        ...(relation === 'private-release' && { lease: pair.lease }),
      },
    }))
    for (const demand of expected) {
      assert.deepEqual(slotAt(demands, demand).evidence, demand.evidence)
      assert.equal(demand.site.sha256, evidence.sourceDigests[subjects.acquireSite.file])
    }
    const [, release, factory, close] = expected
    const actual = auditJellyCoverage(demands, engine)
    assert.equal(actual.status, 'covered')
    assert.equal(actual.slots.length, 4)
    assert.ok(
      !engine.raw.some(
        (row) =>
          sameSpan(row.site, close.site) &&
          row.targets.some((target) => sameSpan(target, close.evidence.target)),
      ),
    )
    const omittedTransfer = {
      ...engine,
      resourceTransfers: engine.resourceTransfers.filter((row) => row !== transfer),
    }
    assert.ok(graphTarget(omittedTransfer, close.site, close.evidence.target))
    requireIssue(auditJellyCoverage(demands, omittedTransfer), release, 'missing-target')
    const alterTransfer = (change) => ({
      ...engine,
      resourceTransfers: engine.resourceTransfers.map((row) =>
        row === transfer ? { ...row, ...change } : row,
      ),
    })
    for (const change of [
      { release: factory.evidence.target },
      { status: 'open' },
      { values: [] },
      { values: [factory.evidence.target] },
      { lease: factory.evidence.target, values: [factory.evidence.target] },
    ]) {
      requireIssue(auditJellyCoverage(demands, alterTransfer(change)), release, 'missing-target')
    }
    const missingClose = changeObservation(engine, close.site, (row) => ({ ...row, targets: [] }))
    requireIssue(auditJellyCoverage(demands, missingClose), close, 'missing-target')

    const cli = spawnSync(
      process.execPath,
      [
        resolve(root, 'packages/eslint-plugin-cordis/bin/cordis-lint.mjs'),
        'candidates',
        '--jelly',
        resolve(root, engineDir),
        '--project',
        'examples/agent-harness/tsconfig.json',
        '--base-dir',
        root,
        '--entry',
        agentEntry,
        '--strict',
        '--format',
        'json',
      ],
      { cwd: root, encoding: 'utf8' },
    )
    assert.ifError(cli.error)
    assert.equal(cli.status, 0, cli.stderr)
    assert.equal(JSON.parse(cli.stdout).coverage.status, 'covered')

    const impersonated = changeObservation(engine, close.site, (row) => ({
      ...row,
      targets: [
        {
          ...close.evidence.target,
          sha256: '0'.repeat(64),
        },
      ],
    }))
    requireIssue(auditJellyCoverage(demands, impersonated), close, 'missing-target')
    const wrongReceiver = changeObservation(engine, close.site, (row) => ({
      ...row,
      targets: [factory.evidence.target],
    }))
    requireIssue(auditJellyCoverage(demands, wrongReceiver), close, 'missing-target')

    const facts = projectJellyCoverage(demands, engine)
    const closeFact = slotAt(facts, close)
    const unhashed = { ...closeFact, site: { ...closeFact.site, sha256: undefined } }
    requireIssue(auditJellyCoverageFacts([unhashed], [unhashed]), unhashed, 'unbound-source')
    const unscoped = facts.map((fact) => (fact === closeFact ? { ...fact, callers: [] } : fact))
    requireIssue(auditJellyCoverageFacts(demands, unscoped), close, 'missing-target')

    // This stronger demand asks about the native fulfillment, beyond authored method identity.
    const hostPremise = {
      ...close,
      evidence: {
        kind: 'open',
        reason: 'Native FileHandle close fulfillment is outside the authored candidate-target graph.',
      },
    }
    const stronger = [...demands, hostPremise]
    const both = projectJellyCoverage(stronger, engine)
    requireIssue(auditJellyCoverageFacts(stronger, both), hostPremise, 'open-source')
    requireIssue(
      auditJellyCoverageFacts(
        stronger,
        both.filter(({ evidence }) => evidence.kind !== 'open'),
      ),
      hostPremise,
      'missing-open',
    )
  },
)
