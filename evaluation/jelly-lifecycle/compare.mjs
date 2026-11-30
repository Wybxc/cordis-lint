import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import {
  copyFileSync,
  cpSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  realpathSync,
  rmSync,
  writeFileSync,
} from 'node:fs'
import { tmpdir } from 'node:os'
import { dirname, isAbsolute, relative, resolve } from 'node:path'
import { performance } from 'node:perf_hooks'
import { parseArgs } from 'node:util'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import {
  analyzeEffectsSource,
  inspectAsyncProviderSourcePaths,
  inspectFrameworkModel,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import { assertAgentFileSourceClaim } from '../../verification/conformance/agent-file-lifetime.mjs'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'
import { auditJellyCoverage } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-coverage.js'
import {
  inspectNativeHandoffCoverage,
  refineNativeHandoffs,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-native-coverage.js'
import {
  agentApp,
  agentDomain,
  agentEntry,
  agentFiles,
  agentSubjects,
  checkAgentEntry,
  observeAgentControl,
} from './agent-control.mjs'
import {
  checkProviderEntry,
  providerEntry,
  providerSource,
  providerSubjects,
  runProviderOracle,
} from './provider-oracle.mjs'

const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const mib = 1024 * 1024
const digest = (path) =>
  createHash('sha256')
    .update(readFileSync(resolve(root, path)))
    .digest('hex')

function sameSpan(a, b) {
  return a?.file === b.file && a.start === b.start && a.end === b.end
}

function anchors(subjects) {
  const { fork, helpers, relay, child, hostRoute, routeHandler, providerCall, providerHandler } =
    subjects
  return [
    { id: 'held-helper', relation: 'javascript', site: helpers[0], target: relay },
    { id: 'fresh-helper', relation: 'javascript', site: helpers[1], target: relay },
    { id: 'host-delivery', relation: 'callback-dispatch', site: hostRoute, target: routeHandler },
    {
      id: 'provider-delivery',
      relation: 'provider-operation',
      site: providerCall,
      target: providerHandler,
    },
    { id: 'child-delivery', relation: 'with-scope', site: fork, target: child },
  ]
}

function normalize(base, span) {
  const file = isAbsolute(span.file) ? relative(base, span.file) : span.file
  return { file, start: span.start, end: span.end }
}

function foldGraph(base, rows, observations, modeledCalls = []) {
  return rows.map(({ id, relation, site, target }) => {
    const observation = observations.find((item) => sameSpan(normalize(base, item.site), site))
    const targets = (observation?.targets ?? []).map((span) => normalize(base, span))
    const matched = targets.some((span) => sameSpan(span, target))
    const modeled = modeledCalls.some(
      (edge) =>
        edge.kind === relation &&
        sameSpan(normalize(base, edge.site), site) &&
        sameSpan(normalize(base, edge.entry), target),
    )
    return {
      id,
      relation,
      site,
      target,
      mapping: observation?.status ?? 'unmapped',
      matched,
      modeled,
      targets,
    }
  })
}

function measures(rows) {
  return ['javascript', 'framework'].map((family) => {
    const part = rows.filter((row) => (row.relation === 'javascript') === (family === 'javascript'))
    return {
      family,
      observed: part.length,
      spanMatched: part.filter(({ matched }) => matched).length,
      typedDeliveryCandidates: part.filter(({ modeled }) => modeled).length,
      additionalTargets: part.reduce(
        (count, row) => count + row.targets.length - Number(row.matched),
        0,
      ),
    }
  })
}

function prepare(base, entry, files) {
  for (const path of [entry, ...files]) {
    mkdirSync(dirname(resolve(base, path)), { recursive: true })
    copyFileSync(resolve(root, path), resolve(base, path))
  }
  const installed = resolve(base, 'node_modules/cordis-safe')
  mkdirSync(installed, { recursive: true })
  copyFileSync(resolve(root, 'packages/cordis-safe/package.json'), resolve(installed, 'package.json'))
  cpSync(resolve(root, 'packages/cordis-safe/lib'), resolve(installed, 'lib'), { recursive: true })
  writeFileSync(resolve(base, 'package.json'), JSON.stringify({ type: 'module' }) + '\n')
  writeFileSync(
    resolve(base, 'tsconfig.json'),
    JSON.stringify({
      compilerOptions: {
        module: 'NodeNext',
        target: 'ES2022',
        allowJs: true,
        allowImportingTsExtensions: true,
        noEmit: true,
        strict: true,
        skipLibCheck: true,
      },
      files: [entry, ...files],
    }) + '\n',
  )
}

async function measure(run) {
  const rssBefore = process.memoryUsage().rss
  const began = performance.now()
  const result = await run()
  return {
    result,
    cost: {
      elapsedMs: Math.round((performance.now() - began) * 10) / 10,
      rssBeforeMiB: Math.round(rssBefore / mib),
      rssAfterMiB: Math.round(process.memoryUsage().rss / mib),
    },
  }
}

function createAuthorProgram(entry, target, base = root) {
  const file = resolve(base, target)
  const program = ts.createProgram([file, resolve(base, entry)], {
    allowJs: true,
    allowImportingTsExtensions: true,
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    lib: ['lib.es2024.d.ts'],
    strict: true,
    noEmit: true,
    types: ['node'],
    typeRoots: [resolve(root, 'node_modules/@types')],
    paths: { 'cordis-safe': [resolve(root, 'packages/cordis-safe/lib/index.d.ts')] },
  })
  const source = program.getSourceFile(file)
  assert.ok(source)
  assert.deepEqual(ts.getPreEmitDiagnostics(program, source), [])
  return { program, source }
}

function baseline(program, source, subjects) {
  const report = analyzeEffectsSource(program, source)
  const checks = report.obligations.flatMap((entry) => {
    const { phase, check, verdict, line, column, conditionalOn } = entry
    const offset = source.getPositionOfLineAndCharacter(line - 1, column - 1)
    const helper = subjects.helpers.find(({ start }) => start === offset)
    if (check === 'async-work-ownership' && helper)
      return [{ check, phase, verdict, site: helper, ...(conditionalOn && { conditionalOn }) }]
    const handler = [subjects.providerHandler, subjects.routeHandler, subjects.child].find(
      ({ start }) => start === offset,
    )
    if (check === 'scope-lifetime' && handler)
      return [{ check, phase, verdict, site: handler, ...(conditionalOn && { conditionalOn }) }]
    return []
  })
  return { generalCallGraph: 'unavailable', checks }
}

function rebaseCalls(model, base, sourceBase = root) {
  const rebase = (span) => {
    const sha256 = model.sources[span.file]
    assert.match(sha256, /^[0-9a-f]{64}$/)
    return { ...span, file: resolve(base, relative(sourceBase, span.file)), sha256 }
  }
  return model.calls.map(({ site, entry, service, component, ...other }) => ({
    ...other,
    site: rebase(site),
    entry: rebase(entry),
    service: rebase(service),
    ...(component && { component: rebase(component) }),
  }))
}

function refine(program, source, subjects, rows) {
  const providerRow = rows.find(({ id }) => id === 'provider-delivery')
  const childRow = rows.find(({ id }) => id === 'child-delivery')
  if (!providerRow.modeled || !childRow.modeled) {
    return {
      status: 'unknown',
      reason: 'missing-framework-candidate',
      retained: rows.filter(({ modeled }) => modeled).map(({ id }) => id),
    }
  }
  const proof = inspectAsyncProviderSourcePaths(program, source, {
    component: 'Store',
    provision: 0,
    member: 'read',
  })
  if (proof.status === 'unknown') return { status: 'unknown', reason: proof.reason }
  function atOccurrence(point, span) {
    return relative(root, point.file) === span.file && point.offset === span.start
  }
  const paths = proof.paths.flatMap(({ site, helpers, provider, guards, word, sourceSha256 }) => {
    if (
      !atOccurrence(provider.callback, providerRow.target) ||
      !atOccurrence(site, childRow.site) ||
      helpers.length !== 1 ||
      guards.length !== 1
    )
      return []
    const helper = subjects.helpers.find((location) => atOccurrence(helpers[0], location))
    if (
      !helper ||
      !rows.some(
        ({ relation, site, matched }) => relation === 'javascript' && matched && sameSpan(site, helper),
      )
    )
      return []
    return [{ site: childRow.site, helper, guard: guards[0].outcome, word, sourceSha256 }]
  })
  if (paths.length !== proof.paths.length)
    return { status: 'unknown', reason: 'independent-source-path-does-not-match-candidates' }
  return {
    status: 'conditional-source-candidate',
    paths,
    premises: ['exact-provider-admission', 'physical-provider-view', 'runtime-structured-work'],
    scopeLifetime: 'unknown',
  }
}

async function analyzeAgentControl(base, engineDir) {
  prepare(base, agentEntry, agentFiles)
  const subjects = agentSubjects(root)
  const { validated, evidence } = observeAgentControl()
  const staticEntryObservation = checkAgentEntry(runEntry(base, agentEntry))
  const rows = [
    {
      id: 'managed-acquire-driver',
      relation: 'resource-acquire',
      site: subjects.acquireSite,
      target: subjects.acquisitionBoundary,
    },
    {
      id: 'native-factory-call',
      relation: 'javascript',
      site: subjects.acquireCall,
      target: subjects.nativeFactory,
    },
    {
      id: 'native-release-call',
      relation: 'javascript',
      site: subjects.releaseCall,
      target: subjects.leaseClose,
    },
  ]
  const { program, source } = createAuthorProgram(agentEntry, agentApp)
  const a = await measure(() => analyzeEffectsSource(program, source))
  const handoff = a.result.obligations.find(({ check }) => check === 'native-file-handoff')
  assert.ok(handoff)
  assert.equal(
    source.getPositionOfLineAndCharacter(handoff.line - 1, handoff.column - 1),
    subjects.acquireSite.start,
  )
  const engine = jellyOptions(
    engineDir,
    base,
    agentEntry,
    rows.map(({ site }) => site),
  )
  const b = await measure(() => analyzeJelly(engine))
  const c = await measure(async () => {
    const model = inspectFrameworkModel(program)
    for (const file of agentFiles)
      assert.equal(model.sources[resolve(root, file)] ?? digest(file), evidence.sourceDigests[file])
    const { demands, resourcePairs, handoffs } = inspectNativeHandoffCoverage(program, model)
    const rebase = (span) => ({ ...span, file: resolve(base, relative(root, span.file)) })
    const rebaseDemand = ({ site, callers, relation, evidence }) => ({
      site: rebase(site),
      callers: callers.map(rebase),
      relation,
      evidence:
        evidence.kind === 'known'
          ? {
              kind: 'known',
              target: rebase(evidence.target),
              ...(evidence.lease && { lease: rebase(evidence.lease) }),
            }
          : evidence,
    })
    const graph = await analyzeJelly({
      ...engine,
      frameworkCalls: rebaseCalls(model, base),
      resourcePairs: resourcePairs.map(({ site, acquire, release, lease }) => ({
        site: rebase(site),
        acquire: rebase(acquire),
        release: rebase(release),
        ...(lease && { lease: rebase(lease) }),
      })),
    })
    return {
      model,
      graph,
      demands: demands.map(rebaseDemand),
      handoffs: handoffs.map((handoff) => ({ ...handoff, demands: handoff.demands.map(rebaseDemand) })),
    }
  })
  assert.deepEqual(b.result.engine, c.result.graph.engine)
  const projected = (span) => normalize(root, span)
  const boundaries = [
    ['resource-acquire', subjects.acquisitionBoundary],
    ['resource-release', subjects.releaseBoundary],
  ].map(([kind, entry]) => ({
    kind,
    site: subjects.acquireSite,
    entry,
    matched: c.result.model.boundaries.some(
      (boundary) =>
        boundary.kind === kind &&
        boundary.entry &&
        sameSpan(projected(boundary.site), subjects.acquireSite) &&
        sameSpan(projected(boundary.entry), entry),
    ),
  }))
  const raw = foldGraph(base, rows, b.result.raw)
  const augmented = foldGraph(base, rows, c.result.graph.augmented, c.result.graph.modeledCalls)
  assert.ok(augmented[0].matched && augmented[0].modeled, 'Managed acquisition targets its driver')
  assert.equal(raw[2].matched, false, 'Raw Jelly does not know the private lease receiver')
  assert.ok(augmented[2].matched, 'Paired release receives the exact authored close target')
  const transfers = c.result.graph.resourceTransfers.filter(({ site }) =>
    sameSpan(normalize(base, site), subjects.acquireSite),
  )
  assert.equal(transfers.length, 1)
  const [transfer] = transfers
  const projectedTransfer = {
    site: normalize(base, transfer.site),
    acquire: normalize(base, transfer.acquire),
    release: normalize(base, transfer.release),
    lease: transfer.lease && normalize(base, transfer.lease),
    status: transfer.status,
    values: transfer.values.map((span) => normalize(base, span)),
  }
  assert.deepEqual(projectedTransfer, {
    site: subjects.acquireSite,
    acquire: subjects.acquisitionBoundary,
    release: subjects.releaseBoundary,
    lease: subjects.lease,
    status: 'fulfilled-candidate',
    values: [subjects.lease],
  })
  const d = await measure(() => refineAgentHandoff(c.result, subjects, base))
  assert.equal(d.result.verdict, 'verified')
  assert.equal(d.result.coverage.status, 'covered')
  const sourceClaimCrossCheck = assertAgentFileSourceClaim(validated, a.result)
  return {
    inputDigests: {
      entry: digest(agentEntry),
      handoffAnalysis: digest('packages/eslint-plugin-cordis/lib/analyzer/native-file-handoff.js'),
      refinement: digest('packages/eslint-plugin-cordis/lib/analyzer/jelly-native-coverage.js'),
      coverageAudit: digest('packages/eslint-plugin-cordis/lib/analyzer/jelly-coverage.js'),
    },
    oracle: { ...evidence, staticEntryObservation, sourceClaimCrossCheck },
    A: {
      generalCallGraph: 'unavailable',
      nativeFileHandoff: { verdict: handoff.verdict, conditionalOn: handoff.conditionalOn },
      cost: a.cost,
    },
    B: {
      property: 'unknown',
      graph: raw,
      metrics: measures(raw),
      stats: b.result.diagnostics,
      cost: b.cost,
    },
    C: {
      property: 'unknown',
      graph: augmented,
      metrics: measures(augmented),
      boundaries,
      resourceTransfers: [projectedTransfer],
      stats: c.result.graph.diagnostics,
      cost: c.cost,
    },
    D: { ...d.result, cost: d.cost, controls: agentCandidateControls(c.result, subjects, base) },
  }
}

function refineAgentHandoff({ demands, handoffs, graph }, subjects, base) {
  const coverage = auditJellyCoverage(demands, graph)
  const refinements = refineNativeHandoffs(handoffs, coverage)
  assert.equal(refinements.length, 1, 'One authored handoff in the Agent fixture')
  const [result] = refinements
  const { source, verdict, slots, missing } = result
  const acquire = slots.find(({ kind }) => kind === 'acquire')
  assert.ok(acquire && sameSpan(normalize(base, acquire.demand.site), subjects.acquireSite))
  return {
    verdict,
    ...(missing && { missing }),
    coverage: { status: coverage.status, slots: slots.map(({ kind, status }) => ({ kind, status })) },
    conditionalOn: source.conditionalOn,
    assumptions: source.evidence?.assumptions,
    scopeLifetime: 'unknown',
    physicalClose: 'host-contract',
  }
}

function agentCandidateControls(candidate, subjects, base) {
  const { graph } = candidate
  const isSite = (actual, expected) => sameSpan(normalize(base, actual), expected)
  const holes = {
    acquire: {
      modeledCalls: graph.modeledCalls.filter(
        ({ kind, site }) => kind !== 'resource-acquire' || !isSite(site, subjects.acquireSite),
      ),
    },
    factory: {
      augmented: graph.augmented.filter(({ site }) => !isSite(site, subjects.acquireCall)),
    },
    'private-release': {
      resourceTransfers: graph.resourceTransfers.filter(
        ({ site }) => !isSite(site, subjects.acquireSite),
      ),
    },
    close: {
      augmented: graph.augmented.filter(({ site }) => !isSite(site, subjects.releaseCall)),
    },
  }
  return Object.entries(holes).map(([slot, delta]) => {
    const without = { ...graph, ...delta }
    const { verdict, missing } = refineAgentHandoff({ ...candidate, graph: without }, subjects, base)
    assert.equal(verdict, 'unknown', `Removing ${slot} must prevent certification`)
    assert.equal(missing, slot)
    return {
      removed: slot,
      verdict,
      closeStillMapped: without.augmented.some(
        ({ site, targets }) =>
          isSite(site, subjects.releaseCall) &&
          targets.some((target) => isSite(target, subjects.leaseClose)),
      ),
    }
  })
}

async function analyzeAgentHandoffFault(base, engineDir) {
  const oracleEntry = 'evaluation/jelly-lifecycle/agent-handoff-fault-entry.mjs'
  prepare(base, agentEntry, [...agentFiles, oracleEntry])
  const domain = resolve(base, agentDomain)
  const sourceText = readFileSync(domain, 'utf8')
  const anchor = "const file: FileHandle = await open(candidate, 'r')"
  const start = sourceText.indexOf(anchor) + anchor.length
  const end = sourceText.indexOf('\n}\n\nexport async function executeTool', start)
  assert.equal(sourceText.indexOf(anchor), sourceText.lastIndexOf(anchor))
  assert.ok(start >= anchor.length && end > start)
  writeFileSync(
    domain,
    sourceText.slice(0, start) + "\n  throw 'post-open setup failed'" + sourceText.slice(end),
  )

  const { program, source } = createAuthorProgram(agentEntry, agentApp, base)
  const a = await measure(() => analyzeEffectsSource(program, source))
  const checks = a.result.obligations.filter(({ check }) => check === 'native-file-handoff')
  assert.equal(checks.length, 1)
  const model = inspectFrameworkModel(program)
  const { demands, handoffs, resourcePairs } = inspectNativeHandoffCoverage(program, model)
  const queries = [...new Map(demands.map(({ site }) => [JSON.stringify(site), site])).values()]
  const engine = jellyOptions(engineDir, base, agentEntry, queries)
  const b = await measure(() => analyzeJelly(engine))
  const c = await measure(() =>
    analyzeJelly({ ...engine, frameworkCalls: rebaseCalls(model, base, base), resourcePairs }),
  )
  assert.deepEqual(b.result.engine, c.result.engine)
  const d = await measure(() => refineNativeHandoffs(handoffs, auditJellyCoverage(demands, c.result)))
  assert.equal(d.result.length, 1)
  assert.equal(checks[0].verdict, 'refuted')
  assert.equal(d.result[0].verdict, 'refuted')
  const { source: handoff, slots } = d.result[0]
  assert.equal(handoff.evidence.disposition, 'abandoned-before-transfer')
  const evidence = {
    conditionalOn: handoff.conditionalOn,
    assumptions: handoff.evidence.assumptions,
    throw: {
      file: relative(base, handoff.evidence.thrown.file),
      line: handoff.evidence.thrown.line,
      column: handoff.evidence.thrown.column,
    },
  }
  return {
    inputDigests: {
      authored: digest(agentDomain),
      modified: digest(domain),
      oracle: digest(oracleEntry),
    },
    oracle: runEntry(base, oracleEntry),
    A: { verdict: checks[0].verdict, cost: a.cost },
    B: { verdict: 'unknown', cost: b.cost },
    C: { verdict: 'unknown', cost: c.cost },
    D: {
      verdict: d.result[0].verdict,
      evidence,
      slots: slots.map(({ kind, status }) => ({ kind, status })),
      cost: d.cost,
    },
  }
}

function runEntry(base, entry) {
  return JSON.parse(
    execFileSync(process.execPath, [resolve(base, entry)], { encoding: 'utf8', timeout: 30_000 }),
  )
}

function jellyOptions(engineDir, base, entry, queries) {
  return {
    engineDir: realpathSync(engineDir),
    baseDir: base,
    entries: [resolve(base, entry)],
    queries: queries.map((span) => ({
      ...span,
      file: resolve(base, span.file),
      sha256: digest(span.file),
    })),
  }
}

export async function runJellyProviderComparison(
  engineDir,
  { withAgent = false, withAgentFault = false } = {},
) {
  const subjects = providerSubjects(root)
  const rows = anchors(subjects)
  const runtime = runProviderOracle(root, subjects)
  const base = realpathSync(mkdtempSync(resolve(tmpdir(), 'cordis-jelly-lifecycle-')))
  try {
    prepare(base, providerEntry, [providerSource])
    const staticEntryObservations = checkProviderEntry(runEntry(base, providerEntry))
    const { program, source } = createAuthorProgram(providerEntry, providerSource)
    const a = await measure(() => baseline(program, source, subjects))
    const engine = jellyOptions(engineDir, base, providerEntry, [
      subjects.hostRegistration,
      subjects.implementation,
      ...rows.map(({ site }) => site),
    ])
    const b = await measure(() => analyzeJelly(engine))
    const c = await measure(async () => {
      const model = inspectFrameworkModel(program)
      assert.equal(model.sources[resolve(root, providerSource)], runtime.sourceSha256)
      const graph = await analyzeJelly({ ...engine, frameworkCalls: rebaseCalls(model, base) })
      return { model, graph }
    })
    assert.deepEqual(b.result.engine, c.result.graph.engine)
    const bRows = foldGraph(base, rows, b.result.raw)
    const cRows = foldGraph(base, rows, c.result.graph.augmented, c.result.graph.modeledCalls)
    assert.ok(
      cRows
        .filter(({ relation }) => relation !== 'javascript')
        .every(({ matched, modeled }) => matched && modeled),
      'Every observed provider fixture delivery has a matching framework candidate',
    )
    const d = await measure(() => refine(program, source, subjects, cRows))
    return {
      schema: 1,
      application: 'loopback HTTP with a hot-replaced SQLite provider',
      node: process.version,
      typescript: ts.version,
      jelly: b.result.engine,
      inputDigests: {
        entry: digest(providerEntry),
        provider: runtime.sourceSha256,
        runtime: runtime.runtimeSha256,
        ordinarySourceAnalyzer: digest('packages/eslint-plugin-cordis/lib/analyzer/effects-source.js'),
        frameworkModel: digest('packages/eslint-plugin-cordis/lib/analyzer/framework-model.js'),
        propertyRefinement: digest(
          'packages/eslint-plugin-cordis/lib/analyzer/effects-async-lowering.js',
        ),
      },
      oracle: { ...runtime, staticEntryObservations },
      A: { ...a.result, cost: a.cost },
      B: {
        property: 'unknown',
        stats: b.result.diagnostics,
        graph: bRows,
        metrics: measures(bRows),
        cost: b.cost,
        registrationControls: foldGraph(
          base,
          [
            {
              id: 'authored-registration',
              relation: 'registration',
              site: subjects.hostRegistration,
              target: subjects.routeHandler,
            },
            {
              id: 'authored-implementation',
              relation: 'registration',
              site: subjects.implementation,
              target: subjects.providerHandler,
            },
          ],
          b.result.raw,
        ),
      },
      C: {
        property: 'unknown',
        stats: c.result.graph.diagnostics,
        graph: cRows,
        metrics: measures(cRows),
        cost: c.cost,
        unresolved: c.result.graph.unresolved.map(({ site, reason }) => ({
          site: normalize(base, site),
          reason,
        })),
      },
      D: { ...d.result, cost: d.cost },
      ...(withAgent && { agent: await analyzeAgentControl(base, engineDir) }),
      ...(withAgentFault && {
        agentHandoffFault: await analyzeAgentHandoffFault(resolve(base, 'fault'), engineDir),
      }),
    }
  } finally {
    rmSync(base, { recursive: true, force: true })
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const { values } = parseArgs({
    options: {
      jelly: { type: 'string' },
      output: { type: 'string' },
      'with-agent': { type: 'boolean' },
      'with-agent-fault': { type: 'boolean' },
    },
  })
  if (!values.jelly) throw new TypeError('Supply --jelly <checkout> for the pinned Jelly engine.')
  const report = await runJellyProviderComparison(values.jelly, {
    withAgent: values['with-agent'],
    withAgentFault: values['with-agent-fault'],
  })
  const encoded = JSON.stringify(report, null, 2) + '\n'
  if (values.output) writeFileSync(values.output, encoded)
  else process.stdout.write(encoded)
}
