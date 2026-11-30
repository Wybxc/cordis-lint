import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { copyFileSync, mkdtempSync, readFileSync, realpathSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { dirname, join, resolve } from 'node:path'
import { parseArgs } from 'node:util'
import { fileURLToPath, pathToFileURL } from 'node:url'
import ts from 'typescript'
import {
  auditJellyCoverageFacts,
  inspectFrameworkModel,
  inspectNativeHandoffCoverage,
  inspectPublicationCoverage,
  projectJellyCoverage,
  refineNativeHandoffs,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import { inspectMulticastCoverage } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-multicast-coverage.js'
import { inspectReactionCoverage } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-reaction-coverage.js'
import { inspectStartupCoverage } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-startup-coverage.js'
import { inspectTimerCoverage } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-timer-coverage.js'
import { agentSubjects } from '../../evaluation/jelly-lifecycle/agent-control.mjs'
import { processDriverCoverageInputs } from '../../evaluation/jelly-lifecycle/process-driver-compare.mjs'
import {
  providerEntry,
  providerSource,
  providerSubjects,
} from '../../evaluation/jelly-lifecycle/provider-oracle.mjs'

const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))

function run(command, args, cwd) {
  return execFileSync(command, args, {
    cwd,
    encoding: 'utf8',
    stdio: ['ignore', 'pipe', 'pipe'],
  }).trim()
}

function buildReference(scratch) {
  const proofs = [
    'AffineEffectSummary.v',
    'AffineOpaqueBusiness.v',
    'JellyCoverageCertificate.v',
    'JellyHandoffDecision.v',
    'JellyCoverageExtract.v',
  ]
  for (const proof of proofs) {
    copyFileSync(join(root, 'verification', 'rocq', proof), join(scratch, proof))
    run('rocq', ['compile', proof], scratch)
  }
  run('rocq', ['check', '-silent', 'JellyHandoffDecision'], scratch)
  const driver = 'jelly-coverage-replay.ml'
  copyFileSync(join(root, 'verification', 'conformance', driver), join(scratch, driver))
  const executable = join(scratch, process.platform === 'win32' ? 'coverage.exe' : 'coverage')
  run(
    'ocamlc',
    ['-o', executable, 'jelly_coverage_reference.mli', 'jelly_coverage_reference.ml', driver],
    scratch,
  )
  return executable
}

const spanIdentity = ({ file, start, end, sha256 }) => [file, start, end, sha256]
const targetKey = (span) => JSON.stringify(spanIdentity(span))
const slotKey = ({ site, callers, relation }) =>
  JSON.stringify([spanIdentity(site), callers.map(spanIdentity), relation])

const csv = (rows) => [...rows].join(',') || '-'

function encodeCoverage(demands, proposed) {
  const slots = new Map()
  const targets = new Map()
  const allowed = new Map()
  const intern = (ids, key) => {
    if (!ids.has(key)) ids.set(key, ids.size)
    return ids.get(key)
  }
  function encode(fact, isDemand) {
    const slot = intern(slots, slotKey(fact))
    if (isDemand && !allowed.has(slot)) allowed.set(slot, new Set())
    const { evidence } = fact
    if (evidence.kind === 'open') return slot + ':o'
    const target = intern(
      targets,
      JSON.stringify([
        spanIdentity(evidence.target),
        evidence.lease && spanIdentity(evidence.lease),
        evidence.member,
        evidence.timer && [evidence.timer.kind, evidence.timer.ref],
      ]),
    )
    if (isDemand) allowed.get(slot).add(target)
    return slot + ':' + target
  }

  const grounds = demands.map((demand) => encode(demand, true))
  const proposal = proposed.map((fact) => encode(fact, false))
  return { grounds, proposal, allowed }
}

function compareCoverage(
  executable,
  { name, demands, proposed, expected, diagnostic, incomplete = false },
) {
  const { grounds, proposal, allowed } = encodeCoverage(demands, proposed)
  const native = [...allowed].map(([slot, proved]) =>
    run(executable, [
      'coverage',
      String(!incomplete),
      csv(grounds),
      csv(proposal),
      String(slot),
      csv(proved),
    ]),
  )
  const reference = native.length && native.every((row) => row === 'Certified') ? 'covered' : 'unknown'
  const typescript = auditJellyCoverageFacts(demands, proposed, incomplete).status
  assert.equal(reference, expected, name + ' Rocq')
  assert.equal(typescript, expected, name + ' TypeScript')
  if (diagnostic)
    assert.ok(
      native.some((row) => diagnostic.test(row)),
      name + ' diagnostic',
    )
  return { name, status: typescript, native }
}

function compareHandoff(executable, { name, source, demands, proposed, incomplete = false, expected }) {
  const { grounds, proposal } = encodeCoverage(demands, proposed)
  const authenticated = ({ file, start, end, sha256 }) =>
    Number.isSafeInteger(start) &&
    Number.isSafeInteger(end) &&
    start >= 0 &&
    end > start &&
    createHash('sha256').update(readFileSync(file)).digest('hex') === sha256
  // Authenticate each demand independently of the TypeScript audit rows.
  // The extracted decision covers exact facts within an authenticated role.
  const roles = ['resource-acquire', 'javascript', 'private-release', 'javascript']
  const seen = new Set()
  const rows = roles.map((role, index) => {
    const demand = demands[index]
    if (!demand) return 'false/-'
    const key = slotKey(demand)
    const duplicate = seen.has(key)
    seen.add(key)
    if (demand.evidence.kind !== 'known') return 'false/-'
    const { target, lease } = demand.evidence
    const spans = [demand.site, ...demand.callers, target, ...(lease ? [lease] : [])]
    const slotGrounds = new Set(grounds.filter((_, at) => slotKey(demands[at]) === key))
    const bound =
      !duplicate &&
      slotGrounds.size === 1 &&
      demand.relation === role &&
      (role !== 'private-release' || lease !== undefined) &&
      spans.every(authenticated)
    return String(bound) + '/' + grounds[index]
  })
  const sourceClass = !source
    ? '-'
    : source.verdict === 'refuted' && source.evidence.disposition === 'abandoned-before-transfer'
      ? 'refused'
      : source.verdict === 'verified' && source.evidence.disposition === 'protected-transfer'
        ? 'protected'
        : 'unresolved'
  const native = run(executable, ['handoff', sourceClass, String(!incomplete), ...rows, csv(proposal)])
  const audit = auditJellyCoverageFacts(demands, proposed, incomplete)
  const [decision] = refineNativeHandoffs(source ? [{ source, demands }] : [], audit)
  const status = decision
    ? decision.verdict === 'unknown'
      ? 'unknown ' + decision.missing
      : decision.verdict
    : 'unknown source'
  assert.equal(native, expected, name + ' Rocq')
  assert.equal(status, expected, name + ' TypeScript')
  return { name, status, native }
}

function authoredAgentHandoff() {
  const config = join(root, 'examples/agent-harness/tsconfig.json')
  const loaded = ts.readConfigFile(config, ts.sys.readFile)
  assert.equal(loaded.error, undefined)
  const parsed = ts.parseJsonConfigFileContent(
    loaded.config,
    ts.sys,
    dirname(config),
    undefined,
    config,
  )
  assert.deepEqual(parsed.errors, [])
  const program = ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
  })
  const model = inspectFrameworkModel(program)
  const { handoffs } = inspectNativeHandoffCoverage(program, model)
  assert.equal(handoffs.length, 1, 'Expected one authored Agent file handoff')
  return handoffs[0]
}

function fixtures(capture) {
  // Authored spans come from the TypeScript AST, including two caller paths
  // that arrive at the same withScope expression and child definition.
  const provider = providerSubjects(root)
  const agent = agentSubjects(root)
  const hashes = new Map()
  if (capture) {
    assert.equal(capture.schema, 1, 'Use a compare.mjs capture with --with-agent.')
    assert.equal(capture.C?.stats?.incomplete, false, 'The Provider graph is incomplete.')
    assert.equal(capture.agent?.C?.stats?.incomplete, false, 'The Agent graph is incomplete.')
  }
  const captureHashes = capture
    ? new Map([
        [providerSource, capture.inputDigests.provider],
        [providerEntry, capture.inputDigests.entry],
        ...Object.entries(capture.agent.oracle.sourceDigests),
      ])
    : undefined
  if (captureHashes) {
    for (const { file } of [
      provider.fork,
      provider.hostRoute,
      agent.acquireCall,
      agent.nativeFactory,
    ]) {
      assert.match(captureHashes.get(file) ?? '', /^[a-f0-9]{64}$/, 'Missing capture hash for ' + file)
    }
  }
  function authentic(span) {
    const file = realpathSync(resolve(root, span.file))
    if (!hashes.has(file)) {
      const bytes = readFileSync(file)
      const digest = createHash('sha256').update(bytes).digest('hex')
      hashes.set(file, digest)
      if (captureHashes?.has(span.file)) {
        assert.equal(digest, captureHashes.get(span.file), 'Capture source changed for ' + span.file)
      }
    }
    return { ...span, file, sha256: hashes.get(file) }
  }
  const known = (relation, site, callers, target, lease) => ({
    relation,
    site: authentic(site),
    callers: callers.map(authentic),
    evidence: { kind: 'known', target: authentic(target), ...(lease && { lease: authentic(lease) }) },
  })

  const [heldHelper, freshHelper] = provider.helpers
  const providerDemands = [
    known('javascript', heldHelper, [], provider.relay),
    known('javascript', freshHelper, [], provider.relay),
    known('with-scope', provider.fork, [heldHelper], provider.child),
    known('with-scope', provider.fork, [freshHelper], provider.child),
  ]
  const factory = known('javascript', agent.acquireCall, [], agent.nativeFactory)
  // This selected profile leaves the native close receiver Open. The
  // existence of a separate inspected native-handoff profile changes no row.
  const release = {
    relation: 'javascript',
    site: authentic(agent.releaseCall),
    callers: [],
    evidence: { kind: 'open', reason: 'The native close receiver is opaque in this profile.' },
  }
  const agentDemands = [factory, release]
  const graph = (demands, rows) => {
    if (rows) {
      return {
        augmented: rows.map(({ site, mapping, targets }) => ({
          site: authentic(site),
          status: mapping,
          targets: targets.map(authentic),
        })),
        modeledCalls: rows
          .filter(({ modeled }) => modeled)
          .map(({ relation, site, target }) => ({
            kind: relation,
            site: authentic(site),
            entry: authentic(target),
          })),
      }
    }
    const augmented = new Map()
    const modeledCalls = []
    for (const { site, relation, evidence } of demands) {
      if (evidence.kind === 'open') continue
      augmented.set(targetKey(site), { site, status: 'mapped', targets: [evidence.target] })
      if (
        relation !== 'javascript' &&
        !modeledCalls.some(({ site: modeled }) => targetKey(modeled) === targetKey(site))
      ) {
        modeledCalls.push({ kind: relation, site, entry: evidence.target })
      }
    }
    return { augmented: [...augmented.values()], modeledCalls }
  }
  const providerGraph = graph(providerDemands, capture?.C.graph)
  const providerProposal = projectJellyCoverage(providerDemands, providerGraph)
  const agentProposal = projectJellyCoverage(agentDemands, graph(agentDemands, capture?.agent.C.graph))

  const privateRelease = known(
    'private-release',
    agent.acquireSite,
    [agent.acquisitionBoundary],
    agent.releaseBoundary,
    agent.lease,
  )
  const close = known('javascript', agent.releaseCall, [agent.acquireSite], agent.leaseClose)
  const managedAcquire = known('resource-acquire', agent.acquireSite, [], agent.acquisitionBoundary)
  const scopedFactory = known('javascript', agent.acquireCall, [agent.acquireSite], agent.nativeFactory)
  const pairedDemands = [managedAcquire, scopedFactory, privateRelease, close]
  const authored = authoredAgentHandoff()
  assert.equal(authored.source.verdict, 'verified')
  assert.equal(authored.source.conditionalOn, 'native-file-opened')
  assert.deepEqual(authored.demands, pairedDemands)
  const sources = graph([managedAcquire, scopedFactory, close], capture?.agent.C.graph)
  const transferRows = capture
    ? capture.agent.C.resourceTransfers
    : [
        {
          site: agent.acquireSite,
          acquire: agent.acquisitionBoundary,
          release: agent.releaseBoundary,
          lease: agent.lease,
          status: 'fulfilled-candidate',
          values: [agent.lease],
        },
      ]
  assert.ok(Array.isArray(transferRows), 'Regenerate the capture with the private release graph.')
  const resourceTransfers = transferRows.map(({ site, acquire, release, lease, ...row }) => ({
    ...row,
    site: authentic(site),
    acquire: authentic(acquire),
    release: authentic(release),
    ...(lease && { lease: authentic(lease) }),
    values: row.values.map(authentic),
  }))
  const pairedGraph = { ...sources, resourceTransfers }
  const pairedProposal = projectJellyCoverage(pairedDemands, pairedGraph)
  const substitute = authentic(agent.leaseClose)
  const heldFork = providerDemands[2]
  const coverageCases = [
    {
      name: 'provider exact',
      demands: providerDemands,
      proposed: providerProposal,
      expected: 'covered',
    },
    {
      name: 'incomplete engine with all exact provider facts',
      demands: providerDemands,
      proposed: providerProposal,
      incomplete: true,
      expected: 'unknown',
      diagnostic: /^IncompleteEngine$/,
    },
    {
      name: 'provider same-span fork missing in one caller context',
      demands: providerDemands,
      proposed: providerProposal.filter((fact) => slotKey(fact) !== slotKey(heldFork)),
      expected: 'unknown',
      diagnostic: /^MissingFact 2 \d+$/,
    },
    {
      name: 'provider raw graph without typed delivery',
      demands: providerDemands,
      proposed: projectJellyCoverage(providerDemands, {
        ...providerGraph,
        modeledCalls: providerGraph.modeledCalls.filter(({ kind }) => kind !== 'with-scope'),
      }),
      expected: 'unknown',
      diagnostic: /^MissingFact 2 \d+$/,
    },
    {
      name: 'provider body substituted as extra child target',
      demands: providerDemands,
      proposed: [
        ...providerProposal,
        { ...heldFork, evidence: { kind: 'known', target: authentic(provider.providerHandler) } },
      ],
      expected: 'unknown',
      diagnostic: /^UnprovedTarget \d+$/,
    },
    { name: 'agent file factory', demands: [factory], proposed: agentProposal, expected: 'covered' },
    {
      name: 'agent exact private allocation and release',
      demands: pairedDemands,
      proposed: pairedProposal,
      expected: 'covered',
    },
    {
      name: 'agent close edge without private fulfillment',
      demands: pairedDemands,
      proposed: projectJellyCoverage(pairedDemands, { ...pairedGraph, resourceTransfers: [] }),
      expected: 'unknown',
      diagnostic: /^MissingFact 2 \d+$/,
    },
    {
      name: 'agent same release callback with a substituted allocation',
      demands: pairedDemands,
      proposed: projectJellyCoverage(pairedDemands, {
        ...pairedGraph,
        resourceTransfers: resourceTransfers.map((row) => ({
          ...row,
          lease: substitute,
          values: [substitute],
        })),
      }),
      expected: 'unknown',
      diagnostic: /^MissingFact 2 \d+$/,
    },
    {
      name: 'agent release candidate with no value',
      demands: pairedDemands,
      proposed: projectJellyCoverage(pairedDemands, {
        ...pairedGraph,
        resourceTransfers: resourceTransfers.map((row) => ({ ...row, values: [] })),
      }),
      expected: 'unknown',
      diagnostic: /^MissingFact 2 \d+$/,
    },
    {
      name: 'agent retained Open release',
      demands: agentDemands,
      proposed: agentProposal,
      expected: 'unknown',
      diagnostic: /^OpenSite$/,
    },
    {
      name: 'agent omitted Open release',
      demands: agentDemands,
      proposed: agentProposal.filter(({ evidence }) => evidence.kind !== 'open'),
      expected: 'unknown',
      diagnostic: /^MissingFact 1 Open$/,
    },
  ]
  const { source } = authored
  const missingLease = {
    ...privateRelease,
    evidence: { kind: 'known', target: privateRelease.evidence.target },
  }
  const handoffCases = [
    { name: 'handoff Agent source and four exact slots', expected: 'verified' },
    ...['acquire', 'factory', 'private-release', 'close'].map((slot, index) => ({
      name: 'handoff Agent missing ' + slot,
      proposed: pairedProposal.filter((fact) => slotKey(fact) !== slotKey(pairedDemands[index])),
      expected: 'unknown ' + slot,
    })),
    {
      name: 'handoff incomplete engine cannot corroborate the Agent source',
      incomplete: true,
      expected: 'unknown acquire',
    },
    {
      name: 'handoff Agent extra close target is not an inverse proof',
      proposed: [
        ...pairedProposal,
        { ...close, evidence: { kind: 'known', target: authentic(agent.nativeFactory) } },
      ],
      expected: 'unknown close',
    },
    {
      name: 'handoff swapped acquisition and factory roles despite exact facts',
      demands: [scopedFactory, managedAcquire, privateRelease, close],
      expected: 'unknown acquire',
    },
    {
      name: 'handoff duplicate factory slot cannot fill close',
      demands: [managedAcquire, scopedFactory, privateRelease, scopedFactory],
      expected: 'unknown close',
    },
    {
      name: 'handoff matching private release without the lease identity',
      demands: [managedAcquire, scopedFactory, missingLease, close],
      proposed: pairedProposal.map((fact) =>
        slotKey(fact) === slotKey(privateRelease) ? missingLease : fact,
      ),
      expected: 'unknown private-release',
    },
    {
      name: 'handoff refuted status alone cannot supply the authored refusal witness',
      source: { ...source, verdict: 'refuted' },
      expected: 'unknown source',
    },
    {
      name: 'handoff source unresolved despite exact coverage',
      source: { ...source, verdict: 'unknown', evidence: { disposition: 'unresolved' } },
      expected: 'unknown source',
    },
    {
      name: 'handoff missing source despite exact coverage',
      source: undefined,
      expected: 'unknown source',
    },
    {
      name: 'handoff authored refusal remains despite absent candidate facts',
      source: { ...source, verdict: 'refuted', evidence: { disposition: 'abandoned-before-transfer' } },
      proposed: [],
      incomplete: true,
      expected: 'refuted',
    },
  ].map((control) => ({ source, demands: pairedDemands, proposed: pairedProposal, ...control }))
  return { coverageCases, handoffCases }
}

const dshFixture = 'examples/dsh-free-search-settings/fixture/'

function dshProgram(files) {
  const parsed = ts.parseJsonConfigFileContent(
    {
      extends: './tsconfig.base.json',
      compilerOptions: {
        allowJs: true,
        checkJs: false,
        noEmit: true,
        types: ['node'],
        typeRoots: [join(root, 'node_modules/@types')],
        allowImportingTsExtensions: true,
      },
      files,
    },
    ts.sys,
    root,
  )
  assert.deepEqual(parsed.errors, [])
  const program = ts.createProgram(parsed.fileNames, parsed.options)
  assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
  return program
}

function publicationFixtures(capture) {
  assert.equal(capture.kind, 'jelly-candidates', 'Use a candidates --publications JSON capture.')
  assert.equal(
    capture.engine?.diagnostics?.incomplete,
    false,
    'The DSH candidate engine is incomplete.',
  )
  const authored = dshFixture + 'managed-tools.ts'
  const program = dshProgram([dshFixture + 'coupled.mjs', authored])
  const { demands, publications } = inspectPublicationCoverage(program)
  assert.equal(publications.length, 1, 'Expected one authored Free Search publication lease.')
  assert.deepEqual(
    demands.map(({ relation }) => relation),
    ['derivation-build', 'publication-scope', ...Array(3).fill('publication-operation')],
  )
  assert.deepEqual(
    demands.slice(2).map(({ evidence }) => evidence.member),
    ['schema', 'query', 'schema'],
  )

  // Use fresh source grounds. The captured coverage and publication verdict are
  // observational output and play no role in this comparison.
  const authoredFile = realpathSync(join(root, authored))
  const bytes = readFileSync(authoredFile)
  const digest = createHash('sha256').update(bytes).digest('hex')
  const sourceLength = bytes.toString('utf8').length
  const matched = Object.keys(capture.model.sources).filter((file) =>
    file.replaceAll('\\', '/').endsWith('/' + authored),
  )
  assert.equal(matched.length, 1, 'Expected one captured authored source identity.')
  const [capturedFile] = matched
  assert.equal(capture.model.sources[capturedFile], digest, 'The captured publication source differs.')
  const authenticate = (span) => {
    if (span.file !== capturedFile) return span
    assert.equal(span.sha256, digest, 'The captured publication span has a stale hash.')
    assert.ok(
      Number.isSafeInteger(span.start) &&
        Number.isSafeInteger(span.end) &&
        0 <= span.start &&
        span.start < span.end &&
        span.end <= sourceLength,
      'The captured publication span is outside the authored source.',
    )
    return { ...span, file: authoredFile }
  }
  const engine = {
    ...capture.engine,
    augmented: capture.engine.augmented.map((row) => ({
      ...row,
      site: authenticate(row.site),
      targets: row.targets.map(authenticate),
    })),
    modeledCalls: capture.engine.modeledCalls.map((row) => ({
      ...row,
      site: authenticate(row.site),
      entry: authenticate(row.entry),
      ...(row.publicationSite && { publicationSite: authenticate(row.publicationSite) }),
      ...(row.producerSite && { producerSite: authenticate(row.producerSite) }),
      ...(row.operationRecord && { operationRecord: authenticate(row.operationRecord) }),
    })),
    unresolved: capture.engine.unresolved.map((row) => ({ ...row, site: authenticate(row.site) })),
  }
  const last = demands.at(-1)
  const matching = engine.modeledCalls.filter(
    (row) => row.kind === 'publication-operation' && targetKey(row.site) === targetKey(last.site),
  )
  assert.equal(matching.length, 1, 'Expected one typed delivery at the second schema occurrence.')
  const [exact] = matching
  const cases = [
    { name: 'DSH captured publication exact five slots', graph: engine, expected: 'covered' },
    ...[
      ['missing the second schema delivery', undefined],
      ['same target and record with a different member', { ...exact, member: 'query' }],
      ['same target and member from a different record', { ...exact, operationRecord: exact.entry }],
      [
        'same target in a different publication route',
        { ...exact, publicationSite: exact.producerSite },
      ],
      ['same target in a different producer route', { ...exact, producerSite: exact.publicationSite }],
    ].map(([name, replacement]) => ({
      name: 'DSH captured publication ' + name,
      graph: {
        ...engine,
        modeledCalls: engine.modeledCalls.flatMap((row) =>
          row !== exact ? [row] : replacement ? [replacement] : [],
        ),
      },
      expected: 'unknown',
      diagnostic: /^MissingFact 4 [0-9]+$/,
    })),
  ]
  return cases.map(({ graph, ...control }) => ({
    ...control,
    demands,
    proposed: projectJellyCoverage(demands, graph),
  }))
}

function rebaseCandidateCalls(engine, authenticate) {
  return {
    ...engine,
    augmented: engine.augmented.map((row) => ({
      ...row,
      site: authenticate(row.site),
      targets: row.targets.map(authenticate),
    })),
    modeledCalls: engine.modeledCalls.map((row) => ({
      ...row,
      site: authenticate(row.site),
      entry: authenticate(row.entry),
    })),
  }
}

function reactionFixtures(capture) {
  assert.equal(capture.kind, 'jelly-candidates', 'Use a candidates --reactions JSON capture.')
  assert.equal(
    capture.engine?.diagnostics?.incomplete,
    false,
    'The DSH candidate engine is incomplete.',
  )
  const authored = dshFixture + 'scoped-reactions.mjs'
  const { reactions } = inspectReactionCoverage(dshProgram([authored]))
  const supported = reactions.filter(({ authority }) => authority !== undefined)
  assert.equal(supported.length, 1, 'Expected one authored DSH attachment helper.')
  const [{ demands, flows }] = supported
  assert.equal(flows.length, 3, 'Expected three separately authored attachment contexts.')
  const roles = ['reaction-owner', 'reaction-subject', 'reaction-activation']
  assert.deepEqual(
    demands.map(({ relation }) => relation),
    [...roles, ...roles, ...roles],
  )
  assert.equal(new Set(demands.map(slotKey)).size, 9, 'Each of the nine role slots is distinct.')

  // Rebuild the authored slots locally. The reported coverage and verdict play
  // no role in the parity check.
  const localFile = realpathSync(join(root, authored))
  const source = readFileSync(localFile, 'utf8')
  const digest = createHash('sha256').update(source).digest('hex')
  const captured = capture.engine.reactionDeliveries.filter(({ site }) =>
    site.file.replaceAll('\\', '/').endsWith('/' + authored),
  )
  const files = new Set(captured.map(({ site }) => site.file))
  assert.equal(files.size, 1, 'Expected one captured DSH reaction file.')
  const [capturedFile] = files
  const authenticate = (span) => {
    assert.equal(span.file, capturedFile, 'A reaction span crossed the authored fixture.')
    assert.equal(span.sha256, digest, 'The captured reaction span has a stale hash.')
    assert.ok(
      Number.isSafeInteger(span.start) &&
        Number.isSafeInteger(span.end) &&
        0 <= span.start &&
        span.start < span.end &&
        span.end <= source.length,
      'The captured reaction span is outside the authored source.',
    )
    return { ...span, file: localFile }
  }
  function endpoint({ component, install, frames }) {
    return {
      component: authenticate(component),
      install: authenticate(install),
      frames: frames.map(({ site, entry }) => ({
        site: authenticate(site),
        entry: authenticate(entry),
      })),
    }
  }
  const deliveries = captured.map((row) => ({
    ...row,
    site: authenticate(row.site),
    entry: authenticate(row.entry),
    runtime: authenticate(row.runtime),
    declaration: authenticate(row.declaration),
    component: authenticate(row.component),
    caller: authenticate(row.caller),
    service: authenticate(row.service),
    ...(row.projection && { projection: authenticate(row.projection) }),
    owner: endpoint(row.owner),
    subject: endpoint(row.subject),
    ownerCandidates: row.ownerCandidates.map(authenticate),
    subjectCandidates: row.subjectCandidates.map(authenticate),
  }))
  assert.equal(deliveries.length, flows.length)
  const graph = rebaseCandidateCalls(capture.engine, (span) =>
    span.file === capturedFile ? authenticate(span) : span,
  )
  const first = flows[0]
  const matching = deliveries.filter(
    ({ site, caller }) =>
      targetKey(site) === targetKey(first.site) && targetKey(caller) === targetKey(first.caller),
  )
  assert.equal(matching.length, 1, 'Expected one typed delivery for the first helper context.')
  const [exact] = matching
  assert.ok(exact.subject.frames.length > 0, 'The subject endpoint is forwarded through helpers.')
  assert.ok(
    capture.engine.augmented.some(
      ({ site, targets }) =>
        site.file === capturedFile &&
        site.start === exact.site.start &&
        site.end === exact.site.end &&
        targets.some(
          (target) =>
            target.file === capturedFile && targetKey(authenticate(target)) === targetKey(exact.entry),
        ),
    ),
    'The augmented graph retains a code target at the attachment call.',
  )
  const [firstFrame, ...rest] = exact.subject.frames
  assert.notEqual(targetKey(exact.caller), targetKey(firstFrame.site))
  const variants = [
    ['missing the first contextual delivery', undefined, 0],
    ['missing the owner role', { ...exact, status: { ...exact.status, owner: 'open' } }, 0],
    ['owner and subject swapped', { ...exact, owner: exact.subject, subject: exact.owner }, 0],
    [
      'subject in a different helper context',
      {
        ...exact,
        subject: { ...exact.subject, frames: [{ ...firstFrame, site: exact.caller }, ...rest] },
      },
      1,
    ],
    ['wrong child activation target', { ...exact, entry: exact.owner.component }, 2],
    ['wrong subject service', { ...exact, service: exact.owner.component }, 2],
  ]
  const cases = [
    { name: 'DSH captured reaction exact nine slots', observations: deliveries, expected: 'covered' },
    ...variants.map(([name, replacement, slot]) => ({
      name: 'DSH captured reaction ' + name,
      observations: deliveries.flatMap((row) =>
        row !== exact ? [row] : replacement ? [replacement] : [],
      ),
      expected: 'unknown',
      diagnostic: new RegExp('^MissingFact ' + slot + ' [0-9]+$'),
    })),
  ]
  return cases.map(({ observations, ...testCase }) => ({
    ...testCase,
    demands,
    proposed: projectJellyCoverage(demands, { ...graph, reactionDeliveries: observations }),
  }))
}

const notebookSource = 'examples/lifecycle-effects/app.ts'

function checkedProgram(config) {
  const loaded = ts.readConfigFile(config, ts.sys.readFile)
  assert.equal(loaded.error, undefined)
  const parsed = ts.parseJsonConfigFileContent(
    loaded.config,
    ts.sys,
    dirname(config),
    undefined,
    config,
  )
  assert.deepEqual(parsed.errors, [])
  const program = ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
  })
  assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
  return program
}

function notebookProgram() {
  return checkedProgram(join(root, 'examples/lifecycle-effects/tsconfig.json'))
}

function authenticateNotebookDelivery(deliveries, role) {
  const localFile = realpathSync(join(root, notebookSource))
  const source = readFileSync(localFile, 'utf8')
  const digest = createHash('sha256').update(source).digest('hex')
  const captured = deliveries.filter(({ site }) =>
    site.file.replaceAll('\\', '/').endsWith('/' + notebookSource),
  )
  assert.equal(captured.length, 1, 'Expected one Notebook ' + role + ' candidate.')
  const [delivery] = captured
  const authenticate = (span) => {
    assert.equal(span.file, delivery.site.file, 'A captured span crossed the Notebook source.')
    assert.equal(span.sha256, digest, 'The captured span has a stale hash.')
    assert.ok(
      Number.isSafeInteger(span.start) &&
        Number.isSafeInteger(span.end) &&
        0 <= span.start &&
        span.start < span.end &&
        span.end <= source.length,
      'The captured span is outside the authored source.',
    )
    return { ...span, file: localFile }
  }

  return { delivery, authenticate }
}

function startupFixtures(capture) {
  assert.equal(capture.kind, 'jelly-candidates', 'Use a candidates --startups JSON capture.')
  assert.equal(capture.engine?.diagnostics?.incomplete, false, 'The Notebook engine is incomplete.')
  const { startups } = inspectStartupCoverage(notebookProgram())
  const supported = startups.filter(({ flow }) => flow !== undefined)
  assert.equal(supported.length, 1, 'Expected one authored Notebook startup task.')
  const [{ demands, flow }] = supported
  const roles = ['startup-task', 'startup-acquire', 'startup-release', 'startup-provision']
  assert.deepEqual(
    demands.map(({ relation }) => relation),
    roles,
  )
  assert.equal(new Set(demands.map(slotKey)).size, roles.length)

  // Rebuild the four demands before reading the captured candidate observations.
  const { delivery: captured, authenticate } = authenticateNotebookDelivery(
    capture.engine.startupDeliveries,
    'startup',
  )
  const { component, activation, site, entry, drivers, provisions, ...status } = captured
  const delivery = {
    ...status,
    component: authenticate(component),
    activation: authenticate(activation),
    site: authenticate(site),
    entry: authenticate(entry),
    drivers: drivers.map((row) => ({
      ...row,
      site: authenticate(row.site),
      acquire: authenticate(row.acquire),
      release: authenticate(row.release),
      lease: authenticate(row.lease),
      values: row.values.map(authenticate),
    })),
    provisions: provisions.map((row) => ({
      ...row,
      site: authenticate(row.site),
      service: authenticate(row.service),
    })),
  }
  assert.equal(
    targetKey(delivery.site),
    targetKey(flow.site),
    'Expected the exact Notebook start call.',
  )
  assert.equal(delivery.drivers.length, 1)
  assert.equal(delivery.provisions.length, 1)
  const [driver] = delivery.drivers
  const [provision] = delivery.provisions
  assert.notEqual(targetKey(driver.lease), targetKey(driver.acquire))
  const engine = {
    ...rebaseCandidateCalls(capture.engine, (span) =>
      span.file === captured.site.file ? authenticate(span) : span,
    ),
    startupDeliveries: [delivery],
  }
  for (const [kind, site, target] of [
    ['startup-task', flow.site, flow.entry],
    ['startup-acquire', flow.drivers[0].site, flow.drivers[0].acquire],
  ]) {
    assert.equal(
      engine.modeledCalls.filter(
        (row) =>
          row.kind === kind &&
          targetKey(row.site) === targetKey(site) &&
          targetKey(row.entry) === targetKey(target),
      ).length,
      1,
      'Expected one typed ' + kind + ' delivery.',
    )
    assert.ok(
      engine.augmented.some(
        (row) =>
          targetKey(row.site) === targetKey(site) &&
          row.targets.some((value) => targetKey(value) === targetKey(target)),
      ),
      'Expected the corresponding code target: ' + kind,
    )
  }

  const cases = [
    { name: 'Notebook captured startup exact four slots', graph: engine, expected: 'covered' },
    ...[
      [
        'missing typed task',
        { modeledCalls: engine.modeledCalls.filter(({ kind }) => kind !== roles[0]) },
        0,
      ],
      [
        'missing typed acquire',
        { modeledCalls: engine.modeledCalls.filter(({ kind }) => kind !== roles[1]) },
        1,
      ],
      [
        'same release target with a substituted lease and fulfillment',
        {
          startupDeliveries: [
            { ...delivery, drivers: [{ ...driver, lease: driver.acquire, values: [driver.acquire] }] },
          ],
        },
        2,
      ],
      [
        'release with no fulfilled value',
        { startupDeliveries: [{ ...delivery, drivers: [{ ...driver, values: [] }] }] },
        2,
      ],
      [
        'same provision site with a substituted service',
        {
          startupDeliveries: [
            { ...delivery, provisions: [{ ...provision, service: delivery.component }] },
          ],
        },
        3,
      ],
      [
        'same task in a different activation route',
        { startupDeliveries: [{ ...delivery, activation: delivery.component }] },
        0,
      ],
    ].map(([name, overlay, slot]) => ({
      name: 'Notebook captured startup ' + name,
      graph: { ...engine, ...overlay },
      expected: 'unknown',
      diagnostic: new RegExp('^MissingFact ' + slot + ' [0-9]+$'),
    })),
  ]
  return cases.map(({ graph, ...testCase }) => ({
    ...testCase,
    demands,
    proposed: projectJellyCoverage(demands, graph),
  }))
}

function timerFixtures(capture) {
  assert.equal(capture.kind, 'jelly-candidates', 'Use a candidates --timers JSON capture.')
  assert.equal(capture.engine?.diagnostics?.incomplete, false, 'The Notebook engine is incomplete.')
  const { timers } = inspectTimerCoverage(notebookProgram())
  const supported = timers.filter(({ flow }) => flow !== undefined)
  assert.equal(supported.length, 1, 'Expected one authored Notebook timer.')
  const [{ demands, flow }] = supported
  const roles = ['timer-task', 'timer-operation']
  assert.deepEqual(
    demands.map(({ relation }) => relation),
    roles,
  )
  assert.equal(new Set(demands.map(slotKey)).size, roles.length)
  assert.deepEqual(demands[0].evidence.timer, { kind: 'interval', ref: false })
  assert.equal(demands[1].evidence.member, 'generation')

  // Derive the grounds again from the current Notebook source. Authenticate
  // captured source coordinates before relocating them into this checkout.
  const { delivery: captured, authenticate } = authenticateNotebookDelivery(
    capture.engine.timerDeliveries,
    'timer',
  )
  const { component, activation, site, entry, delay, options, operations, signals, ...status } =
    captured
  const delivery = {
    ...status,
    component: authenticate(component),
    activation: authenticate(activation),
    site: authenticate(site),
    entry: authenticate(entry),
    delay: authenticate(delay),
    options: options && authenticate(options),
    operations: operations.map((operation) => ({
      ...operation,
      site: authenticate(operation.site),
      use: authenticate(operation.use),
      service: authenticate(operation.service),
      provision: authenticate(operation.provision),
      entry: authenticate(operation.entry),
    })),
    signals: signals.map(authenticate),
  }
  assert.equal(
    targetKey(delivery.site),
    targetKey(flow.site),
    'Expected the exact Notebook timer call.',
  )
  assert.equal(delivery.operations.length, 1)
  const [operation] = delivery.operations
  const engine = {
    ...rebaseCandidateCalls(capture.engine, (span) =>
      span.file === captured.site.file ? authenticate(span) : span,
    ),
    timerDeliveries: [delivery],
  }

  for (const { relation, site, evidence } of demands) {
    assert.equal(
      engine.modeledCalls.filter(
        (row) =>
          row.kind === relation &&
          targetKey(row.site) === targetKey(site) &&
          targetKey(row.entry) === targetKey(evidence.target),
      ).length,
      1,
      'Expected one typed ' + relation + ' delivery.',
    )
    assert.ok(
      engine.augmented.some(
        (row) =>
          targetKey(row.site) === targetKey(site) &&
          row.targets.some((target) => targetKey(target) === targetKey(evidence.target)),
      ),
      'Expected the corresponding code target: ' + relation,
    )
  }

  const cases = [
    { name: 'Notebook captured timer exact task and operation', graph: engine, expected: 'covered' },
    {
      name: 'Notebook captured timer known with unresolved competing delivery',
      graph: {
        ...engine,
        timerDeliveries: [
          delivery,
          { ...delivery, status: 'open', reason: 'The matching delivery was ambiguous.' },
        ],
      },
      expected: 'unknown',
    },
    ...[
      [
        'missing typed task despite the raw call edge',
        { modeledCalls: engine.modeledCalls.filter(({ kind }) => kind !== roles[0]) },
        0,
      ],
      [
        'missing typed operation despite the raw call edge',
        { modeledCalls: engine.modeledCalls.filter(({ kind }) => kind !== roles[1]) },
        1,
      ],
      [
        'substituted timer delay operand',
        { timerDeliveries: [{ ...delivery, delay: delivery.site }] },
        0,
      ],
      ['substituted timer mode', { timerDeliveries: [{ ...delivery, kind: 'timeout' }] }, 0],
      ['substituted timer ref flag', { timerDeliveries: [{ ...delivery, ref: true }] }, 0],
      [
        'substituted operation member',
        { timerDeliveries: [{ ...delivery, operations: [{ ...operation, member: 'list' }] }] },
        1,
      ],
      [
        'substituted operation provision',
        {
          timerDeliveries: [
            { ...delivery, operations: [{ ...operation, provision: operation.service }] },
          ],
        },
        1,
      ],
    ].map(([name, overlay, slot]) => ({
      name: 'Notebook captured timer ' + name,
      graph: { ...engine, ...overlay },
      expected: 'unknown',
      diagnostic: new RegExp('^MissingFact ' + slot + ' [0-9]+$'),
    })),
  ]
  return cases.map(({ graph, ...testCase }) => ({
    ...testCase,
    demands,
    proposed: projectJellyCoverage(demands, graph),
  }))
}

function multicastFixtures(capture) {
  assert.equal(capture.kind, 'jelly-candidates', 'Use a candidates --multicast JSON capture.')
  assert.equal(capture.engine?.diagnostics?.incomplete, false, 'The Notebook engine is incomplete.')
  const { multicasts } = inspectMulticastCoverage(notebookProgram())
  const [{ flow, demands }] = multicasts
  const registrationRole = 'multicast-registration'
  const dispatchRole = 'multicast-dispatch'
  assert.equal(multicasts.length, 1)
  assert.ok(flow)
  assert.deepEqual(
    demands.map(({ relation }) => relation),
    [registrationRole, dispatchRole, registrationRole, dispatchRole],
  )
  assert.equal(new Set(demands.map(slotKey)).size, demands.length)

  const { delivery: captured, authenticate } = authenticateNotebookDelivery(
    capture.engine.multicastDeliveries,
    'multicast',
  )
  assert.equal(capture.model.sources[captured.site.file], captured.site.sha256)
  const { member, ...providerSpans } = captured.provider
  const delivery = {
    ...captured,
    site: authenticate(captured.site),
    self: authenticate(captured.self),
    service: authenticate(captured.service),
    definition: captured.definition && authenticate(captured.definition),
    provider: {
      member,
      ...Object.fromEntries(
        Object.entries(providerSpans).map(([key, span]) => [key, authenticate(span)]),
      ),
    },
    registrations: captured.registrations.map((registration) => ({
      ...registration,
      component: authenticate(registration.component),
      activation: authenticate(registration.activation),
      site: authenticate(registration.site),
      use: authenticate(registration.use),
      entry: authenticate(registration.entry),
    })),
  }
  assert.equal(targetKey(delivery.site), targetKey(flow.site))
  assert.equal(delivery.provider.member, flow.provider.member)
  assert.equal(delivery.registrations.length, 2)
  const [first, second] = delivery.registrations
  const engine = {
    ...rebaseCandidateCalls(capture.engine, (span) =>
      span.file === captured.site.file ? authenticate(span) : span,
    ),
    multicastDeliveries: [delivery],
  }

  const isDispatch = (row) => row.kind === dispatchRole && targetKey(row.site) === targetKey(flow.site)
  const typedTo = (registration) => (row) =>
    isDispatch(row) && targetKey(row.entry) === targetKey(registration.entry)
  for (const registration of delivery.registrations) {
    assert.equal(engine.modeledCalls.filter(typedTo(registration)).length, 1)
    assert.ok(
      engine.augmented.some(
        (row) =>
          targetKey(row.site) === targetKey(flow.site) &&
          row.targets.some((target) => targetKey(target) === targetKey(registration.entry)),
      ),
    )
  }

  return [
    { name: 'exact provider and both listener routes', overlay: {}, expected: 'covered' },
    ...[
      [
        'only untyped call edges',
        {
          modeledCalls: engine.modeledCalls.filter((row) => !isDispatch(row)),
        },
        1,
      ],
      [
        'missing typed delivery for the second listener',
        {
          modeledCalls: engine.modeledCalls.filter((row) => !typedTo(second)(row)),
        },
        3,
      ],
      [
        'a different provider provision',
        {
          multicastDeliveries: [
            {
              ...delivery,
              provider: {
                ...delivery.provider,
                provision: delivery.provider.implementation,
              },
            },
          ],
        },
        0,
      ],
      [
        'the second listener uses a different capability acquisition',
        {
          multicastDeliveries: [{ ...delivery, registrations: [first, { ...second, use: first.use }] }],
        },
        2,
      ],
    ].map(([name, overlay, slot]) => ({
      name,
      overlay,
      expected: 'unknown',
      diagnostic: new RegExp('^MissingFact ' + slot + ' [0-9]+$'),
    })),
  ].map(({ name, overlay, ...testCase }) => ({
    ...testCase,
    name: 'Notebook captured multicast ' + name,
    demands,
    proposed: projectJellyCoverage(demands, { ...engine, ...overlay }),
  }))
}

function projectedMulticastFixtures(capture) {
  assert.equal(capture.kind, 'jelly-candidates', 'Use a candidates --multicast JSON capture.')
  const { incomplete, opaquePackages, stopped } = capture.engine.diagnostics
  if (incomplete)
    assert.ok(!stopped && opaquePackages?.length, 'Expected an explicit opaque package boundary.')
  const directory = 'examples/agent-harness/'
  const agent = directory + 'app.ts'
  const domain = directory + 'domain.ts'
  const program = checkedProgram(join(root, directory, 'tsconfig.json'))
  const authored = inspectMulticastCoverage(program, realpathSync(join(root, agent)))
  const sources = authored.multicasts.filter(({ flow }) => flow && 'publisher' in flow)
  assert.equal(sources.length, 1, 'Expected one projected Agent route.')
  const [{ flow, demands }] = sources
  const dispatchRole = 'multicast-dispatch'
  assert.deepEqual(
    demands.map(({ relation }) => relation),
    ['multicast-registration', dispatchRole],
  )

  const normalizePath = (file) => file.replaceAll('\\', '/')
  const candidates = capture.engine.multicastDeliveries.filter(
    ({ site, publisher }) => publisher && normalizePath(site.file).endsWith('/' + agent),
  )
  assert.equal(candidates.length, 1, 'Expected one projected Agent candidate.')
  const [captured] = candidates
  const prefix = normalizePath(captured.site.file).slice(0, -agent.length)
  const sourceFiles = new Map(
    [agent, domain].map((name) => {
      const file = realpathSync(join(root, name))
      const source = program.getSourceFile(file).text
      const digest = createHash('sha256').update(source).digest('hex')
      return [prefix + name, { file, length: source.length, digest }]
    }),
  )
  assert.equal(capture.model.sources[captured.site.file], sourceFiles.get(prefix + agent).digest)

  function authenticate(span) {
    const stamped = sourceFiles.get(normalizePath(span.file))
    assert.ok(stamped, 'A captured projected span is outside the Agent source closure.')
    assert.equal(span.sha256, stamped.digest, 'The captured projected span has a stale hash.')
    assert.ok(
      Number.isSafeInteger(span.start) &&
        Number.isSafeInteger(span.end) &&
        0 <= span.start &&
        span.start < span.end &&
        span.end <= stamped.length,
      'The captured projected span is outside the authored source.',
    )
    return { ...span, file: stamped.file }
  }

  function stampFields(row, fields) {
    return {
      ...row,
      ...Object.fromEntries(
        fields
          .filter((field) => row[field] !== undefined)
          .map((field) => [field, authenticate(row[field])]),
      ),
    }
  }

  const registrationFields = ['component', 'activation', 'site', 'entry', 'use', 'projection']
  const delivery = {
    ...stampFields(captured, ['site', 'service', 'definition']),
    registrations: captured.registrations.map((row) => stampFields(row, registrationFields)),
    publisher: {
      ...stampFields(captured.publisher, ['use', 'context', 'projection']),
      root: stampFields(captured.publisher.root, [...registrationFields, 'service', 'definition']),
      scopes: captured.publisher.scopes.map((row) => stampFields(row, ['site', 'entry'])),
      port: stampFields(captured.publisher.port, ['call', 'helper', 'methodCall']),
    },
  }
  const { publisher } = delivery
  const { port } = publisher
  assert.equal(port.call.file, flow.site.file)
  assert.equal(port.helper.file, realpathSync(join(root, domain)))
  assert.equal(port.methodCall.file, port.helper.file)
  assert.notEqual(targetKey(port.helper), targetKey(port.methodCall))
  assert.equal(publisher.scopes.length, 1)
  assert.equal(delivery.registrations.length, 1)
  const [listener] = delivery.registrations
  assert.ok(listener.projection)
  assert.notEqual(targetKey(listener.projection), targetKey(publisher.projection))

  const atDispatch = ({ site }) => targetKey(site) === targetKey(captured.site)
  const engine = {
    ...rebaseCandidateCalls(
      {
        ...capture.engine,
        augmented: capture.engine.augmented.filter(atDispatch),
        modeledCalls: capture.engine.modeledCalls.filter(
          (row) => row.kind === dispatchRole && atDispatch(row),
        ),
      },
      authenticate,
    ),
    multicastDeliveries: [delivery],
  }
  assert.equal(engine.augmented.length, 1)
  assert.equal(engine.modeledCalls.length, 1)
  assert.equal(targetKey(engine.modeledCalls[0].entry), targetKey(listener.entry))

  if (incomplete) {
    const proposed = projectJellyCoverage(demands, engine)
    assert.equal(auditJellyCoverageFacts(demands, proposed).status, 'covered')
    return [
      {
        name: 'Agent captured multicast exact facts with an opaque dependency',
        demands,
        proposed,
        incomplete,
        expected: 'unknown',
        diagnostic: /^IncompleteEngine$/,
      },
    ]
  }
  const route = (changes) => ({ multicastDeliveries: [{ ...delivery, ...changes }] })
  return [
    { name: 'exact projected publisher and imported helper', overlay: {}, expected: 'covered' },
    {
      name: 'raw call edge without a typed delivery',
      overlay: { modeledCalls: [] },
      expected: 'unknown',
      diagnostic: /^MissingFact 1 [0-9]+$/,
    },
    ...[
      [
        'swap publish and subscribe projections',
        route({
          publisher: { ...publisher, projection: listener.projection },
          registrations: [{ ...listener, projection: publisher.projection }],
        }),
      ],
      [
        'substitute a different CallScope site for the port call',
        route({ publisher: { ...publisher, port: { ...port, call: publisher.scopes[0].site } } }),
      ],
      [
        'substitute a different range in the imported helper',
        route({ publisher: { ...publisher, port: { ...port, helper: port.methodCall } } }),
      ],
      [
        'substitute a different range for the imported port invocation',
        route({ publisher: { ...publisher, port: { ...port, methodCall: port.helper } } }),
      ],
    ].map(([name, overlay]) => ({
      name,
      overlay,
      expected: 'unknown',
      diagnostic: /^MissingFact 0 [0-9]+$/,
    })),
  ].map(({ name, overlay, ...testCase }) => ({
    ...testCase,
    name: 'Agent captured multicast ' + name,
    demands,
    proposed: projectJellyCoverage(demands, { ...engine, ...overlay }),
  }))
}

function processFixtures(capture) {
  assert.equal(capture.kind, 'jelly-candidates', 'Use the process driver candidate capture.')
  const { demands } = processDriverCoverageInputs()
  const { engine } = capture
  assert.equal(engine.diagnostics.incomplete, false)
  const proposed = projectJellyCoverage(demands, engine)
  return [
    {
      name: 'managed process source and private lease coverage',
      demands,
      proposed,
      expected: 'covered',
    },
    {
      name: 'managed process capture with no private release evidence',
      demands,
      proposed: proposed.filter(({ relation }) => relation !== 'private-release'),
      expected: 'unknown',
    },
    {
      name: 'managed process capture from an incomplete engine',
      demands,
      proposed,
      incomplete: true,
      expected: 'unknown',
    },
  ]
}

/**
 * Compare finite ground audits and the source handoff decision using authored spans.
 * Build the packages first with pnpm build. No Rocq submodule is required.
 * With no capture, the graphs contain only the authored reference targets.
 * To use a measured candidate graph, regenerate it with
 * node evaluation/jelly-lifecycle/compare.mjs --jelly /path/to/pinned/jelly --with-agent > capture.json
 * and pass --capture capture.json to this command.
 * To audit the DSH publication slots, install its fixture by its lockfile
 * and pass --publication-capture with candidates --publications JSON.
 * Pass --reaction-capture with candidates --reactions JSON for the DSH attachment roles.
 * Pass --startup-capture with candidates --startups JSON for the Notebook startup roles.
 * Pass --timer-capture with candidates --timers JSON for the Notebook timer roles.
 * Pass --multicast-capture with candidates --multicast JSON for the Notebook listener routes.
 * Pass --projected-multicast-capture with Agent candidates --multicast JSON for the projected route.
 * Pass --process-capture with the managed-process comparator candidate output from this checkout.
 */
export function runJellyCoverageAudit({
  capture,
  publicationCapture,
  reactionCapture,
  startupCapture,
  timerCapture,
  multicastCapture,
  projectedMulticastCapture,
  processCapture,
} = {}) {
  const observed = capture === undefined ? undefined : JSON.parse(readFileSync(capture, 'utf8'))
  const { coverageCases, handoffCases } = fixtures(observed)
  const publications = publicationCapture
    ? publicationFixtures(JSON.parse(readFileSync(publicationCapture, 'utf8')))
    : []
  const reactions = reactionCapture
    ? reactionFixtures(JSON.parse(readFileSync(reactionCapture, 'utf8')))
    : []
  const startups = startupCapture
    ? startupFixtures(JSON.parse(readFileSync(startupCapture, 'utf8')))
    : []
  const timers = timerCapture ? timerFixtures(JSON.parse(readFileSync(timerCapture, 'utf8'))) : []
  const multicasts = multicastCapture
    ? multicastFixtures(JSON.parse(readFileSync(multicastCapture, 'utf8')))
    : []
  const projectedMulticasts = projectedMulticastCapture
    ? projectedMulticastFixtures(JSON.parse(readFileSync(projectedMulticastCapture, 'utf8')))
    : []
  const processes = processCapture
    ? processFixtures(JSON.parse(readFileSync(processCapture, 'utf8')))
    : []
  const scratch = mkdtempSync(join(tmpdir(), 'cordis-jelly-coverage-'))
  try {
    const executable = buildReference(scratch)
    return [
      ...coverageCases.map((testCase) => compareCoverage(executable, testCase)),
      ...handoffCases.map((testCase) => compareHandoff(executable, testCase)),
      ...publications.map((testCase) => compareCoverage(executable, testCase)),
      ...reactions.map((testCase) => compareCoverage(executable, testCase)),
      ...startups.map((testCase) => compareCoverage(executable, testCase)),
      ...timers.map((testCase) => compareCoverage(executable, testCase)),
      ...multicasts.map((testCase) => compareCoverage(executable, testCase)),
      ...projectedMulticasts.map((testCase) => compareCoverage(executable, testCase)),
      ...processes.map((testCase) => compareCoverage(executable, testCase)),
    ]
  } finally {
    rmSync(scratch, { recursive: true, force: true })
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  const { values } = parseArgs({
    options: {
      capture: { type: 'string' },
      'publication-capture': { type: 'string' },
      'reaction-capture': { type: 'string' },
      'startup-capture': { type: 'string' },
      'timer-capture': { type: 'string' },
      'multicast-capture': { type: 'string' },
      'projected-multicast-capture': { type: 'string' },
      'process-capture': { type: 'string' },
    },
  })
  for (const { name, status } of runJellyCoverageAudit({
    capture: values.capture,
    publicationCapture: values['publication-capture'],
    reactionCapture: values['reaction-capture'],
    startupCapture: values['startup-capture'],
    timerCapture: values['timer-capture'],
    multicastCapture: values['multicast-capture'],
    projectedMulticastCapture: values['projected-multicast-capture'],
    processCapture: values['process-capture'],
  }))
    console.log(status + ' · ' + name)
}
