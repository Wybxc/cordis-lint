import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { test } from 'node:test'
import { auditJellyCoverage } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-coverage.js'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'
import { inspectJellyProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-project.js'
import { reactionCallerPath } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-reaction-engine.js'
import { providerEntry, providerSource, providerSubjects } from './provider-oracle.mjs'

const engineDir = process.env.CORDIS_JELLY_ROOT
const source = `
const host = {}
function skippedKey() {}
function actualArgument() {}
function unopenedLease() {}
function child(scope) { return scope }
function provider(scope, callback) {
  const record = { fork: scope.withScope }
  const { fork } = record
  fork(child)
  callback()
}
function driver(signal) { return unopenedLease }
host.dispatch(skippedKey, actualArgument)
const resource = host.acquire('example', { acquire: driver, release() {} })
resource()
throw new Error('Static analysis must never run the source.')
`

test(
  'the installed Jelly solver propagates exact framework operands and scope callback candidates',
  {
    skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge',
  },
  async () => {
    const baseDir = await mkdtemp(join(tmpdir(), 'cordis-jelly-model-'))
    const file = join(baseDir, 'driver.mjs')
    await writeFile(file, source)
    function span(text) {
      const start = source.indexOf(text)
      assert.ok(start >= 0 && start === source.lastIndexOf(text))
      return { file, start, end: start + text.length }
    }
    const dispatch = span('host.dispatch(skippedKey, actualArgument)')
    const provider = span(
      source.slice(source.indexOf('function provider'), source.indexOf('\nfunction driver')),
    )
    const child = span('function child(scope) { return scope }')
    const fork = span('fork(child)')
    const argument = span('function actualArgument() {}')
    const invoke = span('  callback()'.trim())
    const acquire = span("host.acquire('example', { acquire: driver, release() {} })")
    const driver = span('function driver(signal) { return unopenedLease }')
    const resourceResult = span('resource()')
    try {
      const report = await analyzeJelly({
        engineDir,
        baseDir,
        entries: [file],
        queries: [dispatch, fork, invoke, acquire, resourceResult],
        frameworkCalls: [
          {
            kind: 'provider-operation',
            site: dispatch,
            entry: provider,
            argumentOffset: 1,
            scopeIndex: 0,
          },
          { kind: 'resource-acquire', site: acquire, entry: driver, argumentOffset: 2 },
        ],
      })
      assert.equal(report.diagnostics.errors, 0)
      assert.equal(report.diagnostics.incomplete, false)
      assert.deepEqual(report.unresolved, [])
      assert.ok(
        report.raw.every(({ status, targets }) => status === 'mapped' && targets.length === 0),
        JSON.stringify(report.raw),
      )
      assert.deepEqual(
        report.augmented.map(({ targets }) => targets.map(({ start, end }) => [start, end])),
        [provider, child, argument, driver].map(({ start, end }) => [[start, end]]).concat([[]]),
      )
      assert.ok(
        report.modeledCalls.some(
          ({ kind, site, entry }) =>
            kind === 'with-scope' && site.start === fork.start && entry.start === child.start,
        ),
      )
      await assert.rejects(
        analyzeJelly({
          engineDir,
          baseDir,
          entries: [file],
          queries: [{ ...dispatch, sha256: 'wrong' }],
        }),
        /Invalid Jelly source span/,
      )
    } finally {
      await rm(baseDir, { recursive: true, force: true })
    }
  },
)

test(
  'a named NodeNext project resolves the original ProviderScope fixture in the workspace',
  {
    skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge',
  },
  async () => {
    const baseDir = fileURLToPath(new URL('../../', import.meta.url))
    const directory = await mkdtemp(join(tmpdir(), 'cordis-jelly-project-'))
    const projectConfig = join(directory, 'provider-analysis.json')
    await writeFile(
      projectConfig,
      JSON.stringify({
        extends: resolve(baseDir, 'tsconfig.base.json'),
        files: [resolve(baseDir, providerSource)],
      }),
    )
    const { hostRoute, routeHandler, providerCall, providerHandler, fork, child, helpers } =
      providerSubjects(baseDir)
    try {
      const report = await analyzeJelly({
        engineDir,
        baseDir,
        projectConfig,
        entries: [providerEntry],
        queries: [hostRoute, providerCall, ...helpers, fork],
        frameworkCalls: [
          {
            kind: 'callback-dispatch',
            site: hostRoute,
            entry: routeHandler,
            argumentOffset: 1,
            scopeIndex: 1,
          },
          {
            kind: 'provider-operation',
            site: providerCall,
            entry: providerHandler,
            argumentOffset: 0,
            scopeIndex: 0,
          },
        ],
      })
      assert.equal(report.diagnostics.incomplete, false, JSON.stringify(report.diagnostics.issues))
      assert.deepEqual(report.unresolved, [])
      assert.deepEqual(
        report.raw.map(({ targets }) => targets.length),
        [0, 0, 1, 1, 1],
      )
      assert.deepEqual(
        report.augmented.map(({ targets }) => targets.length),
        [1, 1, 1, 1, 1],
      )
      assert.deepEqual(
        report.modeledCalls.map(({ kind, site, entry }) => [kind, site.start, entry.start]),
        [
          ['callback-dispatch', hostRoute.start, routeHandler.start],
          ['provider-operation', providerCall.start, providerHandler.start],
          ['with-scope', fork.start, child.start],
        ],
      )
    } finally {
      await rm(directory, { recursive: true, force: true })
    }
  },
)

test(
  'resource pairs send only fulfilled private leases to their exact release callback',
  { skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge' },
  async () => {
    const baseDir = await mkdtemp(join(tmpdir(), 'cordis-jelly-private-lease-'))
    const file = join(baseDir, 'driver.mjs')
    const nestedLease = '{ close() { return "nested" }, secret() { return "private" } }'
    const immediateLease = '{ close() { return "discarded" } }'
    const rows = [
      {
        id: 'nested',
        acquire: 'async acquire(signal) { return factory() }',
        release: 'release(rawNested) { return rawNested.close() }',
        close: 'rawNested.close()',
        target: 'close() { return "nested" }',
        lease: nestedLease,
        status: 'fulfilled-candidate',
      },
      {
        id: 'discarded',
        acquire: 'acquire(signal) { return ' + immediateLease + ' }',
        release: 'release(rawDiscarded) { return rawDiscarded.close() }',
        close: 'rawDiscarded.close()',
        target: 'close() { return "discarded" }',
        status: 'fulfilled-candidate',
      },
      {
        id: 'rejected',
        acquire: 'acquire(signal) { return Promise.reject({ close() { return "rejected" } }) }',
        release: 'release(rawRejected) { this.acquire(); return rawRejected.close() }',
        close: 'rawRejected.close()',
        status: 'no-fulfillment',
      },
      {
        id: 'thenable',
        acquire: 'acquire(signal) { return { then(done) { done(ignored) }, close() {} } }',
        release: 'release(rawThenable) { return rawThenable.close() }',
        close: 'rawThenable.close()',
        status: 'open',
      },
      {
        id: 'mixed',
        acquire:
          'acquire(signal) { if (unknownGuard) return { then(done) { done(ignored) } }; return { close() { return "partial" } } }',
        release: 'release(rawMixed) { return rawMixed.close() }',
        close: 'rawMixed.close()',
        target: 'close() { return "partial" }',
        status: 'open',
      },
      {
        id: 'swapped',
        acquire: 'acquire(signal) { return { close() { return "wrong" } } }',
        release: 'release(rawSwapped) { return rawSwapped.close() }',
        close: 'rawSwapped.close()',
        status: 'open',
      },
    ].map((row) => ({
      ...row,
      call: 'scope.acquire("' + row.id + '", { ' + row.acquire + ', ' + row.release + ' })',
    }))
    const program = [
      'const scope = {}',
      'const ignored = {}',
      'const unknownGuard = Math.random()',
      'async function factory() { return ' + nestedLease + ' }',
      'const publicFacade = ' + rows[0].call,
      'publicFacade.secret()',
      ...rows.slice(1).map(({ call }) => call),
      'const decoy = { release(unrelated) { return unrelated.close() } }',
    ].join('\n')
    await writeFile(file, program)
    function span(text) {
      const start = program.indexOf(text)
      assert.ok(start >= 0 && start === program.lastIndexOf(text), text)
      return { file, start, end: start + text.length }
    }
    try {
      const report = await analyzeJelly({
        engineDir,
        baseDir,
        entries: [file],
        queries: [
          ...rows.map(({ close }) => span(close)),
          span('publicFacade.secret()'),
          span('this.acquire()'),
          span(rows[0].call),
        ],
        frameworkCalls: rows.map(({ call, acquire }) => ({
          kind: 'resource-acquire',
          site: span(call),
          entry: span(acquire),
          argumentOffset: 2,
        })),
        resourcePairs: rows.map(({ id, call, acquire, release, lease }) => ({
          site: span(call),
          acquire: span(acquire),
          release: span(id === 'swapped' ? 'release(unrelated) { return unrelated.close() }' : release),
          ...(lease && { lease: span(lease) }),
        })),
      })
      assert.equal(report.diagnostics.incomplete, false, JSON.stringify(report.diagnostics.issues))
      assert.deepEqual(report.unresolved, [])
      assert.deepEqual(
        report.resourceTransfers.map(({ status, values }) => [status, values.length]),
        rows.map(({ status, target }) => [status, target ? 1 : 0]),
      )
      const targetsAt = ({ targets }) => targets.map(({ start, end }) => [start, end])
      // The base solver can infer the declaration's own receiver. A refused
      // acquisition supplies no additional receiver through private delivery.
      const rejectedReceiver = report.raw.at(-2)
      assert.equal(rejectedReceiver.site.start, span('this.acquire()').start)
      assert.deepEqual(report.augmented.map(targetsAt), [
        ...rows.map(({ target }) => (target ? [[span(target).start, span(target).end]] : [])),
        [],
        targetsAt(rejectedReceiver),
        [[span(rows[0].acquire).start, span(rows[0].acquire).end]],
      ])
      assert.ok(report.raw.every((entry) => entry === rejectedReceiver || entry.targets.length === 0))
      assert.ok(report.modeledCalls.every(({ kind }) => kind === 'resource-acquire'))
    } finally {
      await rm(baseDir, { recursive: true, force: true })
    }
  },
)

test(
  'strict direct-effects checking binds only the handoff reached from the selected entry',
  { skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge' },
  () => {
    const cwd = fileURLToPath(new URL('../../', import.meta.url))
    const cli = 'packages/eslint-plugin-cordis/bin/cordis-lint.mjs'
    const common = [
      'check',
      '--effects',
      '--project',
      'examples/agent-harness/tsconfig.json',
      '--strict',
      '--format',
      'json',
    ]
    function check(...options) {
      const { status, stdout, stderr, error } = spawnSync(
        process.execPath,
        [cli, ...common, ...options],
        {
          cwd,
          encoding: 'utf8',
        },
      )
      assert.ifError(error)
      assert.equal(status, 1, stderr)
      return JSON.parse(stdout)
    }
    const withJelly = ['--jelly', engineDir, '--base-dir', '.', '--entry']
    const baseline = check()
    const agent = check(...withJelly, 'evaluation/jelly-lifecycle/agent-entry.mjs')
    const unreachable = check(...withJelly, providerEntry)
    const handoffs = ({ obligations }) =>
      obligations.filter(({ check }) => check === 'native-file-handoff')
    assert.equal(baseline.verdict, 'unknown')
    assert.equal(agent.verdict, 'unknown')
    assert.equal(unreachable.verdict, 'unknown')
    assert.deepEqual(agent.coverage, baseline.coverage)
    assert.deepEqual(handoffs(agent), [
      { ...handoffs(baseline)[0], jellyCoverage: { verdict: 'covered' } },
    ])
    assert.deepEqual(
      handoffs(unreachable).map(({ verdict, conditionalOn, jellyCoverage }) => ({
        verdict,
        conditionalOn,
        jellyCoverage,
      })),
      [
        {
          verdict: 'unknown',
          conditionalOn: undefined,
          jellyCoverage: { verdict: 'unknown', missing: 'acquire' },
        },
      ],
    )
    const [gap] = unreachable.diagnostics.filter(({ code }) => code === 'CL6012')
    assert.equal(gap.file, handoffs(baseline)[0].evidence.scopeCall.file)
    assert.equal(gap.line, handoffs(baseline)[0].evidence.scopeCall.line)
    assert.equal(unreachable.coverage.unknown, baseline.coverage.unknown + 1)
  },
)

test(
  'a publication supplies only its held own methods and preserves the implementation receiver',
  { skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge' },
  async () => {
    const baseDir = await mkdtemp(join(tmpdir(), 'cordis-jelly-held-publication-'))
    const file = join(baseDir, 'program.mjs')
    const published = 'const api = {}'
    const other = 'const other = {}'
    const method = 'read(input) { this.format(input); return opaqueResult }'
    const format = 'format(input) { input() }'
    const table = '{ ' + method + ', ' + format + ' }'
    const builder = 'async () => { return ' + table + ' }'
    const build = 'host.derive({}, api, ' + builder + ')'
    const selected = 'read(useful)'
    const misplaced = 'selected.format(ignored)'
    const body =
      'async (selected) => {\n' +
      '  const read = selected.read\n' +
      '  const output = await ' +
      selected +
      '\n' +
      '  output()\n' +
      '  ' +
      misplaced +
      '\n' +
      '}'
    const capture = 'host.withPublication(api, ' + body + ')'
    const source = [
      'const host = {}',
      published,
      other,
      'function useful() {}',
      'function ignored() {}',
      'function opaqueResult() {}',
      build,
      capture,
    ].join('\n')
    await writeFile(file, source)
    const span = (text) => {
      const start = source.indexOf(text)
      assert.ok(start >= 0 && start === source.lastIndexOf(text), text)
      return { file, start, end: start + text.length }
    }
    const service = span(published)
    const producerSite = span(build)
    const publicationSite = span(capture)
    const operation = {
      kind: 'publication-operation',
      service,
      site: span(selected),
      entry: span(method),
      publicationSite,
      producerSite,
      operationRecord: span(table),
      member: 'read',
      argumentOffset: 0,
    }
    const boundaries = [
      {
        kind: 'derivation-build',
        service,
        site: producerSite,
        entry: span(builder),
        argumentOffset: 3,
      },
      {
        kind: 'publication-scope',
        service,
        site: publicationSite,
        entry: span(body),
        argumentOffset: 2,
      },
    ]
    const queries = [
      producerSite,
      publicationSite,
      operation.site,
      span('this.format(input)'),
      span('input()'),
      span(misplaced),
      span('output()'),
    ]
    async function run(frameworkCalls) {
      return analyzeJelly({ engineDir, baseDir, entries: [file], queries, frameworkCalls })
    }
    const locations = (report) =>
      report.augmented.map(({ targets }) => targets.map(({ start }) => start))
    try {
      const exact = await run([...boundaries, operation])
      assert.equal(exact.diagnostics.incomplete, false)
      assert.deepEqual(exact.unresolved, [])
      assert.deepEqual(locations(exact), [
        [span(builder).start],
        [span(body).start],
        [span(method).start],
        [span(format).start],
        [span('function useful() {}').start],
        [],
        [],
      ])
      assert.deepEqual(
        exact.modeledCalls.map(({ kind }) => kind),
        ['derivation-build', 'publication-scope', 'publication-operation'],
      )
      assert.equal(exact.modeledCalls.at(-1).member, 'read')
      assert.equal(exact.modeledCalls.at(-1).operationRecord.start, span(table).start)
      for (const candidate of [
        { ...operation, service: span(other) },
        { ...operation, entry: span(format) },
        { ...operation, operationRecord: operation.entry },
      ]) {
        const rejected = await run([...boundaries, candidate])
        assert.deepEqual(locations(rejected)[2], [])
        assert.equal(rejected.unresolved.length, 1)
        assert.equal(rejected.unresolved[0].site.start, operation.site.start)
      }
      const noProducer = await run([boundaries[1], operation])
      assert.deepEqual(locations(noProducer)[2], [])
    } finally {
      await rm(baseDir, { recursive: true, force: true })
    }
  },
)

test(
  'reaction activation takes the configuration after both handle routes flow',
  { skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge' },
  async () => {
    const baseDir = await mkdtemp(join(tmpdir(), 'cordis-jelly-reaction-'))
    const file = join(baseDir, 'program.mjs')
    const owner = 'define({ reactions: [{ component: Child, subject: Service }] }, () => {})'
    const subject = 'define({ exports: [Service] }, () => {})'
    const child = 'define({ requires: [Service] }, (ctx, config) => { config() })'
    const runtime = 'create({ roots: [Owner, Subject] })'
    const other = 'create({ roots: [] })'
    const installation = 'host.install(component, {})'
    const install = 'function install(component) { return { handle: ' + installation + ' } }'
    const via = 'function via() { return { ...install(Subject), forwarded: true } }'
    const react = 'host.react(owner.handle, Child, subject.handle, config)'
    const attach = 'function attach(owner, subject, config) { return ' + react + ' }'
    const caller = 'attach(install(Owner), via(), business)'
    const source = [
      'const define = () => ({})',
      'const create = () => ({})',
      'const Service = {}',
      'const Child = ' + child,
      'const Owner = ' + owner,
      'const Subject = ' + subject,
      'const host = ' + runtime,
      'const unrelated = ' + other,
      'function business() {}',
      install,
      via,
      attach,
      caller,
    ].join('\n')
    await writeFile(file, source)
    const span = (text) => {
      const start = source.indexOf(text)
      assert.ok(start >= 0 && start === source.lastIndexOf(text), text)
      return { file, start, end: start + text.length }
    }
    const flow = {
      site: span(react),
      entry: span('(ctx, config) => { config() }'),
      caller: span(caller),
      runtime: span(runtime),
      component: span(child),
      declaration: span('{ component: Child, subject: Service }'),
      service: span('const Service = {}'),
      owner: {
        component: span(owner),
        install: span(installation),
        frames: [{ site: span('install(Owner)'), entry: span(install) }],
      },
      subject: {
        component: span(subject),
        install: span(installation),
        frames: [
          {
            site: {
              file,
              start: span(caller).start + caller.indexOf('via()'),
              end: span(caller).start + caller.indexOf('via()') + 'via()'.length,
            },
            entry: span(via),
          },
          { site: span('install(Subject)'), entry: span(install) },
        ],
      },
    }
    async function run(spread, reactionFlows) {
      return analyzeJelly({
        engineDir,
        baseDir,
        entries: [file],
        queries: [flow.site, span('config()')],
        spread,
        reactionFlows,
      })
    }
    try {
      const positive = await run(true, [flow])
      assert.equal(positive.diagnostics.incomplete, false)
      const [delivery] = positive.reactionDeliveries
      assert.deepEqual(delivery.status, { owner: 'flowed', subject: 'flowed', activation: 'flowed' })
      assert.deepEqual(
        positive.augmented.map(({ targets }) => targets.map(({ start }) => start)),
        [[flow.entry.start], [span('function business() {}').start]],
      )
      const demands = [
        {
          site: delivery.site,
          callers: reactionCallerPath(delivery, 'owner'),
          relation: 'reaction-owner',
          evidence: { kind: 'known', target: delivery.owner.component },
        },
        {
          site: delivery.site,
          callers: reactionCallerPath(delivery, 'activation'),
          relation: 'reaction-activation',
          evidence: { kind: 'known', target: delivery.entry },
        },
      ]
      assert.equal(auditJellyCoverage(demands, positive).status, 'covered')
      const missingOwner = auditJellyCoverage(demands, {
        ...positive,
        reactionDeliveries: [{ ...delivery, ownerCandidates: [] }],
      })
      assert.deepEqual(
        missingOwner.slots.map(({ status }) => status),
        ['unknown', 'covered'],
      )
      const missingTarget = auditJellyCoverage(demands, { ...positive, modeledCalls: [] })
      assert.deepEqual(
        missingTarget.slots.map(({ status }) => status),
        ['covered', 'unknown'],
      )
      const noSpread = await run(false, [flow])
      assert.deepEqual(noSpread.reactionDeliveries[0].status, {
        owner: 'flowed',
        subject: 'open',
        activation: 'open',
      })
      assert.deepEqual(noSpread.modeledCalls, [])
      const wrongRuntime = await run(true, [{ ...flow, runtime: span(other) }])
      assert.deepEqual(wrongRuntime.reactionDeliveries[0].status, {
        owner: 'open',
        subject: 'open',
        activation: 'open',
      })
      assert.deepEqual(wrongRuntime.modeledCalls, [])
    } finally {
      await rm(baseDir, { recursive: true, force: true })
    }
  },
)

test(
  'startup fulfillment reaches the awaited lease and its exact paired release',
  { skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge' },
  async () => {
    const baseDir = await mkdtemp(join(tmpdir(), 'cordis-jelly-startup-flow-'))
    const file = join(baseDir, 'program.mjs')
    const lease = '{ resource: selected }'
    const other = '{ resource: competing }'
    const driver = 'async function prepare(signal) { const lease = ' + lease + '; return lease }'
    const release = 'function release({ resource }) { const cleanup = resource; cleanup() }'
    const wrongRelease = 'function wrongRelease({ resource }) { resource() }'
    const acquisition = 'startup.acquire({ acquire: prepare, release })'
    const staging = 'startup.provide(Service, {})'
    const task =
      'async (startup) => { const { resource } = await ' +
      acquisition +
      '; const use = resource; use(); ' +
      staging +
      ' }'
    const start = 'ctx.start(' + task + ')'
    const activation = '(ctx) => { ' + start + ' }'
    const component = 'define({}, ' + activation + ')'
    const service = 'defineService("service", {})'
    const source = [
      'const define = () => ({})',
      'const defineService = () => ({})',
      'const Service = ' + service,
      'function selected() {}',
      'function competing() {}',
      'const unrelated = ' + other,
      driver,
      release,
      wrongRelease,
      component,
    ].join('\n')
    await writeFile(file, source)
    const span = (text) => {
      const start = source.indexOf(text)
      assert.ok(start >= 0 && start === source.lastIndexOf(text), text)
      return { file, start, end: start + text.length }
    }
    const flow = {
      component: span(component),
      activation: span(activation),
      site: span(start),
      entry: span(task),
      drivers: [
        { site: span(acquisition), acquire: span(driver), release: span(release), lease: span(lease) },
      ],
      provisions: [{ site: span(staging), service: span(service) }],
    }
    async function run(startupFlows) {
      return analyzeJelly({
        engineDir,
        baseDir,
        entries: [file],
        startupFlows,
        queries: [flow.site, flow.drivers[0].site, span('use()'), span('cleanup()')],
      })
    }
    try {
      const report = await run([flow])
      assert.equal(report.diagnostics.incomplete, false)
      assert.deepEqual(
        report.augmented.map(({ targets }) => targets.map(({ start }) => start)),
        [
          [flow.entry.start],
          [flow.drivers[0].acquire.start],
          [span('function selected() {}').start],
          [span('function selected() {}').start],
        ],
      )
      const [delivery] = report.startupDeliveries
      assert.equal(delivery.status, 'flowed')
      assert.equal(delivery.provisions[0].status, 'flowed')
      const [prepared] = delivery.drivers
      assert.equal(prepared.acquireStatus, 'flowed')
      assert.equal(prepared.releaseStatus, 'flowed')
      assert.deepEqual(
        prepared.values.map(({ start }) => start),
        [span(lease).start],
      )

      const wrongLease = await run([{ ...flow, drivers: [{ ...flow.drivers[0], lease: span(other) }] }])
      assert.equal(wrongLease.startupDeliveries[0].drivers[0].acquireStatus, 'flowed')
      assert.equal(wrongLease.startupDeliveries[0].drivers[0].releaseStatus, 'open')
      assert.deepEqual(
        wrongLease.augmented.slice(2).map(({ targets }) => targets),
        [[], []],
      )
      const wrongPair = await run([
        { ...flow, drivers: [{ ...flow.drivers[0], release: span(wrongRelease) }] },
      ])
      assert.equal(wrongPair.startupDeliveries[0].drivers[0].acquireStatus, 'open')
      assert.equal(wrongPair.startupDeliveries[0].drivers[0].releaseStatus, 'open')
    } finally {
      await rm(baseDir, { recursive: true, force: true })
    }
  },
)

test(
  'a timer entry carries its own scoped provider receiver and business arguments through Jelly',
  { skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge' },
  async () => {
    const baseDir = await mkdtemp(join(tmpdir(), 'cordis-jelly-timer-flow-'))
    const file = join(baseDir, 'program.mjs')
    const service = 'defineService("service", {})'
    const member = 'run(work) { this.hook(); work() }'
    const provision = 'ctx.provide(Service, { ' + member + ', hook })'
    const use = 'scope.use(Service)'
    const operation = use + '.run(argument)'
    const entry = '(scope) => { ' + operation + '; return scope.signal }'
    const options = '{ ref: false }'
    const registration = 'ctx.interval(123, ' + entry + ', ' + options + ')'
    const activation = '(ctx) => { ' + registration + ' }'
    const component = 'define({}, ' + activation + ')'
    const source = [
      'const define = () => ({})',
      'const defineService = () => ({})',
      'const Service = ' + service,
      'function argument() {}',
      'function hook() {}',
      'define({ exports: [Service] }, ctx => { ' + provision + ' })',
      component,
    ].join('\n')
    await writeFile(file, source)
    const span = (text) => {
      const start = source.indexOf(text)
      assert.ok(start >= 0 && start === source.lastIndexOf(text), text)
      return { file, start, end: start + text.length }
    }
    const scopeOperation = {
      site: span(operation),
      use: span(use),
      service: span(service),
      provision: span(provision),
      member: 'run',
      entry: span(member),
    }
    const timer = {
      component: span(component),
      activation: span(activation),
      site: span(registration),
      entry: span(entry),
      kind: 'interval',
      delay: span('123'),
      ref: false,
      options: span(options),
      operations: [scopeOperation],
      signals: [span('scope.signal')],
    }
    async function run(flow) {
      return analyzeJelly({
        engineDir,
        baseDir,
        entries: [file],
        timerFlows: [flow],
        queries: [timer.site, scopeOperation.site, span('work()'), span('this.hook()')],
      })
    }
    try {
      const report = await run(timer)
      assert.equal(report.diagnostics.incomplete, false)
      assert.equal(report.timerDeliveries[0].status, 'flowed')
      assert.equal(report.timerDeliveries[0].operations[0].status, 'flowed')
      assert.deepEqual(
        report.augmented.map(({ targets }) => targets.map(({ start }) => start)),
        [
          [timer.entry.start],
          [scopeOperation.entry.start],
          [span('function argument() {}').start],
          [span('function hook() {}').start],
        ],
      )
      const wrongRef = await run({ ...timer, ref: true })
      assert.equal(wrongRef.timerDeliveries[0].status, 'open')
      assert.equal(wrongRef.timerDeliveries[0].operations[0].status, 'open')
      const wrongMember = await run({
        ...timer,
        operations: [{ ...scopeOperation, member: 'missing' }],
      })
      assert.equal(wrongMember.timerDeliveries[0].status, 'flowed')
      assert.equal(wrongMember.timerDeliveries[0].operations[0].status, 'open')
    } finally {
      await rm(baseDir, { recursive: true, force: true })
    }
  },
)

test(
  'the installed process factory flows through the authored scope acquire to its private release',
  { skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge' },
  async () => {
    const baseDir = fileURLToPath(new URL('../../', import.meta.url))
    const entry = 'examples/managed-process/app.ts'
    const projectConfig = resolve(baseDir, 'examples/managed-process/tsconfig.json')
    const { engine, coverage } = await inspectJellyProject(projectConfig, {
      engineDir,
      baseDir,
      entry,
    })
    assert.equal(engine.diagnostics.incomplete, false)
    const [transfer] = engine.resourceTransfers.filter(({ factory }) => factory)
    assert.equal(transfer.status, 'fulfilled-candidate')
    const { site, acquire, release, lease, factory } = transfer
    assert.deepEqual(transfer.values, [lease])
    assert.match(factory.entry.file, /cordis-safe[/\\].*[/\\]process-resource\.js$/)
    assert.deepEqual(engine.raw.find((row) => row.site.start === factory.site.start).targets, [
      factory.entry,
    ])
    assert.ok(
      engine.modeledCalls.some(
        (row) =>
          row.kind === 'resource-acquire' &&
          row.site.start === site.start &&
          row.entry.start === acquire.start,
      ),
    )
    assert.deepEqual(
      coverage.slots.map(({ relation, status }) => [relation, status]),
      [
        ['javascript', 'covered'],
        ['resource-acquire', 'covered'],
        ['private-release', 'covered'],
      ],
    )

    // Keep the honest factory edge and both real methods, but substitute another
    // allocated object for the claimed private lease. The graph cannot certify it.
    const counterfeit = await analyzeJelly({
      engineDir,
      baseDir,
      projectConfig,
      entries: [entry],
      queries: [site, factory.site],
      resourcePairs: [{ site, acquire, release, lease: factory.record, factory }],
    })
    assert.equal(counterfeit.resourceTransfers[0].status, 'open')
    assert.deepEqual(counterfeit.resourceTransfers[0].values, [])
    const sourceDemands = coverage.slots.flatMap(({ site, callers, relation, required }) =>
      required.map((evidence) => ({ site, callers, relation, evidence })),
    )
    const rejected = auditJellyCoverage(sourceDemands, counterfeit)
    assert.equal(
      rejected.slots.find(({ relation }) => relation === 'private-release').status,
      'unknown',
    )
  },
)
