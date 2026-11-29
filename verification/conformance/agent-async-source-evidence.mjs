import assert from 'node:assert/strict'
import { mkdirSync, mkdtempSync, realpathSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import {
  captureInvocation,
  compileSourceFixture,
  forkWire,
  one,
  physicalInvocation,
  verifySourceForkReceipts,
} from './async-source-bridge.mjs'

const fixtures = {
  'app.ts': {
    file: new URL('../../examples/agent-harness/app.ts', import.meta.url),
    imports: ['node:assert/strict', 'cordis-safe', './domain.ts'],
  },
  'domain.ts': {
    file: new URL('../../examples/agent-harness/domain.ts', import.meta.url),
    imports: [
      'node:assert/strict',
      'node:crypto',
      'node:fs/promises',
      'node:path',
      'node:sqlite',
      'cordis-safe',
    ],
  },
}
const driverRun = {
  component: 'Driver',
  service: 'Client',
  member: 'run',
  args: [],
  ordinal: 0,
  count: 2,
}
const tenants = ['alpha', 'beta']

function tenantConfig(folder, tenant) {
  const root = join(folder, tenant)
  const filesystem = join(root, 'workspace')
  const content = tenant + ' actual agent tool input'
  mkdirSync(filesystem, { recursive: true })
  writeFileSync(join(filesystem, 'note.txt'), content)
  return {
    content,
    filesystem,
    database: join(root, 'sessions.sqlite'),
    actions: [],
    notices: [],
  }
}

function tenantIdentity(pair, tenant, { Driver, Client }) {
  const realm = pair.realms[tenant]
  const runtime = pair.runtime
  const placement = runtime.lifecycleTraceIdentity({ kind: 'placement', realm, component: Driver })
  const lane = runtime.lifecycleTraceIdentity({ kind: 'lane', realm, service: Client })
  const region = runtime.lifecycleTraceIdentity({ kind: 'realm', realm })
  assert.ok([placement, lane, region].every(Number.isInteger))
  return { placement, lane, region }
}

function captureTenant(pair, from, { placement, lane, region }) {
  return captureInvocation(pair.trace().slice(from), placement, lane, region)
}

async function exercise(folder, app, { choose, reader }, claim) {
  const configs = Object.fromEntries(tenants.map((tenant) => [tenant, tenantConfig(folder, tenant)]))
  const pair = await app.createManagedTenantHarnesses(configs, choose)
  const undo = []
  const held = []
  const captures = []
  const historicalSelections = []
  try {
    const identities = tenants.map((tenant) => tenantIdentity(pair, tenant, app))
    for (const dimension of ['placement', 'lane', 'region'])
      assert.notEqual(identities[0][dimension], identities[1][dimension])
    for (const tenant of tenants) {
      const host = pair[tenant]
      undo.push(await host.mount(reader))
      undo.push(await host.rule('read', { allow: true, byteLimit: 1024 }, 1))
    }
    for (const [index, tenant] of tenants.entries()) {
      const from = pair.trace().length
      const entered = Promise.withResolvers()
      const release = Promise.withResolvers()
      const work = pair[tenant].run('source evidence', 'read note.txt', {
        entered,
        resume: release.promise,
      })
      held.push({ release, work })
      assert.equal(
        await Promise.race([
          entered.promise,
          work.then(() => assert.fail('The agent returned before entering the held tool.')),
        ]),
        reader.module,
      )
      captures.push(captureTenant(pair, from, identities[index]))
    }

    for (const { release } of held) release.resolve()
    for (const [index, tenant] of tenants.entries()) {
      const { content } = configs[tenant]
      const result = { kind: 'done', module: reader.module, output: content }
      assert.deepEqual(await held[index].work, result)
      const beforeHistory = pair.trace().length
      const history = await pair[tenant].history('source evidence')
      assert.deepEqual(
        history.map(({ result }) => result),
        [result],
      )
      const events = pair.trace().slice(beforeHistory)
      const call = one(
        events.filter(({ kind }) => kind === 'call'),
        'One actual history dispatch.',
      )
      assert.ok(events.every(({ kind }) => kind !== 'local-scope'))
      historicalSelections.push(call)
    }
  } finally {
    for (const { release } of held) release.resolve()
    await Promise.allSettled(held.map(({ work }) => work))
    try {
      for (const dispose of undo.reverse()) await dispose()
    } finally {
      await pair.close()
    }
  }

  const trace = pair.trace()
  const targets = captures.map((capture) => physicalInvocation(trace, capture, claim))
  const [alpha, beta] = targets
  assert.ok(alpha.fork < beta.fork && beta.fork < alpha.parentAck)
  assert.notEqual(alpha.selected.owner, beta.selected.owner)
  for (const [index, target] of targets.entries()) {
    const historicalCall = historicalSelections[index]
    assert.equal(historicalCall.owner, target.selected.owner)
    assert.equal(historicalCall.registry, target.selected.registry)
    assert.equal(historicalCall.registration, target.registrations[1].token)
    assert.notEqual(historicalCall.registration, target.selected.registration)
  }
  return { trace, targets, historicalSelections }
}

/** Verify Driver.run in the emitted Agent Harness, including two independently placed tenants. */
export async function verifyAgentAsyncSourceEvidence(replay, inspectAsyncSourceWitness) {
  const folder = realpathSync(mkdtempSync(join(tmpdir(), 'cordis-agent-source-')))
  try {
    const prepared = await compileSourceFixture(folder, fixtures, inspectAsyncSourceWitness)
    const claim = prepared.authenticate(prepared.inspect(driverRun), driverRun)
    const { trace, targets, historicalSelections } = await exercise(
      folder,
      prepared.loaded,
      prepared.modules['domain.ts'],
      claim,
    )
    const [alpha, beta] = targets
    const { child, selected, fork } = beta
    const probes = new Map([
      [
        fork,
        [
          [
            'use the live Alpha registration in the selected Beta parent',
            forkWire(child, alpha.selected, claim.word),
          ],
          [
            'use the same owner’s history registration in the run parent',
            forkWire(child, historicalSelections[1], claim.word),
          ],
        ],
      ],
    ])
    assert.equal(child.parent, selected.call)
    return verifySourceForkReceipts(
      replay,
      trace,
      targets.map((target) => ({ claim, target })),
      probes,
    )
  } finally {
    rmSync(folder, { recursive: true, force: true })
  }
}
