import assert from 'node:assert/strict'
import { actualState, encodePlan, expectedState } from './runtime.mjs'

const put = (slot, value) => ({ op: 'put', key: 'routes', slot, value })
const acquire = (driver) => ({ op: 'acquire', key: 'routes', slot: 'route', driver, value: 'shared' })

const plan = {
  components: {
    provider: {
      requires: [],
      provides: ['routes'],
      program: [{ op: 'provide', key: 'routes', initial: { route: 'fallback' } }],
    },
    badRelease: {
      requires: ['routes'],
      provides: [],
      program: [put('before', true), acquire('throws'), put('after', true)],
    },
    goodRelease: {
      requires: ['routes'],
      provides: [],
      program: [acquire('clean'), put('route', 'shared'), acquire('clean')],
    },
  },
}

function ledger({ held, released, leaked }) {
  return { held: [...held], released: [...released], leaked: [...leaked] }
}

export async function verifyResourceAccounting(api, run) {
  const releasedByHost = []
  const runtime = api.createResourceRuntime(api.definePlan(plan), {
    throws: async () => async () => {
      await Promise.resolve()
      releasedByHost.push('throws')
      throw new Error('release refused')
    },
    clean: () => () => {
      releasedByHost.push('clean')
    },
  })
  const ids = encodePlan(plan, 'resource')
  const observations = []

  function capture(label, accepted) {
    observations.push({
      label,
      accepted,
      state: actualState(runtime, ids),
      ledger: ledger(runtime.inspect()),
    })
  }

  async function install(component) {
    const expectedId = runtime.inspect().next
    const id = await runtime.install(component)
    assert.equal(id, expectedId)
    capture(`apply install ${ids.components.intern(component)}`, true)
    return id
  }

  async function dispose(id) {
    await runtime.dispose(id)
    capture(`apply dispose ${id}`, true)
  }

  async function advance(kind, fiber, { expected, accepted = true } = {}) {
    const transition = await runtime.advance({ kind, fiber })
    assert.equal(transition !== undefined, accepted, `${kind} ${fiber}`)
    if (transition) assert.deepEqual(transition.label, { kind, fiber })
    const resource = transition?.resource
    if (expected === undefined) assert.equal(resource, undefined)
    else {
      assert.ok(resource)
      assert.deepEqual(
        { phase: resource.phase, fiber: resource.fiber, driver: resource.driver },
        { ...expected, fiber },
      )
      assert.equal(typeof resource.token, 'number')
    }
    // Both outcomes are public LUndo transitions. The native oracle receives
    // Resource.v's alternative RFail label after a real host release throws.
    const label = resource?.phase === 'leaked' ? 'release-failed' : kind
    capture(`apply ${label} ${fiber}`, accepted)
    return resource?.token
  }

  capture('new', true)
  const provider = await install('provider')
  await advance('begin', provider)
  await advance('step', provider)
  await advance('step', provider)

  const bad = await install('badRelease')
  await advance('begin', bad)
  await advance('step', bad)
  const leaked = await advance('step', bad, {
    expected: { phase: 'acquired', driver: 'throws' },
  })
  await advance('step', bad)
  await advance('step', bad)

  const good = await install('goodRelease')
  await advance('begin', good)
  const released = await advance('step', good, {
    expected: { phase: 'acquired', driver: 'clean' },
  })
  await advance('step', good)
  const secondRelease = await advance('step', good, {
    expected: { phase: 'acquired', driver: 'clean' },
  })
  await advance('step', good)
  assert.deepEqual(ledger(runtime.inspect()), {
    held: [secondRelease, released, leaked],
    released: [],
    leaked: [],
  })

  await advance('undo', bad, { accepted: false })
  await dispose(bad)
  await advance('leave', bad)
  await advance('undo', bad) // The ordinary contribution has no resource outcome.
  assert.equal(await advance('undo', bad, { expected: { phase: 'leaked', driver: 'throws' } }), leaked)
  assert.deepEqual(runtime.read('routes', 'route'), { kind: 'value', value: 'shared' })
  await advance('undo', bad)
  await advance('unloaded', bad)
  await advance('remove', bad)

  await dispose(good)
  await advance('leave', good)
  assert.equal(
    await advance('undo', good, { expected: { phase: 'released', driver: 'clean' } }),
    secondRelease,
  )
  await advance('undo', good) // An equal ordinary put never enters the resource ledger.
  assert.deepEqual(runtime.read('routes', 'route'), { kind: 'value', value: 'shared' })
  assert.equal(
    await advance('undo', good, { expected: { phase: 'released', driver: 'clean' } }),
    released,
  )
  assert.deepEqual(runtime.read('routes', 'route'), { kind: 'value', value: 'fallback' })
  await advance('unloaded', good)
  await advance('remove', good)

  await dispose(provider)
  await advance('leave', provider)
  await advance('undo', provider)
  await advance('unloaded', provider)
  await advance('remove', provider)
  assert.deepEqual(runtime.enabled(), [])
  assert.deepEqual(ledger(runtime.inspect()), {
    held: [],
    released: [released, secondRelease],
    leaked: [leaked],
  })
  assert.deepEqual(releasedByHost, ['throws', 'clean', 'clean'])
  assert.equal(runtime.inspect().resourceFailures.length, 1)

  const commands = ids.commands.concat(observations.map(({ label }) => label))
  const modeled = run(commands.join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(modeled.length, observations.length)
  for (const [index, observed] of observations.entries()) {
    const model = modeled[index]
    assert.equal(model.accepted, observed.accepted, observed.label)
    assert.deepEqual(expectedState(model, ids), observed.state, observed.label)
    assert.deepEqual(ledger(model), observed.ledger, observed.label)
  }
  console.log(`Rocq resource accounting: ${observations.length} matching states with release and leak.`)
}
