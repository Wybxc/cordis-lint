import assert from 'node:assert/strict'
import { recordScenario, replay } from './runtime.mjs'

const read = (request, as) => ({ op: 'read', request, as })
const putRead = (key, slot, from, priority = 0) => ({ op: 'put-read', key, slot, from, priority })
const value = (value) => ({ kind: 'value', value })

const plan = {
  components: {
    provider: {
      requires: [],
      provides: ['catalog'],
      world: { config: value('green'), optional: value(null) },
      program: [
        read('config', 'configuration'),
        { op: 'provide', key: 'catalog', initial: { primary: 'fallback' } },
        putRead('catalog', 'primary', 'configuration', 10),
        putRead('catalog', 'alias', 'configuration'),
        read('config', 'repeated'),
        putRead('catalog', 'repeated', 'repeated'),
        read('optional', 'nullAnswer'),
        putRead('catalog', 'null', 'nullAnswer'),
      ],
    },
    client: {
      requires: ['catalog'],
      provides: [],
      world: { config: value('blue') },
      program: [read('config', 'configuration'), putRead('catalog', 'client', 'configuration')],
    },
    refused: {
      requires: ['catalog'],
      provides: ['scratch'],
      world: { before: value('prepared'), denied: { kind: 'refused' } },
      program: [
        read('before', 'prepared'),
        putRead('catalog', 'prefix', 'prepared'),
        { op: 'provide', key: 'scratch', initial: { ready: true } },
        putRead('scratch', 'prefix', 'prepared'),
        read('denied', 'unavailable'),
        putRead('catalog', 'unreachable', 'unavailable'),
      ],
    },
  },
}

export function verifyPreparedReads(api, run) {
  const { preparedReads } = api.describePlan(api.definePlan(plan))
  assert.deepEqual(
    preparedReads.map(({ component, request, outcome }) => [component, request, outcome]),
    [
      ['provider', 'config', 'value'],
      ['provider', 'config', 'value'],
      ['provider', 'optional', 'value'],
      ['client', 'config', 'value'],
      ['refused', 'before', 'value'],
      ['refused', 'denied', 'refused'],
    ],
  )

  const unknown = {
    components: {
      invalid: { requires: [], provides: [], program: [read('missing', 'reply')] },
    },
  }
  assert.ok(api.checkPlan(unknown).some(({ code }) => code === 'unknown-read-request'))
  assert.throws(() => api.definePlan(unknown), api.PlanRejected)

  const scenarios = [
    {
      name: 'prepared worlds resolve repeated requests and distinguish null from refusal',
      plan,
      model: 'prepared-reads',
      script: ({ install, advance, restart, settle, runtime }) => {
        const provider = install('provider')
        install('client')
        advance('begin', provider)
        const next = runtime.inspect().next
        advance('step', provider)
        assert.equal(runtime.inspect().next, next + 1)
        assert.ok(runtime.inspect().bindings.some(({ key }) => key === 'catalog'))
        settle(3)
        const observe = () => {
          for (const slot of ['primary', 'alias', 'repeated']) {
            assert.deepEqual(runtime.read('catalog', slot), value('green'))
          }
          assert.deepEqual(runtime.read('catalog', 'client'), value('blue'))
          assert.deepEqual(runtime.read('catalog', 'null'), value(null))
        }
        observe()
        restart(provider)
        settle(11)
        observe()
      },
    },
    {
      name: 'prepared refusal rolls back a contribution and provisional service',
      plan,
      model: 'prepared-reads',
      script: ({ install, advance, settle, runtime }) => {
        install('provider')
        settle()
        const refused = install('refused')
        advance('begin', refused)
        advance('step', refused)
        assert.deepEqual(runtime.read('catalog', 'prefix'), value('prepared'))
        advance('step', refused)
        advance('step', refused)
        assert.ok(runtime.inspect().bindings.some(({ key }) => key === 'scratch'))

        const next = runtime.inspect().next
        advance('step', refused)
        assert.equal(runtime.inspect().next, next)
        const fiber = runtime.inspect().fibers.find(({ id }) => id === refused)
        assert.equal(fiber?.status, 'unloading')
        assert.equal(fiber?.failure, 'user')
        advance('step', refused, false)
        settle()
        assert.deepEqual(runtime.read('catalog', 'prefix'), { kind: 'absent' })
        assert.deepEqual(runtime.read('catalog', 'unreachable'), { kind: 'absent' })
        assert.ok(runtime.inspect().bindings.every(({ key }) => key !== 'scratch'))
      },
    },
  ]

  const states = scenarios
    .map((scenario) => recordScenario(api, scenario))
    .reduce((count, trace) => count + replay(run, trace), 0)
  console.log(
    `Rocq prepared reads: ${states} matching states across ${scenarios.length} fixed-world traces.`,
  )
}
