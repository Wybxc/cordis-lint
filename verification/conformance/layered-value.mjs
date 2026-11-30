import assert from 'node:assert/strict'
import { getDefaultResultOrder, setDefaultResultOrder } from 'node:dns'

const orders = ['verbatim', 'ipv4first', 'ipv6first']
const status = { idle: 0, value: 1, conflict: 2 }

export async function verifyLayeredValue(api, replay) {
  const previous = getDefaultResultOrder()
  const dns = api.createLayeredValue({
    key: api.defineIdentityKey('DNS result order'),
    read: getDefaultResultOrder,
    write: setDefaultResultOrder,
  })
  const Owner = api.defineComponent({ name: 'DNS setting layer' }, (ctx, layer) => {
    ctx.acquire(dns.layer(layer))
  })
  const runtime = api.createLifecycleRuntime({ roots: [Owner] })
  const rows = [
    [0, 9, 1],
    [1, 9, 1],
    [2, 9, 2],
    [3, 2, 1],
    [4, 15, 2],
  ]
  const histories = [
    [
      [0, 1, 2],
      [0, 1, 2],
    ],
    [
      [2, 0, 1],
      [2, 0, 1],
    ],
    [
      [3, 0, 1, 2, 4],
      [1, 4, 3, 0, 2],
    ],
    [
      [4, 3, 2, 1, 0],
      [2, 3, 4, 1, 0],
    ],
  ]
  const snapshots = []
  const observations = []
  const handles = new Map()

  function record() {
    const liveRows = [...handles.keys()].flatMap((id) => rows[id])
    snapshots.push([0, ...liveRows].join(' '))
    const observation = dns.inspect()
    assert.ok(Object.hasOwn(status, observation.kind), observation.kind)
    observations.push(`${status[observation.kind]} ${orders.indexOf(getDefaultResultOrder())}`)
  }

  try {
    setDefaultResultOrder(orders[0])
    for (const [install, remove] of histories) {
      record()
      for (const id of install) {
        const [, priority, value] = rows[id]
        handles.set(id, runtime.install(Owner, { priority, value: orders[value] }))
        await runtime.settle()
        record()
      }
      for (const id of remove) {
        await runtime.dispose(handles.get(id))
        handles.delete(id)
        record()
      }
    }
    assert.deepEqual(runtime.inspect().cleanupFailures, [])
    const reference = replay(snapshots.join('\n') + '\n')
      .trim()
      .split('\n')
    assert.deepEqual(observations, reference, 'DNS observations disagree with Rocq')
    return observations.length
  } finally {
    try {
      for (const handle of handles.values()) await runtime.dispose(handle)
    } finally {
      setDefaultResultOrder(previous)
    }
  }
}
