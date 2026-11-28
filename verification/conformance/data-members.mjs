import assert from 'node:assert/strict'
import { internKey, makeInterner } from './runtime.mjs'

const setting = 'setting'
const tags = 'tags'
const badge = 'badge'
const member = new Map([
  [setting, 0],
  [tags, 1],
  [badge, 2],
])
const policy = new Map([
  [setting, 'priority'],
  [tags, 'multiset'],
  [badge, 'selected'],
])

const included = () => ['tenant', [0, 2n, true, null]]
const equivalent = () => ['tenant', [-0, 2n, true, null]]
const distinct = () => ['tenant', [0, '2', true, null]]

const catalog = {
  fallback: [
    [setting, 'fallback', 1],
    [tags, 'z'],
  ],
  left: [
    [setting, { label: 'equal', versions: [1] }, 5],
    [tags, 'a'],
    [tags, 'z'],
  ],
  right: [
    [setting, { versions: [1], label: 'equal' }, 5],
    [tags, 'z'],
  ],
  conflict: [
    [setting, { label: 'other', versions: [2] }, 5],
    [tags, 'm'],
  ],
  high: [
    [setting, null, 8],
    [tags, 'a'],
  ],
  fresh: [
    [setting, 'fresh', 2],
    [tags, 'new'],
  ],
}

/** Serialize already-interned typed tree tokens. The extracted decoder and
 * method path mapping construct the reference's actual registry keys. */
function keyEncoder() {
  const literals = new Map()
  const id = (value) => {
    if (!literals.has(value)) literals.set(value, literals.size)
    return literals.get(value)
  }
  function tree(value) {
    if (Array.isArray(value)) return ['[', ...value.flatMap(tree), ']']
    if (value === null) return ['z']
    if (typeof value === 'boolean') return [value ? 't' : 'f']
    if (typeof value === 'string') return [`s${id(value)}`]
    if (typeof value === 'number') return [`n${id(value)}`]
    if (typeof value === 'bigint') return [`b${id(value)}`]
    throw new TypeError('Unsupported key literal in the data fixture.')
  }
  return (key) => tree([key]).join(',')
}

const canonicalOrder = (a, b) => {
  const left = internKey(a)
  const right = internKey(b)
  return left < right ? -1 : left > right ? 1 : 0
}

function decode(reply, mode, values) {
  if (reply.kind !== 'value') return reply
  if (mode === 'multiset') {
    return {
      kind: 'value',
      value: reply.value.map(([id, count]) => ({ value: values[id], count })),
    }
  }
  return { kind: 'value', value: values[reply.value] }
}

async function runDataSchedule(api, replay, order) {
  const Protocol = api.defineProtocol('reference data', {
    setting: api.priorityRegister(),
    tags: api.multiset(),
    badge: api.callback(),
    inspectBoth: api.callback(),
    hold: api.callback(),
  })
  const source = api.defineComponent({ name: 'data source', exports: [Protocol] }, (ctx) => {
    ctx.provide(Protocol)
  })
  const entered = Promise.withResolvers()
  const finishHeld = Promise.withResolvers()
  const writer = api.defineComponent({ name: 'writer', requires: [Protocol] }, (ctx, config) => {
    const register = ctx.use(Protocol)
    for (const [name, value, priority] of config.entries) {
      if (name === setting) register.setting(included(), { value, priority })
      else register.tags(included(), value)
    }
    if (config.hold) {
      register.hold(included(), async (_, scope) => {
        entered.resolve()
        await finishHeld.promise
        return scope.use(Protocol).setting(equivalent())
      })
    }
  })
  const reader = api.defineComponent({ name: 'reader', requires: [Protocol] }, (ctx) => {
    const register = ctx.use(Protocol)
    register.badge(included(), () => 'callback')
    register.inspectBoth(included(), async (_, scope) => {
      const owned = scope.use(Protocol)
      return Promise.all([owned.setting(equivalent()), owned.tags(equivalent())])
    })
  })
  const runtime = api.createLifecycleRuntime({ roots: [source, writer, reader] })
  const host = runtime.bind(Protocol)
  const values = makeInterner(
    [
      ...Object.values(catalog).flatMap((entries) => entries.map(([, value]) => value)),
      'callback',
    ].sort(canonicalOrder),
  )
  const encodeKey = keyEncoder()
  const commands = []
  const observed = []
  const installed = new Map()
  const snapshots = new Map()
  let generation = 0
  let nextOwner = 0
  let nextToken = 0

  async function publish(id) {
    const handle = runtime.install(source, undefined)
    await runtime.settle()
    commands.push(`provider ${id} 0`)
    return handle
  }

  function recordOwner(name, handle, entries) {
    const owner = nextOwner++
    const tokens = entries.map(([field, value, priority = 0]) => {
      const token = nextToken++
      commands.push(
        `put ${generation} ${owner} ${token} ${member.get(field)} ${encodeKey(included())} ${priority} ${values.intern(value)}`,
      )
      return token
    })
    commands.push(`activate ${owner}`)
    installed.set(name, { owner, handle, tokens })
  }

  async function install(name) {
    const entries = catalog[name]
    recordOwner(name, runtime.install(writer, { entries, hold: name === 'high' }), entries)
    await runtime.settle()
  }

  async function dispose(name) {
    const { owner, handle, tokens } = installed.get(name)
    await runtime.dispose(handle)
    await runtime.settle()
    commands.push(`close ${owner}`, ...tokens.map((token) => `withdraw ${token}`))
  }

  async function observe(label) {
    const actual = []
    for (const key of [equivalent(), distinct()]) {
      for (const field of [setting, tags, badge]) {
        const mode = policy.get(field)
        commands.push(`observe ${mode} ${member.get(field)} ${encodeKey(key)}`)
        const result = field === badge ? await host.badge(key, null) : await host[field](key)
        const snapshot = JSON.parse(JSON.stringify(result))
        actual.push(snapshot)
        observed.push({ label, mode, field, snapshot })
      }
    }
    snapshots.set(label, actual)
    return actual
  }

  await observe('no provider')
  const first = await publish(generation)
  await observe('empty')
  recordOwner('reader', runtime.install(reader, undefined), [[badge, 'callback']])
  await runtime.settle()
  await install('fallback')
  await observe('fallback')
  for (const name of order) {
    await install(name)
    await observe(name)
  }
  const both = await observe('equal top')
  const scoped = await host.inspectBoth(equivalent(), null)
  assert.deepEqual(JSON.parse(JSON.stringify(scoped)), { kind: 'value', value: both.slice(0, 2) })
  await install('conflict')
  await observe('different top')
  await install('high')
  await observe('higher top')
  const held = host.hold(equivalent(), null)
  assert.equal(await Promise.race([entered.promise, held]), undefined)
  const high = installed.get('high')
  const retireHigh = runtime.dispose(high.handle)
  commands.push(`close ${high.owner}`)
  const closing = await observe('closing owner hidden before withdrawal')
  assert.ok(runtime.inspect().instances.some(({ phase }) => phase === 'draining'))
  finishHeld.resolve()
  assert.deepEqual(await held, { kind: 'value', value: closing[0] })
  await retireHigh
  commands.push(...high.tokens.map((token) => `withdraw ${token}`))
  await observe('restored conflict')
  await dispose('conflict')
  await observe('restored equal')
  await dispose('left')
  await observe('one token withdrawn')
  await dispose('right')
  await observe('both tokens withdrawn')
  await dispose('reader')
  await observe('callback withdrawn')

  await runtime.dispose(first)
  await runtime.settle()
  commands.push(`retire ${generation}`)
  await observe('retired provider')
  await dispose('fallback')
  const next = await publish(++generation)
  await observe('fresh empty provider')
  const competitor = await publish(generation + 1)
  await observe('provider tie')
  await runtime.dispose(competitor)
  await runtime.settle()
  commands.push(`retire ${generation + 1}`)
  await observe('provider tie withdrawn')
  await install('fresh')
  await observe('fresh contribution')
  await dispose('fresh')
  await runtime.dispose(next)
  commands.push(`retire ${generation}`)
  await observe('all providers retired')

  const reference = replay(commands.join('\n') + '\n')
    .trim()
    .split('\n')
    .map(JSON.parse)
  assert.equal(reference.length, observed.length)
  for (const [index, { label, mode, field, snapshot }] of observed.entries()) {
    assert.deepEqual(
      snapshot,
      decode(reference[index], mode, values.values),
      `${order.join(' → ')}, ${label}, ${field}, observation ${index + 1}`,
    )
  }
  return { snapshots, count: observed.length }
}

export async function verifyDataMembers(api, replay) {
  const forward = await runDataSchedule(api, replay, ['left', 'right'])
  const reverse = await runDataSchedule(api, replay, ['right', 'left'])
  for (const label of ['equal top', 'different top', 'one token withdrawn', 'fresh contribution']) {
    assert.deepEqual(forward.snapshots.get(label), reverse.snapshots.get(label), label)
  }
  console.log(
    `Rocq managed data members: ${forward.count + reverse.count} matching observations across 2 contributor orders.`,
  )
}
