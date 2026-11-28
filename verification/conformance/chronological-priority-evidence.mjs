import assert from 'node:assert/strict'

export async function runChronologicalPriorityEvidence(api) {
  const {
    callback,
    createLifecycleRuntime,
    defineComponent,
    defineService,
    operation,
    priorityRegister,
    select,
  } = api
  const Input = defineService('priority observation input', { entry: priorityRegister() })
  const ReadInput = select(Input, { invoke: ['entry'] })
  const WriteInput = select(Input, { activate: ['entry'] })
  const Output = defineService('priority observation result', { current: operation() })
  const Gate = defineService('priority writer availability', {})
  const Endpoint = defineService('priority observation endpoint', { read: callback() })
  const Provider = defineComponent(
    { name: 'source and endpoint', exports: [Input, Endpoint] },
    (ctx) => {
      ctx.provide(Input)
      ctx.provide(Endpoint)
    },
  )
  const Consumer = defineComponent(
    { name: 'priority observer', requires: [ReadInput, Endpoint], provides: [Output] },
    (ctx) => {
      ctx.derive(
        { service: ReadInput, member: 'entry', keys: ['target'] },
        Output,
        async ({ observation }) => ({
          async current() {
            return observation
          },
        }),
      )
      ctx.use(Endpoint).read((_request, scope) => scope.use(Output).current())
    },
  )
  const contribute = (ctx, contribution) => {
    ctx.use(WriteInput).entry('target', contribution)
  }
  const Writer = defineComponent({ name: 'priority writer', requires: [WriteInput] }, contribute)
  const GateProvider = defineComponent({ name: 'writer gate', exports: [Gate] }, (ctx) =>
    ctx.provide(Gate),
  )
  const GatedWriter = defineComponent(
    { name: 'gated writer', requires: [WriteInput, Gate] },
    contribute,
  )

  const runtime = createLifecycleRuntime({
    roots: [Provider, Consumer, Writer, GateProvider, GatedWriter],
    traceChronological: true,
  })
  const live = new Set()
  const install = (component, config) => {
    const handle = runtime.install(component, config)
    live.add(handle)
    return handle
  }
  const dispose = async (handle) => {
    await runtime.dispose(handle)
    live.delete(handle)
  }
  const reads = runtime.bind(Endpoint)
  const absent = { kind: 'absent' }
  const conflict = { kind: 'conflict' }
  const same = { name: '🌱', points: [1, 2] }
  const expected = { kind: 'value', value: same }
  const override = { kind: 'value', value: { name: 'selected', points: [9] } }

  async function observe(result) {
    await runtime.settle()
    const read = await reads.read(undefined)
    assert.equal(read.kind, 'value')
    if (read.value.kind === 'value') assert.ok(Object.isFrozen(read.value.value))
    assert.deepEqual(JSON.parse(JSON.stringify(read.value)), result)
  }

  try {
    install(Provider, undefined)
    install(Consumer, undefined)
    await observe(absent)
    const first = install(Writer, { priority: 1, value: { name: same.name, points: same.points } })
    await observe(expected)
    const equal = install(Writer, { priority: 1, value: { points: same.points, name: same.name } })
    await observe(expected)
    const lower = install(Writer, { priority: 0, value: { points: [0], name: 'lower' } })
    await observe(expected)
    const tie = install(Writer, { priority: 1, value: { points: [3], name: 'different' } })
    await observe(conflict)
    const highest = install(Writer, { priority: 2, value: override.value })
    await observe(override)
    await dispose(highest)
    await observe(conflict)
    await dispose(tie)
    await observe(expected)
    await dispose(equal)
    await observe(expected)
    await dispose(lower)
    await observe(expected)
    await dispose(first)
    await observe(absent)

    const gate = install(GateProvider, undefined)
    install(GatedWriter, { priority: 1, value: same })
    install(GatedWriter, { priority: 2, value: override.value })
    await observe(override)
    await dispose(gate)
    await observe(absent)
  } finally {
    for (const handle of [...live].reverse()) await dispose(handle)
  }
  assert.deepEqual(runtime.inspect().instances, [])
  const chronologicalTrace = runtime.takeChronologicalTrace()
  const grouped = chronologicalTrace.findIndex(
    ({ kind, action, generations }, index) =>
      kind === 'visibility-cut' &&
      action === 'close' &&
      generations.length === 2 &&
      chronologicalTrace[index - 1]?.event?.kind === 'close' &&
      chronologicalTrace[index - 2]?.event?.kind === 'close',
  )
  assert.ok(grouped >= 0, 'Both independent stale writer roots must close at one visibility cut.')
  const end = chronologicalTrace.findIndex(({ kind }, i) => i > grouped && kind === 'visibility-end')
  const changes = chronologicalTrace
    .slice(grouped + 1, end)
    .filter(({ kind, event }) => kind === 'reactive' && event.kind === 'revision')
  assert.equal(changes.length, 1)
  assert.deepEqual(changes[0].event.tokens, [])
  return { chronologicalTrace }
}
