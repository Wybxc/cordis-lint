import assert from 'node:assert/strict'
import { DatabaseSync } from 'node:sqlite'
import { wireChronological } from './chronological-managed.mjs'

function lifecycle(trace, kind) {
  return trace
    .filter((receipt) => receipt.kind === 'lifecycle' && receipt.event.kind === kind)
    .map(({ event }) => event)
}

function lifecycleIndex(trace, kind, matches) {
  const index = trace.findIndex(
    (receipt) => receipt.kind === 'lifecycle' && receipt.event.kind === kind && matches(receipt.event),
  )
  assert.ok(index >= 0, `The runtime must record ${kind}.`)
  return index
}

export function observeTransientCandidate({
  chronologicalTrace: trace,
  origin,
  cut,
  observerGeneration,
}) {
  const oldIndex = lifecycleIndex(trace, 'begin', ({ generation }) => generation === observerGeneration)
  const previous = trace[oldIndex].event
  assert.ok(
    lifecycle(trace, 'root').some(({ instance }) => instance === previous.instance),
    'The observer resolves its optional provider as a root.',
  )
  const rebuiltIndex =
    cut +
    1 +
    lifecycleIndex(trace.slice(cut + 1), 'begin', ({ instance }) => instance === previous.instance)
  const rebuilt = trace[rebuiltIndex].event
  assert.ok(oldIndex < origin)
  assert.notEqual(rebuilt.generation, observerGeneration)
  assert.deepEqual(rebuilt.view, previous.view)
  assert.ok(
    lifecycle(trace.slice(oldIndex + 1, rebuiltIndex), 'request').every(
      ({ instance }) => instance !== previous.instance,
    ),
    'The rebuild has no management request on the observer.',
  )

  const placements = new Map(
    [...lifecycle(trace, 'root'), ...lifecycle(trace, 'spawn')].map(({ instance, component }) => [
      instance,
      component,
    ]),
  )
  const definitions = new Map(lifecycle(trace, 'declare').map((row) => [row.component, row]))
  const observer = definitions.get(placements.get(previous.instance))
  const optional = observer.dependencies.filter(([, , isOptional]) => isOptional)
  assert.equal(optional.length, 1)
  const [[lane]] = optional
  assert.ok(previous.view.every(([service]) => service !== lane))

  function providers(before) {
    const prefix = trace.slice(0, before)
    const visible = new Set(lifecycle(prefix, 'publish').map(({ generation }) => generation))
    for (const { generations } of lifecycle(prefix, 'close')) {
      for (const generation of generations) visible.delete(generation)
    }
    return lifecycle(prefix, 'begin').flatMap(({ instance, generation }) => {
      const provider = definitions.get(placements.get(instance))
      const priority = provider.provisions.find(([service]) => service === lane)?.[1]
      return visible.has(generation) && Number.isSafeInteger(priority) ? [[generation, priority]] : []
    })
  }

  const [first, invalidated, second, ...extra] = lifecycle(trace.slice(origin, cut), 'close')
  assert.deepEqual(extra, [])
  assert.equal(invalidated.generation, observerGeneration)
  const peers = [first.generation, second.generation]
  const choices = providers(origin)
  assert.deepEqual(
    choices.map(([generation]) => generation),
    peers,
  )
  assert.equal(choices[0][1], choices[1][1], 'The two providers tie on the observer lane.')
  assert.deepEqual(providers(oldIndex), choices)
  assert.deepEqual(providers(rebuiltIndex), [])
  assert.deepEqual(first.generations, [peers[0]])
  assert.deepEqual(second.generations, [peers[1]])

  return {
    previous,
    rebuilt,
    providerGenerations: peers,
    survivorAtObserverClose: peers[1],
  }
}

export async function runSpawnRestartEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineRealm, defineService, operation } =
    api
  const Store = defineService('causal startup store', { epoch: operation() })
  const Endpoint = defineService('causal startup endpoint', { read: callback() })
  const Leaf = defineComponent({ name: 'causal leaf', maxEffects: 0 }, () => {})
  const Branch = defineComponent({ name: 'causal branch', maxEffects: 2, children: [Leaf] }, (ctx) => {
    ctx.spawn(Leaf, undefined)
    ctx.spawn(Leaf, undefined)
  })
  const opened = new Map()
  const released = []
  const startupFailure = new Error('The first SQLite startup cannot publish.')
  let rejectStartup = true
  let attempts = 0
  const Owner = defineComponent(
    { name: 'causal owner', maxEffects: 5, children: [Branch], exports: [Store] },
    (ctx) => {
      const epoch = ++attempts
      ctx.spawn(Branch, undefined)
      ctx.spawn(Branch, undefined)
      ctx.start(async (startup) => {
        const connection = await startup.acquire({
          acquire() {
            const db = new DatabaseSync(':memory:')
            try {
              db.exec('CREATE TABLE startup (epoch INTEGER NOT NULL)')
              db.prepare('INSERT INTO startup VALUES (?)').run(epoch)
              opened.set(epoch, db)
              return db
            } catch (error) {
              db.close()
              throw error
            }
          },
          release(db) {
            assert.equal(db.prepare('SELECT epoch FROM startup').get().epoch, epoch)
            db.close()
            released.push(epoch)
          },
        })
        if (rejectStartup) throw startupFailure
        startup.provide(Store, {
          epoch: () => connection.prepare('SELECT epoch FROM startup').get().epoch,
        })
      })
    },
  )
  const Reader = defineComponent(
    { name: 'causal reader', requires: [Store], exports: [Endpoint], maxEffects: 2 },
    (ctx) => {
      ctx.provide(Endpoint)
      ctx.use(Endpoint).read((_request, scope) => scope.use(Store).epoch())
    },
  )
  const realm = defineRealm('causal SQLite')
  const runtime = createLifecycleRuntime({
    roots: [Owner, Reader].map((component) => ({ component, realm })),
    traceChronological: true,
  })
  const endpoint = runtime.bind(Endpoint, { realm })
  const reader = runtime.install(Reader, undefined, { realm })
  const owner = runtime.install(Owner, undefined, { realm })
  let failedTrace
  let recoveryTrace
  try {
    await runtime.settle()
    const { instances, cleanupFailures } = runtime.inspect()
    assert.deepEqual(
      instances.map(({ component, phase }) => [component, phase]),
      [
        ['causal reader', 'waiting'],
        ['causal owner', 'failed'],
      ],
    )
    assert.equal(instances[1].failure, startupFailure)
    assert.deepEqual(cleanupFailures, [])
    assert.deepEqual(await endpoint.read(undefined), { kind: 'absent' })
    assert.equal(attempts, 1)
    assert.deepEqual(released, [1])
    failedTrace = runtime.takeChronologicalTrace()

    rejectStartup = false
    await runtime.settle()
    assert.equal(attempts, 1)
    assert.deepEqual(runtime.takeChronologicalTrace(), [])

    await runtime.restart(owner)
    assert.equal(attempts, 2)
    assert.deepEqual(await endpoint.read(undefined), { kind: 'value', value: 2 })
    const active = runtime.inspect().instances
    assert.equal(active.length, 8)
    assert.ok(active.every(({ phase }) => phase === 'active'))
    assert.deepEqual(released, [1])
    recoveryTrace = runtime.takeChronologicalTrace()
  } finally {
    await runtime.dispose(owner)
    await runtime.dispose(reader)
  }

  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  assert.deepEqual([...opened.keys()], [1, 2])
  assert.deepEqual(released, [1, 2])
  for (const connection of opened.values()) assert.throws(() => connection.prepare('SELECT 1'))

  const trace = [...failedTrace, ...recoveryTrace]
  assert.equal(lifecycle(trace, 'realm-admit').length, 1)
  const spawned = lifecycle(trace, 'spawn')
  const begins = lifecycle(trace, 'begin')
  const [failedBegin] = lifecycle(failedTrace, 'begin')
  const [fault] = lifecycle(failedTrace, 'fault')
  const [request] = lifecycle(recoveryTrace, 'request')
  const [secondBegin] = lifecycle(recoveryTrace, 'begin')
  assert.equal(lifecycle(failedTrace, 'begin').length, 1)
  assert.equal(fault.generation, failedBegin.generation)
  assert.deepEqual(request, { kind: 'request', instance: failedBegin.instance, action: 'restart' })
  assert.equal(secondBegin.instance, failedBegin.instance)
  assert.notEqual(secondBegin.generation, failedBegin.generation)
  assert.deepEqual(secondBegin.view, failedBegin.view)
  assert.equal(begins.length, 9)
  assert.equal(spawned.length, 8)
  assert.equal(new Set(spawned.map(({ instance }) => instance)).size, spawned.length)
  const declarations = new Map(lifecycle(trace, 'declare').map((row) => [row.component, row]))
  const components = new Map(
    [...lifecycle(trace, 'root'), ...spawned].map(({ instance, component }) => [instance, component]),
  )
  const effectEntries = lifecycle(trace, 'effect')
  const budgetUses = new Map()
  for (const { instance, generation } of begins) {
    const component = declarations.get(components.get(instance))
    assert.ok(component)
    const ownSpawns = spawned.filter((row) => row.generation === generation)
    for (const [slot, spawn] of ownSpawns.entries()) {
      assert.equal(spawn.slot, slot)
      assert.ok(component.children.includes(spawn.component))
    }
    assert.ok(ownSpawns.length <= component.budget)
    const effects = effectEntries.filter((row) => row.generation === generation).length
    assert.ok(ownSpawns.length <= effects)
    budgetUses.set(generation, { budget: component.budget, spawned: ownSpawns.length })
  }
  const failedChildren = spawned.filter(({ generation }) => generation === failedBegin.generation)
  assert.equal(failedChildren.length, 2)
  for (const { instance } of failedChildren) {
    assert.ok(begins.every((begin) => begin.instance !== instance))
    assert.ok(lifecycle(failedTrace, 'remove').some((removed) => removed.instance === instance))
  }

  return {
    failedTrace,
    recoveryTrace,
    retirementTrace: runtime.takeChronologicalTrace(),
    budgetUses,
    failedChildren: failedChildren.length,
    released,
  }
}

function replaySteps(replay, commands) {
  const replies = replay(commands.join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(replies.length, commands.length)
  return replies.map(({ accepted }) => accepted)
}

function expectTape(replay, commands, note, final = true) {
  const accepted = replaySteps(replay, commands)
  const rejected = accepted.slice(0, -1).findIndex((result) => !result)
  assert.equal(rejected, -1, `${note}: rejected ${commands[rejected]}.`)
  assert.equal(accepted.at(-1), final, note)
}

export function verifyCausalGenerationEvidence(replay, scheduler, sqlite) {
  observeTransientCandidate(scheduler)
  const { failedTrace, recoveryTrace, retirementTrace, budgetUses, failedChildren } = sqlite
  const failed = failedTrace.map(wireChronological)
  const recovery = recoveryTrace.map(wireChronological)
  const retired = retirementTrace.map(wireChronological)
  expectTape(replay, [...failed, 'joint-complete'], 'The failed SQLite owner reaches a quiet endpoint')
  expectTape(
    replay,
    [...failed, ...recovery, ...retired, 'joint-complete'],
    'Actual restart and bounded descendant startup complete, then exactly retire',
  )

  const begin = lifecycleIndex(recoveryTrace, 'begin', () => true)
  const restart = lifecycleIndex(recoveryTrace, 'request', ({ action }) => action === 'restart')
  assert.ok(restart < begin)
  expectTape(
    replay,
    [...failed, ...recovery.slice(0, begin + 1).filter((_, index) => index !== restart)],
    'Removing only the management request refuses the next Begin at the same failed view',
    false,
  )

  const branch = lifecycle(recoveryTrace, 'spawn')[0].component
  const branchDeclaration = lifecycleIndex(
    failedTrace,
    'declare',
    ({ component }) => component === branch,
  )
  const saturated = [...failedTrace, ...recoveryTrace]
  saturated[branchDeclaration] = {
    kind: 'lifecycle',
    event: { ...saturated[branchDeclaration].event, budget: 1 },
  }
  const branchSpawn = lifecycle(recoveryTrace, 'spawn')[0]
  const branchBegin = lifecycle(recoveryTrace, 'begin').find(
    ({ instance }) => instance === branchSpawn.instance,
  )
  const branchEffects = saturated
    .map((receipt, index) => ({ receipt, index }))
    .filter(
      ({ receipt }) =>
        receipt.kind === 'lifecycle' &&
        receipt.event.kind === 'effect' &&
        receipt.event.generation === branchBegin.generation,
    )
  assert.equal(branchEffects.length, 2)
  expectTape(
    replay,
    saturated.slice(0, branchEffects[1].index + 1).map(wireChronological),
    'One fewer declared effect refuses an otherwise identical branch spawn sequence',
    false,
  )

  const spawned = [...budgetUses.values()].reduce((total, row) => total + row.spawned, 0)
  console.log(
    `Rocq causal generation evidence: equal root optional captures across a transient winner, ${spawned} spawns from ${budgetUses.size} generations, ${failedChildren} unbegun children, 2 causal probes refused.`,
  )
}
