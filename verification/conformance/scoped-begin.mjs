import assert from 'node:assert/strict'
import { wireDirectLifecycle } from './direct-lifecycle.mjs'

const list = (values) => (values.length ? values.join(',') : '-')

function startupRows(prefix) {
  const rows = new Map()
  const components = new Map()
  const attempts = new Map()
  const put = (event, instruction) => {
    const attempt = attempts.get(event.generation)
    assert.ok(attempt, 'An observed startup effect needs a generation.')
    attempt.body.push(instruction)
  }
  for (const event of prefix) {
    switch (event.kind) {
      case 'declare':
        rows.set(event.component, { declaration: event })
        break
      case 'root':
        components.set(event.instance, event.component)
        break
      case 'begin':
        attempts.set(event.generation, { component: components.get(event.instance), body: [] })
        break
      case 'provide':
        put(event, `p:${event.service}`)
        break
      case 'spawn':
        put(event, `s:${event.component}`)
        components.set(event.instance, event.component)
        break
      case 'publish': {
        const { component, body } = attempts.get(event.generation)
        const row = rows.get(component)
        if (row.body)
          assert.deepEqual(body, row.body, 'The published prefix uses one body per declaration.')
        else row.body = body
        attempts.delete(event.generation)
        break
      }
    }
  }
  assert.equal(attempts.size, 0, 'The chosen prefix ends after publication.')
  return rows
}

function rowWire({ declaration, body }) {
  const [, component, budget, requirements, provisions, children] =
    wireDirectLifecycle(declaration).split(' ')
  return `row ${component} ${budget} ${requirements} ${provisions} ${children} ${list(body ?? [])}`
}

function checkedReplies(replay, rows, commands) {
  const replies = replay([...rows, ...commands.map(({ command }) => command)].join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(replies.length, commands.length)
  for (const [index, { command, expected }] of commands.entries()) {
    assert.deepEqual(replies[index], expected, `Scoped startup prefix step ${index + 1} (${command})`)
  }
}

function shadowSchedule(prefix, probes) {
  const instances = new Map()
  const generations = new Map()
  const bindings = new Map()
  const commands = []
  const accepted = { accepted: true }
  let next = 0
  function fiber(instance) {
    const row = instances.get(instance)
    assert.ok(row)
    commands.push({ command: `fiber ${instance}`, expected: { observation: { ...row } } })
  }
  for (const event of prefix) {
    for (const probe of probes.get(event) ?? []) {
      commands.push({ command: wireDirectLifecycle(probe), expected: { accepted: false } })
    }
    commands.push({ command: wireDirectLifecycle(event), expected: accepted })
    switch (event.kind) {
      case 'root':
        instances.set(event.instance, { fiber: next++, scope: [['root', event.root]], view: [] })
        fiber(event.instance)
        break
      case 'spawn': {
        const parent = generations.get(event.generation)
        const scope = [['spawn', event.slot], ...instances.get(parent).scope]
        instances.set(event.instance, { fiber: next++, scope, view: [] })
        fiber(event.instance)
        break
      }
      case 'begin': {
        generations.set(event.generation, event.instance)
        const row = instances.get(event.instance)
        row.view = event.view.map(([service, generation]) => {
          const provider = instances.get(generations.get(generation))
          const provision = bindings.get(generation)?.get(service)
          assert.ok(provider && Number.isInteger(provision), 'A selected provider has a scoped PID.')
          return [provider.scope, service, provision]
        })
        fiber(event.instance)
        break
      }
      case 'provide': {
        const owned = bindings.get(event.generation) ?? new Map()
        bindings.set(event.generation, owned)
        owned.set(event.service, next)
        commands.push({
          command: `binding ${event.generation} ${event.service}`,
          expected: { observation: next++ },
        })
        break
      }
      case 'publish':
        fiber(generations.get(event.generation))
        break
    }
  }
  return { commands, instances, bindings }
}

function verifyStaleInheritedBegin(replay, { scopedPrefix, initial }) {
  const {
    router,
    fallback,
    provider,
    sites: [{ root, middle }],
  } = initial
  const declarations = scopedPrefix.filter(({ kind }) => kind === 'declare')
  const setup = (instance) =>
    scopedPrefix.filter(
      (event) =>
        event.generation === instance.generation ||
        (event.kind === 'root' && event.instance === instance.instance),
    )
  const inheritFallback = (event) =>
    event.kind !== 'begin'
      ? event
      : {
          ...event,
          view: event.view.map(([service, generation]) => [
            service,
            generation === provider.generation ? fallback.generation : generation,
          ]),
        }
  const attemptedChild = inheritFallback(setup(middle).find(({ kind }) => kind === 'begin'))
  const stalePrefix = [
    ...declarations,
    ...setup(router),
    ...setup(fallback),
    ...setup(root).map(inheritFallback),
    ...setup(provider),
  ]
  checkedReplies(
    replay,
    [],
    [
      ...stalePrefix.map((event) => ({
        command: wireDirectLifecycle(event),
        expected: { accepted: true },
      })),
      { command: wireDirectLifecycle(attemptedChild), expected: { accepted: false } },
    ],
  )
}

export function verifyScopedBegin(replay, directReplay, evidence) {
  const { scopedPrefix, initial } = evidence
  verifyStaleInheritedBegin(directReplay, evidence)
  const rows = startupRows(scopedPrefix)
  const probes = new Map()
  function refuse(event, altered) {
    assert.ok(event)
    probes.set(event, [...(probes.get(event) ?? []), altered])
  }

  const [firstProvide, secondProvide] = scopedPrefix.filter(
    (event) => event.kind === 'provide' && event.generation === initial.provider.generation,
  )
  assert.notEqual(firstProvide.service, secondProvide.service)
  refuse(firstProvide, { ...firstProvide, service: secondProvide.service })

  const { root, middle, leaf } = initial.sites[0]
  const begin = scopedPrefix.find(
    (event) => event.kind === 'begin' && event.generation === leaf.generation,
  )
  assert.ok(begin)
  assert.equal(
    begin.view.filter(([, generation]) => generation === initial.provider.generation).length,
    2,
  )
  for (const [from, to] of [
    [initial.provider.generation, initial.fallback.generation],
    [middle.generation, root.generation],
  ]) {
    assert.ok(begin.view.some(([, generation]) => generation === from))
    refuse(begin, {
      ...begin,
      view: begin.view.map(([name, generation]) => [name, generation === from ? to : generation]),
    })
  }

  const { commands, instances, bindings } = shadowSchedule(scopedPrefix, probes)
  const mounted = initial.sites.flatMap(({ root, middle, leaf }) => [root, middle, leaf])
  for (const { instance, scope } of mounted) assert.deepEqual(instances.get(instance).scope, scope)
  assert.notEqual(
    instances.get(initial.sites[0].root.instance).fiber,
    instances.get(initial.sites[1].root.instance).fiber,
  )
  assert.equal(new Set(bindings.get(initial.provider.generation).values()).size, 2)
  checkedReplies(replay, [...rows.values()].map(rowWire), commands)

  const mountedRoot = scopedPrefix.find(
    (event) => event.kind === 'root' && event.instance === root.instance,
  )
  const template = rows.get(mountedRoot.component)
  const declaration = {
    ...template.declaration,
    dependencies: template.declaration.dependencies.map(([name, local], index) => [
      name,
      local,
      index === 0,
    ]),
  }
  checkedReplies(
    replay,
    [rowWire({ ...template, declaration })],
    [{ command: wireDirectLifecycle(declaration), expected: { accepted: false } }],
  )

  const begins = scopedPrefix.filter(({ kind }) => kind === 'begin').length
  console.log(
    `Rocq Scoped startup bridge: ${begins} LBegin views, ${scopedPrefix.length} direct events, 4 refused bridge probes and 1 stale direct Begin refusal.`,
  )
}
