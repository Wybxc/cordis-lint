import assert from 'node:assert/strict'
import { alignPhysicalCatalogs } from './catalog-physical-names.mjs'
import { wireDirectLifecycle } from './direct-lifecycle.mjs'
import { lexicalRank, projectLexicalRealm } from './lexical-realm-projection.mjs'

const list = (values) => (values.length ? values.join(',') : '-')
const jointOnly = ({ kind }) =>
  kind === 'invocation' ||
  kind === 'startup' ||
  kind === 'projection' ||
  kind === 'projection-observe' ||
  kind === 'snapshot-seal' ||
  kind === 'snapshot-read' ||
  kind === 'realm' ||
  kind === 'lane' ||
  kind === 'realm-placement' ||
  kind === 'realm-admit' ||
  kind === 'ordered-enter' ||
  kind === 'ordered-discard' ||
  kind === 'ordered-next'

function structuralRows(trace, sourceWords) {
  const rows = new Map()
  const components = new Map()
  const attempts = new Map()
  const interrupted = []
  const put = (event, instruction) => {
    const attempt = attempts.get(event.generation)
    assert.ok(attempt, 'An observed startup effect needs a generation.')
    attempt.body.push(instruction)
  }
  for (const event of trace) {
    switch (event.kind) {
      case 'declare':
        rows.set(event.component, { declaration: event, ...sourceWords?.get(event.component) })
        break
      case 'root':
        components.set(event.instance, event.component)
        break
      case 'begin':
        attempts.set(event.generation, { component: components.get(event.instance), body: [] })
        break
      case 'provide':
      case 'startup-provide':
        put(event, `p:${event.service}`)
        break
      case 'spawn':
        put(event, `s:${event.component}`)
        components.set(event.instance, event.component)
        break
      case 'publish':
      case 'fault': {
        const { component, body } = attempts.get(event.generation)
        const row = rows.get(component)
        const fails = event.kind === 'fault'
        if (row.body) {
          assert.deepEqual(body, row.body, 'Observed generations use one structural body.')
          assert.equal(fails, row.fails, 'Each structural row has one terminal outcome.')
        } else {
          row.body = body
          row.fails = fails
        }
        attempts.delete(event.generation)
        break
      }
      case 'close':
        for (const generation of event.generations) {
          const prefix = attempts.get(generation)
          if (prefix) {
            interrupted.push(prefix)
            attempts.delete(generation)
          }
        }
        break
    }
  }
  assert.equal(attempts.size, 0, 'The checked trace supplies a body for each begun generation.')
  for (const { component, body } of interrupted) {
    const full = rows.get(component)?.body
    assert.ok(full, 'An interrupted generation needs an established complete body.')
    assert.deepEqual(body, full.slice(0, body.length), 'Interrupted work follows the same body.')
  }
  return rows
}

function rowWire({ declaration, body, fails }) {
  const [, component, budget, requirements, provisions, children] =
    wireDirectLifecycle(declaration).split(' ')
  return `row ${component} ${budget} ${requirements} ${provisions} ${children} ${list(body ?? [])} ${Number(Boolean(fails))}`
}

function checkedReplies(replay, rows, commands) {
  const replies = replay([...rows, ...commands.map(({ command }) => command)].join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(replies.length, commands.length)
  for (const [index, { command, expected }] of commands.entries()) {
    assert.deepEqual(replies[index], expected, `Scoped replay step ${index + 1} (${command})`)
  }
}

function shadowSchedule(trace, probes, failureCheckpoints = new Map()) {
  const optionalNames = new Map()
  const components = new Map()
  const instances = new Map()
  const generations = new Map()
  const bindings = new Map()
  const failures = new Map()
  const cleaningFailures = new Map()
  const queuedRestarts = new Set()
  const fullViews = new Map()
  const commands = []
  const accepted = { accepted: true }
  let next = 0
  function observe(command, observation) {
    commands.push({ command, expected: { observation } })
  }
  function fiber(instance) {
    const row = instances.get(instance)
    observe(`fiber ${instance}`, row ? { ...row } : null)
  }
  function liveBinding(instance, service, binding) {
    observe(`live-binding ${instance} ${service}`, binding)
  }
  function ownedBindings(generation, phase) {
    const instance = generations.get(generation)
    const row = instances.get(instance)
    assert.ok(row)
    for (const [service, pid] of bindings.get(generation) ?? []) {
      const binding =
        phase === 'finished' ? null : { fiber: row.fiber, pid, visible: phase === 'active' }
      liveBinding(instance, service, binding)
    }
  }
  for (const event of trace) {
    // The joint checker also handles the local invocation and startup ticket transitions.
    if (jointOnly(event)) continue
    for (const probe of probes.get(event) ?? []) {
      commands.push({ command: wireDirectLifecycle(probe), expected: { accepted: false } })
    }
    commands.push({ command: wireDirectLifecycle(event), expected: accepted })
    switch (event.kind) {
      case 'declare': {
        const optional = event.dependencies
          .filter(([, , isOptional]) => isOptional)
          .map(([name]) => name)
        if (optional.length) optionalNames.set(event.component, new Set(optional))
        break
      }
      case 'root':
        components.set(event.instance, event.component)
        instances.set(event.instance, { fiber: next++, scope: [['root', event.root]], view: [] })
        fiber(event.instance)
        break
      case 'spawn': {
        const parent = generations.get(event.generation)
        const scope = [['spawn', event.slot], ...instances.get(parent).scope]
        components.set(event.instance, event.component)
        instances.set(event.instance, { fiber: next++, scope, view: [] })
        fiber(event.instance)
        break
      }
      case 'begin': {
        generations.set(event.generation, event.instance)
        const row = instances.get(event.instance)
        const captured = event.view.map(([service, generation]) => {
          const provider = instances.get(generations.get(generation))
          const provision = bindings.get(generation)?.get(service)
          assert.ok(provider && Number.isInteger(provision), 'A selected provider has a scoped PID.')
          return [provider.scope, service, provision]
        })
        const optional = optionalNames.get(components.get(event.instance))
        if (optional) {
          fullViews.set(event.instance, captured)
          observe(`full-view ${event.instance}`, captured)
        }
        row.view = optional ? captured.filter(([, service]) => !optional.has(service)) : captured
        fiber(event.instance)
        observe(`failure-view ${event.instance}`, null)
        break
      }
      case 'provide':
      case 'startup-provide': {
        const owned = bindings.get(event.generation) ?? new Map()
        bindings.set(event.generation, owned)
        owned.set(event.service, next)
        const instance = generations.get(event.generation)
        liveBinding(instance, event.service, {
          fiber: instances.get(instance).fiber,
          pid: next,
          visible: false,
        })
        observe(`binding ${event.generation} ${event.service}`, next++)
        break
      }
      case 'publish':
        fiber(generations.get(event.generation))
        ownedBindings(event.generation, 'active')
        break
      case 'request':
        if (event.action === 'restart' && cleaningFailures.has(event.instance)) {
          queuedRestarts.add(cleaningFailures.get(event.instance))
        }
        break
      case 'fault': {
        const instance = generations.get(event.generation)
        const view = fullViews.get(instance) ?? instances.get(instance).view
        failures.set(event.generation, view)
        cleaningFailures.set(instance, event.generation)
        fiber(instance)
        ownedBindings(event.generation, 'draining')
        observe(`failure-view ${instance}`, view)
        break
      }
      case 'close':
        for (const generation of event.generations) {
          const instance = generations.get(generation)
          fiber(instance)
          ownedBindings(generation, 'draining')
          observe(`failure-view ${instance}`, failures.get(generation) ?? null)
          if (fullViews.has(instance)) observe(`full-view ${instance}`, fullViews.get(instance))
        }
        break
      case 'finish': {
        const instance = generations.get(event.generation)
        instances.get(instance).view = []
        fiber(instance)
        ownedBindings(event.generation, 'finished')
        const saved = queuedRestarts.delete(event.generation)
          ? null
          : (failures.get(event.generation) ?? null)
        observe(`failure-view ${instance}`, saved)
        cleaningFailures.delete(instance)
        if (fullViews.delete(instance)) observe(`full-view ${instance}`, null)
        break
      }
      case 'remove':
        instances.delete(event.instance)
        if (optionalNames.has(components.get(event.instance))) {
          observe(`full-view ${event.instance}`, null)
        }
        fiber(event.instance)
        observe(`failure-view ${event.instance}`, null)
        break
    }
    const checkpoint = failureCheckpoints.get(event)
    if (checkpoint) {
      const { instance, generation } = checkpoint
      assert.equal(generations.get(generation), instance)
      assert.ok(failures.has(generation))
      observe(`failure-view ${instance}`, failures.get(generation))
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

function scopedEndpointCommands(run) {
  const prefix = run.trace.slice(0, run.settled)
  const roots = new Map()
  for (const event of prefix) {
    if (event.kind === 'root') roots.set(event.instance, [event.root, event.component])
    else if (event.kind === 'remove') roots.delete(event.instance)
  }
  return {
    commands: shadowSchedule(prefix, new Map()).commands,
    roots: [...roots.values()].sort(([a], [b]) => a - b),
  }
}

function completeLexicalManifest(runs) {
  const rows = new Map()
  for (const { trace, sourceWords } of runs) {
    for (const [id, row] of structuralRows(trace, sourceWords)) {
      const previous = rows.get(id)
      if (previous) {
        assert.deepEqual(row.declaration, previous.declaration)
        if (row.body && previous.body) {
          assert.deepEqual(
            row.body,
            previous.body,
            'Each contextual component has one structural word.',
          )
          assert.equal(row.fails, previous.fails)
        }
      }
      if (!previous?.body || row.body) rows.set(id, row)
    }
  }
  const ordered = [...rows].sort(([a], [b]) => a - b)
  for (const [, row] of ordered) {
    assert.ok(row.body, 'Each contextual body needs an observed or sealed source word.')
  }
  return ordered
}

function checkLexicalEndpoints(replay, manifest, ranks, left, right, checkOptionals = false) {
  const accepted = { accepted: true }
  const premises = { totalProvision: true, rank: true, inheritedGlobals: true }
  const a = scopedEndpointCommands(left)
  const b = scopedEndpointCommands(right)
  assert.deepEqual(a.roots, b.roots)
  const zeroRanks = ranks
    .split(',')
    .map((entry) => entry.replace(/:[0-9]+$/, ':0'))
    .join(',')
  const endpoint = { certified: !checkOptionals, roots: a.roots }
  const fresh = checkOptionals
    ? [
        { command: 'endpoint-views', expected: { requiredQuiet: true, capturesFresh: true } },
        { command: 'optional-endpoint', expected: accepted },
      ]
    : []
  const agreement = checkOptionals ? 'agree-optional' : 'agree'
  checkedReplies(replay, manifest, [
    { command: `premises ${ranks}`, expected: premises },
    ...a.commands,
    { command: 'endpoint', expected: endpoint },
    ...fresh,
    { command: 'save-endpoint', expected: accepted },
    { command: 'reset', expected: accepted },
    ...b.commands,
    { command: 'endpoint', expected: endpoint },
    ...fresh,
    { command: `${agreement} ${ranks}`, expected: accepted },
    { command: `${agreement} ${zeroRanks}`, expected: { accepted: false } },
  ])
  return { commands: a.commands.length + b.commands.length, roots: a.roots.length }
}

export function verifyScopedLexicalAgreement(replay, dynamic, staticAssembly) {
  const [left, right] = projectLexicalRealm([dynamic, staticAssembly])
  const rows = (trace) =>
    [...structuralRows(trace)].sort(([a], [b]) => a - b).map(([, row]) => rowWire(row))
  const manifest = completeLexicalManifest([left, right]).map(([, row]) => rowWire(row))
  const ranks = lexicalRank(left.trace)
  const premises = { totalProvision: true, rank: true, inheritedGlobals: true }

  // The actual pinning/load traces succeed before renaming, but the same lexical
  // protocol names in unrelated branches violate the upstream global rank.
  const rawManifest = rows(dynamic.trace)
  const rawRanks = dynamic.trace
    .filter(({ kind }) => kind === 'declare')
    .map(({ component }) => `${component}:${component}`)
    .join(',')
  checkedReplies(replay, rawManifest, [
    { command: `premises ${rawRanks}`, expected: { ...premises, rank: false } },
  ])

  const { commands, roots } = checkLexicalEndpoints(replay, manifest, ranks, left, right)
  console.log(
    `Rocq Scoped lexical agreement: ${manifest.length} contextual rows, ${commands} checked commands and ${roots} retained roots.`,
  )
}

export function verifyScopedCatalogExtension(replay, dynamic, staticAssembly) {
  const { trace, beforeExtension, afterExtension } = dynamic
  assert.ok(beforeExtension > 0 && beforeExtension < afterExtension && afterExtension < dynamic.settled)
  assert.equal(
    trace.slice(beforeExtension, afterExtension).filter(({ kind }) => kind === 'realm-admit').length,
    1,
  )
  const [left, right] = projectLexicalRealm(alignPhysicalCatalogs([dynamic, staticAssembly]), {
    extend: true,
  })
  const final = completeLexicalManifest([left, right])
  const previous = completeLexicalManifest([{ trace: left.oldTrace, sourceWords: left.sourceWords }])
  const finalById = new Map(final)
  assert.equal(previous.length, left.oldComponents.size)
  for (const [id, row] of previous) {
    assert.ok(left.oldComponents.has(id))
    assert.equal(
      rowWire(row),
      rowWire(finalById.get(id)),
      'Catalog extension preserves the old row exactly.',
    )
    assert.ok(row.declaration.children.every((target) => left.oldComponents.has(target)))
    const children = row.body.filter((step) => step.startsWith('s:'))
    assert.ok(children.every((step) => left.oldComponents.has(Number(step.slice(2)))))
  }
  const prior = previous.map(([, row]) => rowWire(row))
  const manifest = final.map(([, row]) => rowWire(row))
  const extension = (rows, accepted) =>
    checkedReplies(
      replay,
      [...rows.map((row) => 'old-' + row), ...manifest],
      [{ command: 'catalog-extension', expected: { accepted } }],
    )
  extension(prior, true)
  const changed = prior[0].split(' ')
  changed[2] = String(Number(changed[2]) + 1)
  extension([changed.join(' '), ...prior.slice(1)], false)
  if (left.sourceWords) {
    const dormant = previous.findIndex(
      ([id, { body }]) => left.sourceWords.get(id)?.observed === false && body.length > 0,
    )
    assert.ok(dormant >= 0, 'The source fixture supplies an old body that never began.')
    const row = previous[dormant][1]
    const altered = rowWire({ ...row, body: row.body.slice(1) })
    extension(prior.with(dormant, altered), false)
  }
  const stagedChild = previous.flatMap(([, row]) => row.body).find((step) => step.startsWith('s:'))
  assert.ok(stagedChild, 'The old prefix includes a reachable declared child.')
  const removed = Number(stagedChild.slice(2))
  extension(
    prior.filter((row) => Number(row.split(' ')[1]) !== removed),
    false,
  )
  const { commands: prefix } = shadowSchedule(left.oldTrace, new Map())
  checkedReplies(replay, prior, prefix)
  checkedReplies(replay, manifest, prefix)
  const ranks = lexicalRank(left.trace)
  const checkOptionals = left.staleOptionalEndpoint !== undefined
  const { commands, roots } = checkLexicalEndpoints(
    replay,
    manifest,
    ranks,
    left,
    right,
    checkOptionals,
  )
  if (checkOptionals) {
    const stale = scopedEndpointCommands({ ...left, settled: left.staleOptionalEndpoint })
    const repaired = scopedEndpointCommands({ ...left, settled: left.repairedOptionalEndpoint })
    assert.deepEqual(repaired.roots, stale.roots)
    assert.ok(repaired.commands.length > stale.commands.length)
    checkedReplies(replay, manifest, [
      ...stale.commands,
      { command: 'endpoint-views', expected: { requiredQuiet: true, capturesFresh: false } },
      { command: 'optional-endpoint', expected: { accepted: false } },
      { command: 'save-endpoint', expected: { accepted: true } },
      ...repaired.commands.slice(stale.commands.length),
      { command: 'endpoint-views', expected: { requiredQuiet: true, capturesFresh: true } },
      { command: 'optional-endpoint', expected: { accepted: true } },
      { command: `agree-optional ${ranks}`, expected: { accepted: false } },
    ])
  }
  const kind = checkOptionals ? 'late catalog and full capture agreement' : 'late catalog agreement'
  console.log(
    `Rocq Scoped ${kind}: ${previous.length} old and ${final.length} final contextual rows, ${prefix.length} commands checked against both catalogs, ${commands} endpoint commands and ${roots} retained roots.`,
  )
}

export function verifyScopedRealmProjection(replay, trace) {
  const rows = [...structuralRows(trace).values()].map(rowWire)
  const { commands } = shadowSchedule(trace, new Map())
  checkedReplies(replay, rows, commands)
  console.log(
    `Rocq Scoped Realm projection: ${rows.length} physical rows and ${commands.length} checked commands.`,
  )
}

export function verifyScopedBegin(replay, directReplay, evidence) {
  const { scopedPrefix, initial } = evidence
  verifyStaleInheritedBegin(directReplay, evidence)
  const rows = structuralRows(scopedPrefix)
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

  const { commands: handover } = shadowSchedule(evidence.trace, new Map())
  checkedReplies(replay, [...structuralRows(evidence.trace).values()].map(rowWire), handover)
  const begins = scopedPrefix.filter(({ kind }) => kind === 'begin').length
  console.log(
    `Rocq Scoped startup and handover: ${begins} initial LBegin views, ${evidence.trace.length} direct events through replacement and teardown, 4 refused bridge probes and 1 stale direct Begin refusal.`,
  )
}

export function verifyScopedRetirement(replay, { leaf, held, nested, cut, unbegun }) {
  let refused = 0
  function run(trace, probes) {
    const { commands, ...expected } = shadowSchedule(trace, probes)
    checkedReplies(replay, [...structuralRows(trace).values()].map(rowWire), commands)
    for (const rejected of probes.values()) refused += rejected.length
    return expected
  }

  const { initial, restarted, reused } = leaf.checkpoints
  const [old, replacement, newInstance] = [initial, restarted, reused].map(
    ({ instances }) => instances[0],
  )
  const reuse = leaf.trace.find(
    (event) => event.kind === 'root' && event.instance === newInstance.instance,
  )
  const remove = leaf.trace.find((event) => event.kind === 'remove' && event.instance === old.instance)
  assert.ok(reuse && remove)
  const leafRun = run(leaf.trace, new Map([[remove, [reuse]]]))
  const pids = [old, replacement, newInstance].flatMap(({ generation }) =>
    leaf.services.map((service) => leafRun.bindings.get(generation).get(service)),
  )
  assert.equal(new Set(pids).size, pids.length, 'Restart and slot reuse allocate fresh scoped PIDs.')

  const ack = held.trace.find((event) => event.kind === 'ack' && event.call === held.heldCall.call)
  const consumerFinish = held.trace.find(
    (event) => event.kind === 'finish' && event.generation === held.consumer.generation,
  )
  const providerClean = held.trace.find(
    (event) => event.kind === 'clean' && event.generation === held.provider.generation,
  )
  assert.ok(ack && consumerFinish && providerClean)
  run(
    held.trace,
    new Map([
      [ack, [providerClean]],
      [consumerFinish, [providerClean]],
    ]),
  )

  const nestedClose = nested.trace[nested.firstClose]
  run(
    nested.trace,
    new Map([[nestedClose, [{ ...nestedClose, generations: nestedClose.generations.slice(0, -1) }]]]),
  )

  const fallbackBegin = cut.trace[cut.checkpoints.fallbackBegin]
  const [[service]] = fallbackBegin.view
  run(
    cut.trace,
    new Map([[fallbackBegin, [{ ...fallbackBegin, view: [[service, cut.old.child.generation]] }]]]),
  )

  const childRemoval = unbegun.trace[unbegun.checkpoints.childRemoval]
  run(
    unbegun.trace,
    new Map([
      [unbegun.trace[unbegun.checkpoints.ancestorClose], [childRemoval]],
      [childRemoval, [unbegun.trace[unbegun.checkpoints.ancestorClean]]],
    ]),
  )

  const count = [leaf, held, nested, cut, unbegun].reduce((total, item) => total + item.trace.length, 0)
  console.log(
    `Rocq Scoped retirement: ${count} direct events, ${pids.length} fresh PIDs across restart and slot reuse, ${refused} refused retirement probes.`,
  )
}

export function verifyScopedEndpointAgreement(replay, dynamic) {
  const accepted = { accepted: true }
  const refused = { accepted: false }
  const rows = structuralRows(dynamic.trace)
  const orderedRows = (manifest) =>
    [...manifest.values()].sort(
      (left, right) => left.declaration.component - right.declaration.component,
    )
  const wireRows = orderedRows(rows).map(rowWire)
  for (const run of [dynamic.static, dynamic.changed]) {
    assert.deepEqual(
      orderedRows(structuralRows(run.modelTrace)).map(rowWire),
      wireRows,
      'Each comparison must use the same numeric declarations and structural bodies.',
    )
  }

  const [, fallback] = dynamic.rootManifest[0]
  const [, parent] = dynamic.rootManifest[1]
  const [, holder] = dynamic.rootManifest[2]
  const [, probe] = dynamic.rootManifest[3]
  const child = dynamic.trace.find(
    (event) => event.kind === 'spawn' && event.generation === dynamic.old.parent.generation,
  )
  assert.ok(child)
  // A candidate rank is supplied as a witness. Rocq checks all upstream edges.
  const ranks = `${fallback}:0,${parent}:0,${holder}:1,${probe}:2,${child.component}:1`
  const wrongRanks = `${fallback}:0,${parent}:0,${holder}:1,${probe}:1,${child.component}:1`
  const agreement = `agree ${ranks}`
  const validPremises = { totalProvision: true, rank: true, inheritedGlobals: true }
  const ready = (run) => ({ certified: true, roots: run.rootManifest })
  function project(trace) {
    // Invocation scopes are checked by the joint replay of the complete trace.
    return trace
      .filter((event) => !jointOnly(event))
      .map((event) => ({ command: wireDirectLifecycle(event), expected: accepted }))
  }

  const early = dynamic.checkpoints.fallbackRoute + 1
  const during = { certified: false, roots: dynamic.rootManifest }
  checkedReplies(replay, wireRows, [
    { command: `premises ${ranks}`, expected: validPremises },
    { command: `premises ${wrongRanks}`, expected: { ...validPremises, rank: false } },
    ...project(dynamic.static.modelTrace.slice(0, dynamic.static.settled)),
    { command: 'endpoint', expected: ready(dynamic.static) },
    { command: 'save-endpoint', expected: accepted },
    { command: 'reset', expected: accepted },
    ...project(dynamic.trace.slice(0, early)),
    { command: 'endpoint', expected: during },
    { command: agreement, expected: refused },
    ...project(dynamic.trace.slice(early, dynamic.settled)),
    { command: 'endpoint', expected: ready(dynamic) },
    { command: agreement, expected: accepted },
    { command: `agree ${wrongRanks}`, expected: refused },
    { command: 'reset', expected: accepted },
    ...project(dynamic.changed.modelTrace.slice(0, dynamic.changed.settled)),
    { command: 'endpoint', expected: ready(dynamic.changed) },
    { command: agreement, expected: refused },
  ])

  checkedReplies(
    replay,
    [...rows.entries()].map(([component, row]) =>
      rowWire(component === fallback ? { ...row, body: [] } : row),
    ),
    [{ command: `premises ${ranks}`, expected: { ...validPremises, totalProvision: false } }],
  )
  console.log(
    `Rocq Scoped endpoint agreement: dynamic replacement and static assembly agree at ${dynamic.rootManifest.length} roots; refused an open retirement, different root identity, incorrect rank, and missing provision.`,
  )
}

export function verifyScopedFailure(replay, scenarios) {
  const accepted = { accepted: true }
  const refused = { accepted: false }
  let eventCount = 0
  let refusalCount = 0
  for (const { trace, attempts, checkpoints } of Object.values(scenarios)) {
    const rows = structuralRows(trace)
    const [first, retry] = attempts
    const initialEffect = trace.find(
      (event) => event.kind === 'effect' && event.generation === first.generation,
    )
    assert.ok(initialEffect)
    const probes = new Map([
      [initialEffect, [trace[first.fault]]],
      [trace[first.fault], [{ kind: 'publish', generation: first.generation }]],
      [trace[checkpoints.unchanged.after], [{ ...trace[retry.begin], view: trace[first.begin].view }]],
    ])
    const { commands } = shadowSchedule(trace, probes)
    checkedReplies(replay, [...rows.values()].map(rowWire), commands)
    eventCount += trace.length
    refusalCount += probes.size
  }
  console.log(
    `Rocq Scoped failure replay: ${eventCount} direct events across ${Object.keys(scenarios).length} retry paths, ${refusalCount} refused probes.`,
  )
}

export function verifyScopedFailureRecovery(replay, restart) {
  const accepted = { accepted: true }
  const rows = structuralRows(restart.trace)
  const provider = restart.trace.find(
    (event) => event.kind === 'root' && event.instance === restart.oldProvider.instance,
  )
  const failed = restart.trace.find(
    (event) => event.kind === 'root' && event.instance === restart.consumer,
  )
  assert.ok(provider && failed)
  const providerRow = rows.get(provider.component)
  assert.deepEqual(
    [...structuralRows(restart.assembly.trace).values()].map(rowWire),
    [rowWire(providerRow)],
    'The clean assembly installs the same surviving provider declaration.',
  )

  const project = (trace) => shadowSchedule(trace, new Map()).commands
  const { retried, recovered } = restart.checkpoints
  const roots = [[provider.root, provider.component]]
  const ranks = `${provider.component}:0,${failed.component}:1`
  checkedReplies(replay, [...rows.values()].map(rowWire), [
    ...project(restart.assembly.trace.slice(0, restart.assembly.settled)),
    { command: 'endpoint', expected: { certified: true, roots } },
    { command: 'save-endpoint', expected: accepted },
    { command: 'reset', expected: accepted },
    ...project(restart.trace.slice(0, recovered.after)),
    { command: 'endpoint', expected: { certified: true, roots } },
    { command: `agree ${ranks}`, expected: accepted },
  ])
  checkedReplies(replay, [...rows.values()].map(rowWire), [
    ...project(restart.trace.slice(0, retried.after)),
    {
      command: 'endpoint',
      expected: { certified: false, roots: [...roots, [failed.root, failed.component]] },
    },
  ])
  console.log(
    'Rocq Scoped failure recovery: removing the failed root restores certified agreement with a fresh assembly of the surviving provider.',
  )
}

export function verifyScopedSupersededFailure(replay, { trace, attempts }) {
  const [obsolete] = attempts
  const pending = trace.find(
    (event, index) =>
      index > obsolete.close &&
      event.kind === 'startup-done' &&
      event.generation === obsolete.generation,
  )
  assert.ok(pending)
  const probes = new Map([
    [trace[obsolete.close], [{ kind: 'fault', generation: obsolete.generation }]],
    [pending, [{ kind: 'clean', generation: obsolete.generation }]],
  ])
  const { commands } = shadowSchedule(trace, probes)
  checkedReplies(replay, [...structuralRows(trace).values()].map(rowWire), commands)
  console.log(
    `Rocq Scoped superseded startup: ${trace.length} direct events; obsolete rejection leaves no failure view, and the current rejection retains its exact view.`,
  )
}

export function verifyScopedOptional(replay, root, inherited, reentrant) {
  for (const { trace, begins, searchService } of [root, inherited]) {
    const present = begins[1]
    const tied = begins[3]
    const incumbent = present.view.find(([service]) => service === searchService)
    assert.ok(incumbent)
    assert.ok(tied.view.every(([service]) => service !== searchService))
    const probes = new Map([
      [present, [{ ...present, view: present.view.filter(([service]) => service !== searchService) }]],
      [tied, [{ ...tied, view: [...tied.view, incumbent] }]],
    ])
    const { commands } = shadowSchedule(trace, probes)
    checkedReplies(replay, [...structuralRows(trace).values()].map(rowWire), [
      ...commands,
      { command: 'endpoint', expected: { certified: false, roots: [] } },
    ])
  }
  const spawn = reentrant.find(({ kind }) => kind === 'spawn')
  const child = reentrant.find((event) => event.kind === 'begin' && event.instance === spawn.instance)
  const parent = reentrant.find(
    (event) => event.kind === 'begin' && event.generation === spawn.generation,
  )
  const [clock] = reentrant.find(
    (event) => event.kind === 'declare' && event.component === spawn.component,
  ).dependencies[0]
  const captured = parent.view.find(([name]) => name === clock)
  const alternative = reentrant.find(
    (event) => event.kind === 'provide' && event.service === clock && event.generation !== captured[1],
  )
  assert.ok(alternative)
  const { commands } = shadowSchedule(
    reentrant,
    new Map([[child, [{ ...child, view: [[clock, alternative.generation]] }]]]),
  )
  checkedReplies(replay, [...structuralRows(reentrant).values()].map(rowWire), commands)
  console.log(
    `Rocq Scoped optional replay: ${root.trace.length + inherited.trace.length + reentrant.length} direct events; HTTP and inherited captures, reentrant absence despite a live alternative, 5 refused view probes.`,
  )
}

export function verifyScopedPendingFailureRestart(replay, evidence) {
  const { trace, firstUndo, firstFinish, secondBegin } = evidence
  const probes = new Map([
    [trace[firstUndo], [trace[firstFinish]]],
    [trace[firstFinish], [trace[secondBegin]]],
  ])
  const { commands } = shadowSchedule(trace, probes)
  checkedReplies(replay, [...structuralRows(trace).values()].map(rowWire), commands)
  console.log(
    `Rocq Scoped restart during failed cleanup: ${trace.length} direct events and 2 refused early transitions.`,
  )
}

export function verifyScopedOptionalFailure(replay, evidence) {
  const { trace, checkpoints, attempts, failures, required, consumer } = evidence
  const probe = (begin, view) => ({ ...begin, view })
  const probes = new Map([
    [attempts[1], [probe(attempts[1], [required])]],
    [attempts[2], [probe(attempts[2], attempts[1].view)]],
    [attempts[3], [probe(attempts[3], attempts[2].view)]],
    [trace[failures[2].finish], [probe(attempts[3], attempts[2].view)]],
    [trace[checkpoints.unchangedByLowerPublish.after], [probe(attempts[3], attempts[2].view)]],
    [trace[checkpoints.unchangedTie.after], [probe(attempts[4], [required])]],
  ])
  const observations = new Map(
    Object.values(checkpoints).map(({ after, generation }) => [
      trace[after - 1],
      { instance: consumer, generation },
    ]),
  )
  const { commands } = shadowSchedule(trace, probes, observations)
  checkedReplies(replay, [...structuralRows(trace).values()].map(rowWire), commands)
  console.log(
    `Rocq Scoped optional failure: ${trace.length} direct events, ${failures.length} complete saved views, ${observations.size} settled checks and 6 refused retry probes.`,
  )
}

export function verifyScopedOptionalSupersededFailure(replay, evidence) {
  const { trace, obsolete, current } = evidence
  const obsoleteBegin = trace[obsolete.begin]
  const currentBegin = trace[current.begin]
  assert.equal(obsoleteBegin.instance, currentBegin.instance)
  const probes = new Map([
    [trace[obsolete.close], [{ kind: 'fault', generation: obsolete.generation }]],
    [currentBegin, [{ ...currentBegin, view: obsoleteBegin.view }]],
  ])
  const { commands } = shadowSchedule(trace, probes)
  checkedReplies(replay, [...structuralRows(trace).values()].map(rowWire), commands)
  console.log(
    `Rocq Scoped optional superseded startup: ${trace.length} direct events; obsolete attempt diverts with no saved failure, replacement saves its complete view, 2 refused probes.`,
  )
}
