import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { occurrence } from './source-anchor.mjs'

const scopeSites = {
  registration: ['ctx.use(Prompt).changed(() => {'],
  acquisition: ['ctx.acquire({'],
  driver: ['acquire: () => host.register(stableName(mode), mode)', '() => host.register'],
  driverBody: ['acquire: () => host.register(stableName(mode), mode)', 'host.register'],
}

function single(rows, predicate, description) {
  const matches = rows.filter(predicate)
  assert.equal(matches.length, 1, description)
  return matches[0]
}

function ordered(trace, events) {
  const indices = events.map((event) => trace.indexOf(event))
  assert.ok(
    indices.every((index, i) => index >= 0 && (!i || index > indices[i - 1])),
    indices.join(', '),
  )
  return indices
}

export function captureManagedPromptRollback({ trace, notified }, observation, row, source) {
  assert.equal(observation.file, row.file)
  const digest = createHash('sha256').update(source).digest('hex')
  assert.equal(observation.sourceDigest, digest)
  assert.match(observation.engineDigest, /^[\da-f]{64}$/)
  const at = (anchor, token) => occurrence(source, row.file, anchor, token)
  const sites = Object.fromEntries(
    Object.entries(scopeSites).map(([name, args]) => [name, at(...args)]),
  )
  sites.activation = at(row.anchor.text)
  const inside = (point, name, width) => {
    assert.equal(point?.file, sites[name].file)
    assert.equal(point.line, sites[name].line)
    assert.ok(point.column >= sites[name].column && point.column < sites[name].column + width)
  }
  const { events } = observation
  assert.ok(events.every((event, index) => !index || event.step === events[index - 1].step + 1))
  const sourceOwner = (id, mode) => (event) => event.value?.id === id && event.value?.mode === mode
  const observed = (kind, predicate = () => true) =>
    single(events, (event) => event.kind === kind && predicate(event), kind)
  const raw = (kind, generation) =>
    single(
      trace,
      (event) => event.kind === kind && event.generation === generation,
      `${kind} for ${generation}`,
    )
  const own = trace.filter(({ kind }) => kind === 'own')
  assert.deepEqual(
    events.filter(({ kind }) => kind === 'managed-owned').map(({ value }) => value),
    own,
  )
  function enroll(id, mode) {
    const start = observed('managed-registration', sourceOwner(id, mode))
    const receipt = events[events.indexOf(start) + 1]
    assert.equal(receipt.kind, 'managed-owned')
    assert.equal(receipt.value.resource, 'registry')
    inside(start.at, 'registration', 'ctx.use(Prompt).changed'.length)
    inside(receipt.authoredStack[0], 'registration', 'ctx.use(Prompt).changed'.length)
    return { start, receipt }
  }
  function cleanup(generation, token) {
    const undo = single(
      trace,
      (event) => event.kind === 'undo' && event.generation === generation && event.token === token,
      'exact undo for owned token',
    )
    const claim = single(
      trace,
      (event) => event.kind === 'claim' && event.generation === generation && event.token === token,
      'exact claim for owned token',
    )
    return { claim, undo }
  }

  const enrollment = enroll('failed', 'main')
  const acquisition = observed('managed-acquisition', sourceOwner('failed', 'main'))
  const hostFailure = observed('host-collision')
  const driver = observed(
    'managed-driver',
    ({ step }) => acquisition.step < step && step < hostFailure.step,
  )
  const runtimeFault = observed('managed-fault')
  assert.deepEqual(hostFailure.value, { name: 'mode-ptc', body: 'main', occupied: true })
  assert.equal(runtimeFault.value.message, 'Prompt section already exists: mode-ptc')
  inside(acquisition.at, 'acquisition', 'ctx.acquire'.length)
  inside(driver.at, 'driverBody', 'host.register'.length)
  inside(hostFailure.authoredStack[1], 'driverBody', 'host.register'.length)
  inside(hostFailure.authoredStack[2], 'acquisition', 'ctx.acquire'.length)
  ordered(events, [
    enrollment.start,
    enrollment.receipt,
    acquisition,
    driver,
    hostFailure,
    runtimeFault,
  ])

  const losing = single(
    own,
    (record) => record.token === enrollment.receipt.value.token,
    'failed registration token',
  )
  const { generation } = losing
  assert.equal(runtimeFault.value.generation, generation)
  const begin = raw('begin', generation)
  assert.equal(runtimeFault.value.instance, begin.instance)
  assert.deepEqual(begin.view, [losing.binding])
  const fault = raw('fault', generation)
  const close = raw('close', generation)
  const clean = raw('clean', generation)
  const finish = raw('finish', generation)
  const removed = single(
    trace,
    (event) => event.kind === 'remove' && event.instance === begin.instance,
    'removed failed instance',
  )
  const { claim, undo } = cleanup(generation, losing.token)
  assert.deepEqual(
    own.filter((record) => record.generation === generation),
    [losing],
    'The failed driver must not receive an ownership token.',
  )
  assert.ok(!trace.some((record) => record.kind === 'publish' && record.generation === generation))
  assert.deepEqual(close.generations, [generation])
  const effects = trace.filter(
    (event) =>
      event.generation === generation && (event.kind === 'effect' || event.kind === 'effect-end'),
  )
  assert.deepEqual(
    effects.map(({ kind, successful }) => [kind, successful]),
    [
      ['effect', undefined],
      ['effect-end', true],
      ['effect', undefined],
      ['effect-end', false],
    ],
  )

  const selected = single(trace, ({ kind }) => kind === 'select', 'prompt notification selection')
  assert.ok(
    !selected.registrations.includes(losing.token),
    'A rolled-back registration must not be selected.',
  )
  const route = single(
    trace,
    (event) => event.kind === 'route' && event.request === selected.request,
    'notification route',
  )
  assert.equal(route.mode, 'broadcast')
  assert.equal(route.result, 'value')
  assert.deepEqual(losing.binding, [route.service, route.generation])
  assert.deepEqual(notified, [
    ['after-collision', 'main'],
    ['after-collision', 'detail'],
  ])
  assert.deepEqual(
    events.filter(({ kind }) => kind === 'managed-notified').map(({ value }) => [value.id, value.mode]),
    notified,
  )
  const survivors = notified.map(([id, mode]) => {
    const sourceRegistration = enroll(id, mode)
    const registration = single(
      own,
      (event) => event.token === sourceRegistration.receipt.value.token,
      'authored surviving registration',
    )
    assert.notEqual(registration.generation, generation)
    assert.deepEqual(registration.binding, losing.binding)
    assert.equal(registration.position, selected.position)
    const established = raw('publish', registration.generation)
    const call = single(
      trace,
      (event) =>
        event.kind === 'call' &&
        event.request === selected.request &&
        event.registration === registration.token,
      'admitted surviving callback',
    )
    assert.equal(call.owner, registration.generation)
    assert.equal(call.registry, route.generation)
    assert.ok(call.pins.includes(registration.generation))
    assert.ok(call.pins.includes(route.generation))
    const ack = single(
      trace,
      (event) => event.kind === 'ack' && event.call === call.call,
      'surviving callback acknowledgment',
    )
    const retire = raw('close', registration.generation)
    assert.ok(retire.generations.includes(registration.generation))
    const resource = single(
      own,
      (event) => event.generation === call.owner && event.resource === 'sync-resource',
      'surviving resource lease',
    )
    const resourceCleanup = cleanup(call.owner, resource.token)
    const registrationCleanup = cleanup(call.owner, registration.token)
    ordered(trace, [
      registration,
      resource,
      established,
      selected,
      call,
      ack,
      retire,
      resourceCleanup.claim,
      resourceCleanup.undo,
      registrationCleanup.claim,
      registrationCleanup.undo,
    ])
    return {
      sourceRegistration,
      registration,
      established,
      call,
      ack,
      retire,
      resource,
      resourceCleanup,
      registrationCleanup,
    }
  })
  assert.equal(
    new Set(survivors.map(({ registration }) => registration.generation)).size,
    survivors.length,
  )
  assert.deepEqual(
    selected.registrations,
    survivors.map(({ registration }) => registration.token),
  )
  const indices = ordered(trace, [
    begin,
    effects[0],
    losing,
    ...effects.slice(1),
    fault,
    close,
    clean,
    claim,
    undo,
    finish,
    removed,
    route,
    selected,
  ])
  return {
    sourceDigest: digest,
    engineDigest: observation.engineDigest,
    sites,
    failed: {
      begin,
      enrollment,
      losing,
      acquisition,
      driver,
      hostFailure,
      effects,
      runtimeFault,
      fault,
      close,
      clean,
      claim,
      undo,
      finish,
      removed,
      indices,
    },
    selection: { route, selected, survivors },
  }
}

export function checkManagedPromptMutations(prompt, observation, row, source, captured) {
  const { losing, undo } = captured.failed
  const { selected, survivors } = captured.selection
  const alterations = [
    {
      name: 'select the rolled-back registration',
      original: selected,
      changed: { ...selected, registrations: [losing.token, ...selected.registrations.slice(1)] },
      refusal: /rolled-back registration must not be selected/,
    },
    {
      name: 'undo a different surviving registration',
      original: undo,
      changed: { ...undo, token: survivors[0].registration.token },
      refusal: /exact undo for owned token/,
    },
  ]
  return alterations.map(({ name, original, changed, refusal }) => {
    const index = prompt.trace.indexOf(original)
    assert.ok(index >= 0)
    const trace = prompt.trace.with(index, changed)
    assert.throws(
      () => captureManagedPromptRollback({ ...prompt, trace }, observation, row, source),
      refusal,
    )
    return { name, index, change: changed, rejected: true }
  })
}
