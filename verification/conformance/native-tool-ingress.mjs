import assert from 'node:assert/strict'
import { checkReplay, wireDirectLifecycle } from './direct-lifecycle.mjs'
import {
  ingressCaptureCommand,
  ingressDispatchCommand,
  verifyCallbackIngress,
} from './callback-ingress.mjs'

function one(trace, predicate, label) {
  const matches = trace.flatMap((event, index) => (predicate(event) ? [{ event, index }] : []))
  assert.equal(matches.length, 1, label)
  return matches[0]
}

function assertBefore(earlier, later, label) {
  assert.ok(earlier < later, label)
}

function validateNativeToolIngress({
  trace,
  ingressTrace,
  checkpoints,
  native,
  registrations,
  managedEntries,
}) {
  const { entered, claimed, freshSettled, physicalClose, oldSettled, drained } = checkpoints
  for (const [label, index] of Object.entries(checkpoints))
    assert.ok(Number.isSafeInteger(index) && 0 <= index && index <= trace.length, label)
  assertBefore(entered, claimed, 'Cancellation and cleanup follow old entry.')
  assertBefore(claimed, freshSettled, 'The fresh native call settles during the held cleanup.')
  assert.ok(freshSettled <= physicalClose, 'The old process stays alive during the fresh call.')
  assertBefore(physicalClose, oldSettled, 'The old native outcome follows process closure.')
  assert.ok(physicalClose <= drained, 'Ingress drain follows process closure.')

  const { old, fresh } = native
  assert.equal(typeof old.token, 'symbol')
  assert.equal(typeof fresh.token, 'symbol')
  assert.notEqual(old.token, fresh.token, 'Reusing a native call ID mints a fresh execution token.')
  assert.equal(typeof old.callId, 'string')
  assert.equal(old.callId, fresh.callId)
  assert.ok(old.scope && typeof old.scope === 'object', 'The native dispatch has a scoped owner.')
  assert.equal(old.scope, fresh.scope, 'The overlapping native calls use the same DSH scope.')

  const roots = trace.flatMap((event, index) => (event.kind === 'call' ? [{ event, index }] : []))
  assert.equal(roots.length, 2, 'Exactly the old and fresh native calls arrive in Cordis.')
  const [oldRoot, freshRoot] = roots
  assertBefore(oldRoot.index, entered, 'Old managed admission precedes its entry checkpoint.')
  assert.ok(claimed <= freshRoot.index, 'Fresh admission starts while old cleanup is held.')
  assertBefore(freshRoot.index, freshSettled, 'Fresh admission precedes native settlement.')
  assert.notEqual(oldRoot.event.call, freshRoot.event.call)
  assert.notEqual(
    oldRoot.event.owner,
    freshRoot.event.owner,
    'Replacement has a fresh owner generation.',
  )

  assert.notEqual(registrations.old.registration, registrations.fresh.registration)
  for (const [side, { event: call, index }] of [
    ['old', oldRoot],
    ['fresh', freshRoot],
  ]) {
    const expected = registrations[side]
    const observed = native[side]
    for (const field of ['definition', 'registration', 'execute', 'adapter', 'toolSet']) {
      const value = expected[field]
      assert.ok(value && ['object', 'function'].includes(typeof value), 'Missing native ' + field)
      assert.equal(observed[field], expected[field], 'Exact native ' + field)
    }
    assert.equal(observed.registration.definition, observed.definition)
    assert.equal(observed.definition.execute, observed.execute)
    assert.equal(managedEntries[side].label, side)
    assert.equal(
      managedEntries[side].input,
      observed.args,
      'The authored callback receives native input.',
    )

    const { capture } = expected
    const { dispatch } = observed
    assert.ok(ingressTrace.includes(capture) && capture.kind === 'capture')
    assert.ok(ingressTrace.includes(dispatch) && dispatch.kind === 'dispatch')
    assert.equal(dispatch.ingress, capture.ingress)
    assert.equal(dispatch.request, call.request)
    assert.equal(capture.provider, call.registry)
    assert.equal(capture.owner, call.owner)
    assert.equal(capture.registration, call.registration)
    const route = one(
      trace,
      (event) => event.kind === 'route' && event.request === call.request,
      'route',
    )
    const selection = one(
      trace,
      (event) => event.kind === 'select' && event.request === call.request,
      'selection',
    )
    const registration = one(
      trace,
      (event) =>
        event.kind === 'own' &&
        event.generation === call.owner &&
        event.token === call.registration &&
        event.resource === 'registry',
      'owned callback registration',
    )
    assert.equal(route.event.caller ?? null, null, 'Each native entry is a host dispatch.')
    assert.equal(route.event.work ?? null, null)
    assert.equal(route.event.result, 'value')
    assert.equal(route.event.generation, call.registry)
    assert.deepEqual(selection.event.registrations, [call.registration])
    assert.deepEqual(registration.event.binding, [capture.service, capture.provider])
    assert.equal(route.event.service, capture.service)
    assert.equal(registration.event.position, capture.position)
    assert.equal(selection.event.position, capture.position)
    assert.ok(registration.index < capture.before && capture.before <= route.index)
    assert.ok(route.index < selection.index && selection.index < index)
    assert.equal(dispatch.before, route.index + 1)
    assert.ok(
      !trace
        .slice(registration.index + 1, index)
        .some(
          (event) =>
            event.kind === 'claim' &&
            event.generation === call.owner &&
            event.token === call.registration,
        ),
      'The exact registration stays unclaimed until call admission.',
    )
    assert.ok(call.pins.includes(call.owner) && call.pins.includes(call.registry))
  }

  const oldCall = oldRoot.event.call
  const fork = one(
    trace,
    (event) => event.kind === 'local-scope' && event.parent === oldCall,
    'owned child',
  )
  const child = fork.event.call
  const local = (call, role) =>
    one(
      trace,
      (event) => event.kind === 'invocation' && event.call === call && event.action.kind === role,
      role,
    )
  const ack = (call) =>
    one(trace, (event) => event.kind === 'ack' && event.call === call, 'outer acknowledgment')
  const reserve = local(child, 'reserve')
  const { action } = reserve.event
  const acquire = local(child, 'acquired')
  const signal = local(child, 'signal')
  const rootSignal = local(oldCall, 'signal')
  const claim = local(child, 'claim')
  const release = local(child, 'released')
  const childClosed = local(child, 'scope-closed')
  const childAck = ack(child)
  const parentFinished = local(oldCall, 'operation-finish')
  const rootClosed = local(oldCall, 'scope-closed')
  const rootAck = ack(oldCall)
  const freshAck = ack(freshRoot.event.call)
  for (const { event } of [acquire, claim, release]) assert.equal(event.action.ticket, action.ticket)
  assert.equal(parentFinished.event.action.ticket, fork.event.work)
  assert.ok(oldRoot.index < fork.index && fork.index < reserve.index && reserve.index < acquire.index)
  assert.ok(acquire.index < entered && entered <= rootSignal.index && rootSignal.index < signal.index)
  assert.ok(signal.index < claim.index && claim.index < claimed)
  assertBefore(freshAck.index, freshSettled, 'The fresh receipt precedes its distinct native outcome.')
  assert.ok(freshAck.index < physicalClose && physicalClose <= release.index)
  assert.ok(release.index < childClosed.index && childClosed.index < childAck.index)
  assert.ok(childAck.index < parentFinished.index && parentFinished.index < rootClosed.index)
  assert.ok(rootClosed.index < rootAck.index && rootAck.index < oldSettled && rootAck.index < drained)
  return { oldRoot, freshRoot, child, reserve, release, rootAck }
}

export function verifyNativeToolIngress(replay, evidence) {
  const { trace, ingressTrace, checkpoints, native, registrations, managedEntries } = evidence
  const { oldRoot, freshRoot, child, reserve, release, rootAck } = validateNativeToolIngress(evidence)
  const { claimed } = checkpoints
  const replace = (role, fields) => ({ ...native, [role]: { ...native[role], ...fields } })
  const foreignControls = [
    { ...evidence, native: replace('old', { token: native.fresh.token }) },
    { ...evidence, native: replace('fresh', { scope: {} }) },
    { ...evidence, native: replace('fresh', { registration: registrations.old.registration }) },
    { ...evidence, native: replace('fresh', { adapter: registrations.old.adapter }) },
    { ...evidence, native: replace('fresh', { toolSet: registrations.old.toolSet }) },
    { ...evidence, native: replace('fresh', { dispatch: native.old.dispatch }) },
    {
      ...evidence,
      registrations: {
        ...registrations,
        fresh: { ...registrations.fresh, capture: registrations.old.capture },
      },
    },
    {
      ...evidence,
      managedEntries: {
        ...managedEntries,
        fresh: { ...managedEntries.fresh, input: managedEntries.old.input },
      },
    },
    { ...evidence, checkpoints: { ...checkpoints, physicalClose: release.index + 1 } },
    { ...evidence, checkpoints: { ...checkpoints, oldSettled: rootAck.index } },
    { ...evidence, checkpoints: { ...checkpoints, drained: rootAck.index } },
  ]
  for (const control of foreignControls)
    assert.throws(() => validateNativeToolIngress(control), { name: 'AssertionError' })

  verifyCallbackIngress(replay, trace, ingressTrace)
  const dispatches = ingressTrace.filter(({ kind }) => kind === 'dispatch')
  assert.deepEqual(
    dispatches.map(({ request }) => request),
    [oldRoot.event.request, freshRoot.event.request],
    'The captured ingresses account for both native calls.',
  )
  const [oldDispatch, freshDispatch] = dispatches
  const captureOf = (dispatch) =>
    one(
      ingressTrace,
      (event) => event.kind === 'capture' && event.ingress === dispatch.ingress,
      'Each native call has an independent ingress identity.',
    ).event
  const oldCapture = captureOf(oldDispatch)
  const freshCapture = captureOf(freshDispatch)
  const hostDrain = one(
    ingressTrace,
    (event) => event.kind === 'drained' && event.ingress === oldDispatch.ingress,
    'The old captured ingress drains once.',
  )
  assert.ok(hostDrain.event.before <= checkpoints.drained, 'The native checkpoint follows drainage.')
  const without = (entry) => ingressTrace.filter((receipt) => receipt !== entry)
  const detachedFromAck = [
    ...without(hostDrain.event),
    { ...hostDrain.event, before: rootAck.index },
  ].sort((left, right) => left.before - right.before)
  const ingressControls = [
    detachedFromAck,
    ingressTrace.map((event) =>
      event === freshDispatch ? { ...event, ingress: oldDispatch.ingress } : event,
    ),
  ]
  for (const control of ingressControls) {
    const invalid = () => verifyCallbackIngress(replay, trace, control)
    assert.throws(invalid, { name: 'AssertionError' })
  }

  const { ticket } = reserve.event.action
  const receipt = (call, action) => ({ kind: 'invocation', call, action })
  const probes = [
    [
      oldRoot.index,
      { ...oldRoot.event, owner: freshRoot.event.owner, registration: freshRoot.event.registration },
      'a different registration for the old dispatch',
    ],
    [
      claimed,
      receipt(child, { kind: 'released', ticket: ticket + 1 }),
      'release an unreserved child ticket',
    ],
    [
      claimed,
      receipt(oldRoot.event.call, { kind: 'released', ticket }),
      'release a child ticket on the parent',
    ],
    [
      claimed,
      receipt(child, { kind: 'scope-closed' }),
      'close the child while physical release is held',
    ],
    [claimed, { kind: 'ack', call: child }, 'acknowledge the child while physical release is held'],
    [
      claimed,
      { kind: 'ack', call: oldRoot.event.call },
      'acknowledge the parent while child cleanup is held',
    ],
  ]
  const commands = [
    ...trace.map((event) => ({ command: wireDirectLifecycle(event) })),
    { command: 'joint-complete' },
  ]
  const ingressProbes = [
    {
      index: oldCapture.before,
      command: ingressCaptureCommand({ ...oldCapture, provider: oldCapture.owner }),
      probe: 'substitute the registration owner for its provider',
    },
    {
      index: freshDispatch.before - 1,
      command: ingressDispatchCommand(oldCapture, freshRoot.event),
      probe: 'use a retired captured registration against a fresh route',
    },
    {
      index: freshDispatch.before - 1,
      command: ingressDispatchCommand(freshCapture, freshRoot.event, false),
      probe: 'admit a call on a closed ingress',
    },
    {
      index: freshDispatch.before - 1,
      command: ingressDispatchCommand(freshCapture, freshRoot.event, true, false),
      probe: 'admit a call with a revoked signal',
    },
  ]
  const expected = checkReplay(replay, commands, 'foreign tool ingress')
  const mutated = commands.flatMap((command, index) => [
    ...probes
      .filter(([at]) => at === index)
      .map(([, event, probe]) => ({ command: wireDirectLifecycle(event), probe })),
    ...ingressProbes.filter((probe) => probe.index === index),
    command,
  ])
  const tested = checkReplay(replay, mutated, 'foreign tool ingress controls')
  assert.deepEqual(
    tested.filter((_, index) => mutated[index].probe === undefined),
    expected,
  )
  return {
    receipts: trace.length,
    ingressReceipts: ingressTrace.length,
    replayRefusals: probes.length + ingressProbes.length,
    hostRefusals: foreignControls.length + ingressControls.length,
  }
}
