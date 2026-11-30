import assert from 'node:assert/strict'
import { checkReplay, wireDirectLifecycle } from './direct-lifecycle.mjs'

function identity({ realm, service, position, provider, owner, registration }) {
  return [realm ?? '-', service, position, provider, owner, registration].join(' ')
}

export function ingressCaptureCommand(capture) {
  return `ingress-capture ${identity(capture)}`
}

export function ingressDispatchCommand(capture, call, open = true, live = true) {
  return `ingress-dispatch ${identity(capture)} ${Number(open)} ${Number(live)} ${call.request} ${call.call} ${call.pins.join(',')}`
}

export function callbackIngressCommands(trace, receipts) {
  const queries = new Map()
  const ingresses = new Map()
  const requests = new Set()
  const acknowledgements = new Map()
  for (const [index, event] of trace.entries()) {
    if (event.kind === 'ack') acknowledgements.set(event.call, index)
  }

  function query(prefix, command) {
    const checks = queries.get(prefix) ?? []
    checks.push({ command })
    queries.set(prefix, checks)
  }

  let prior = 0
  for (const receipt of receipts) {
    const { before, ingress, kind } = receipt
    assert.ok(
      Number.isSafeInteger(before) && prior <= before && before <= trace.length,
      'Ingress receipts follow ordinary trace prefixes.',
    )
    assert.ok(Number.isSafeInteger(ingress) && ingress >= 0, 'Invalid ingress identity.')
    prior = before
    if (kind === 'capture') {
      assert.ok(!ingresses.has(ingress), 'Ingress identities are minted once.')
      ingresses.set(ingress, { capture: receipt, calls: [], closed: false, drained: false })
      query(before, ingressCaptureCommand(receipt))
      continue
    }

    const state = ingresses.get(ingress)
    assert.ok(state, 'Ingress activity follows capture.')
    const { capture, calls } = state
    if (kind === 'close') {
      assert.ok(!state.closed, 'Close is recorded once.')
      state.closed = true
      continue
    }
    if (kind === 'drained') {
      assert.ok(state.closed && !state.drained, 'Drain follows close and is recorded once.')
      for (const call of calls) {
        const ack = acknowledgements.get(call)
        assert.ok(ack !== undefined && ack < before, 'Ingress drain waits for every admitted call.')
      }
      state.drained = true
      continue
    }

    assert.equal(kind, 'dispatch')
    assert.ok(!state.closed, 'Closed ingress cannot dispatch.')
    const { request } = receipt
    assert.ok(!requests.has(request), 'Each ordinary dispatch belongs to at most one ingress.')
    requests.add(request)
    const route = trace[before - 1]
    const selection = trace[before]
    const call = trace[before + 1]
    const end = trace[before + 2]
    assert.ok(
      route?.kind === 'route' &&
        route.request === request &&
        route.caller === null &&
        route.work === null &&
        route.authority === undefined &&
        route.mode === 'selection' &&
        route.result === 'value',
      'Ingress dispatch must begin at its host selection route.',
    )
    assert.equal(route.service, capture.service)
    assert.equal(route.realm, capture.realm)
    assert.equal(route.generation, capture.provider)
    assert.ok(
      selection?.kind === 'select' && selection.request === request && selection.result === 'value',
    )
    assert.equal(selection.position, capture.position)
    assert.deepEqual(selection.registrations, [capture.registration])
    assert.ok(call?.kind === 'call' && call.request === request)
    assert.equal(call.registry, capture.provider)
    assert.equal(call.owner, capture.owner)
    assert.equal(call.registration, capture.registration)
    assert.ok(end?.kind === 'route-end' && end.request === request && end.successful)
    calls.push(call.call)
    query(before - 1, ingressDispatchCommand(capture, call))
  }

  for (const { closed, drained } of ingresses.values())
    assert.ok(!closed || drained, 'Complete ingress evidence includes the close outcome.')
  const commands = []
  for (const [index, event] of trace.entries()) {
    commands.push(...(queries.get(index) ?? []), { command: wireDirectLifecycle(event) })
  }
  commands.push(...(queries.get(trace.length) ?? []), { command: 'joint-complete' })
  return commands
}

export function verifyCallbackIngress(replay, trace, receipts) {
  checkReplay(replay, callbackIngressCommands(trace, receipts), 'captured host ingress')
}

export async function verifyQualifiedCallbackIngress(api, replay) {
  const { callback, createLifecycleRuntime, defineComponent, defineRealm, defineService } = api
  const service = defineService('captured callback', { run: callback() })
  const realm = defineRealm('callback realm')
  const provider = defineComponent({ name: 'callback provider', exports: [service] }, (ctx) => {
    ctx.provide(service)
    ctx.use(service).run('key', (input) => input)
  })
  const runtime = createLifecycleRuntime({
    roots: [{ component: provider, realm }],
    traceIngress: true,
  })
  const handle = runtime.install(provider, undefined, { realm })
  const captured = runtime.captureCallback(service, 'run', ['key'], { realm })
  assert.equal(captured.kind, 'value')
  assert.deepEqual(await captured.value.invoke(17), { kind: 'value', value: 17 })
  await captured.value.close()
  await runtime.dispose(handle)
  const trace = runtime.takeLifecycleTrace()
  const receipts = runtime.takeIngressTrace()
  const [mark] = receipts
  assert.equal(mark.kind, 'capture')
  assert.ok(Number.isSafeInteger(mark.realm))
  const commands = callbackIngressCommands(trace, receipts).flatMap((command) =>
    command.command === ingressCaptureCommand(mark)
      ? [
          {
            command: ingressCaptureCommand({ ...mark, realm: mark.realm + 1 }),
            probe: 'substitute an unauthorized Realm for the captured lane',
          },
          command,
        ]
      : [command],
  )
  checkReplay(replay, commands, 'Realm callback ingress')
  return { lifecycle: trace.length, ingress: receipts.length }
}
