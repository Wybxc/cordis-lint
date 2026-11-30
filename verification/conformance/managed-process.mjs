import assert from 'node:assert/strict'
import { mkdtemp, rm } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { setTimeout as delay } from 'node:timers/promises'
import { fileURLToPath } from 'node:url'
import { processDriver, ProcessResource } from 'cordis-safe/process'

const worker = fileURLToPath(new URL('./fixtures/managed-process-worker.mjs', import.meta.url))
const value = (value) => ({ kind: 'value', value })
const absent = { kind: 'absent' }

function alive(pid) {
  try {
    process.kill(pid, 0)
    return true
  } catch (error) {
    if (error?.code === 'ESRCH') return false
    throw error
  }
}

function bounded(promise, label) {
  return Promise.race([
    promise,
    delay(10_000, undefined, { ref: false }).then(() => {
      throw new Error('Timed out waiting for ' + label + '.')
    }),
  ])
}

function processLines(process) {
  const decoder = new TextDecoder()
  let buffer = ''
  async function read(signal) {
    let end
    while ((end = buffer.indexOf('\n')) < 0) {
      const chunk = await process.read('stdout', signal)
      assert.notEqual(chunk, null, 'Worker stdout closed before a complete response.')
      buffer += decoder.decode(chunk, { stream: true })
    }
    const line = buffer.slice(0, end)
    buffer = buffer.slice(end + 1)
    return JSON.parse(line)
  }
  return {
    read,
    async echo(text, signal) {
      await process.write(text + '\n', signal)
      return read(signal)
    },
  }
}

function trackedDriver(label, acquired, released, pause) {
  const driver = processDriver(process.execPath, [worker, label])
  return {
    async acquire(signal) {
      const process = await driver.acquire(signal)
      const pid = process.pid()
      acquired.push({ pid, label, signal })
      return process
    },
    async release(process) {
      const pid = process.pid()
      if (pause) await pause(pid)
      await driver.release(process)
      assert.equal(alive(pid), false, 'Driver release must await physical exit of its child.')
      released.push({ pid, label })
    },
  }
}

export async function runManagedDaemonEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService } = api
  const Routes = defineService('daemon routes', {
    ask: callback({ key: (name, priority) => ({ key: name, priority }) }),
  })
  const acquired = []
  const released = []
  const beforeRetirement = Promise.withResolvers()
  const finishOldRequest = Promise.withResolvers()
  const readPending = Promise.withResolvers()
  const readController = new AbortController()
  const readCancelled = new Error('cancel only the pending subprocess read')
  const Router = defineComponent({ name: 'daemon router', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
  })
  const Daemon = defineComponent(
    { name: 'owned daemon', requires: [Routes] },
    (ctx, { label, priority }) => {
      let channel
      ctx.start(async (startup) => {
        const process = await startup.acquire(trackedDriver(label, acquired, released))
        channel = processLines(process)
        const ready = await channel.read(startup.signal)
        assert.deepEqual(ready, { phase: 'ready', label, pid: process.pid() })
      })
      ctx.use(Routes).ask('same', priority, async ({ text, hold, abortRead }, scope) => {
        if (abortRead) {
          const marker = await channel.echo('block', scope.signal)
          assert.equal(marker.phase, 'blocked')
          const cancelled = assert.rejects(channel.read(abortRead), (error) => error === readCancelled)
          readPending.resolve(marker.pid)
          await cancelled
          assert.equal(scope.signal.aborted, false)
        }
        const first = await channel.echo(text, scope.signal)
        if (!hold) return first
        beforeRetirement.resolve(first)
        await finishOldRequest.promise
        const last = await channel.echo(text + ' after retirement', scope.signal)
        return { first, last }
      })
    },
  )

  const runtime = createLifecycleRuntime({ roots: [Router, Daemon], traceLifecycle: true })
  const { ask } = runtime.bind(Routes)
  const handles = new Set()
  const install = (component, config) => {
    const handle = runtime.install(component, config)
    handles.add(handle)
    return handle
  }
  const dispose = async (handle) => {
    await runtime.dispose(handle)
    handles.delete(handle)
  }
  let oldRequest
  let retiring
  let singleRead
  try {
    const router = install(Router, undefined)
    const old = install(Daemon, { label: 'old', priority: 1 })
    await bounded(runtime.settle(), 'old daemon readiness')
    assert.equal(acquired.length, 1)
    const [oldProcess] = acquired
    const oldGeneration = runtime
      .inspect()
      .instances.find(({ component }) => component === 'owned daemon').generation
    assert.ok(alive(oldProcess.pid))
    const expected = (record, text) => ({
      phase: 'echo',
      label: record.label,
      pid: record.pid,
      value: text,
    })
    oldRequest = ask('same', 0, { text: 'old request', hold: true })
    const first = expected(oldProcess, 'old request')
    assert.deepEqual(
      await bounded(Promise.race([beforeRetirement.promise, oldRequest]), 'old daemon request entry'),
      first,
    )
    const replacement = install(Daemon, { label: 'fresh', priority: 2 })
    await bounded(runtime.settle(), 'replacement readiness')
    assert.equal(acquired.length, 2)
    const fresh = acquired[1]
    assert.notEqual(fresh.pid, oldProcess.pid)
    retiring = dispose(old)
    assert.equal(oldProcess.signal.aborted, true)
    assert.ok(alive(oldProcess.pid))
    assert.ok(alive(fresh.pid))
    assert.deepEqual(released, [])
    assert.equal(
      runtime.inspect().instances.find(({ generation }) => generation === oldGeneration).phase,
      'draining',
    )

    assert.deepEqual(
      await ask('same', 0, { text: 'new request' }),
      value(expected(fresh, 'new request')),
    )
    finishOldRequest.resolve()
    assert.deepEqual(
      await bounded(oldRequest, 'pinned old daemon request'),
      value({ first, last: expected(oldProcess, 'old request after retirement') }),
    )
    await bounded(retiring, 'old daemon retirement')
    assert.deepEqual(released, [{ label: 'old', pid: oldProcess.pid }])
    assert.equal(alive(oldProcess.pid), false)
    assert.ok(alive(fresh.pid))
    singleRead = ask('same', 0, { text: 'later read', abortRead: readController.signal })
    assert.equal(
      await bounded(Promise.race([readPending.promise, singleRead]), 'stream read before cancellation'),
      fresh.pid,
    )
    readController.abort(readCancelled)
    assert.deepEqual(
      await bounded(singleRead, 'response after local read cancellation'),
      value(expected(fresh, 'later read')),
    )
    assert.ok(alive(fresh.pid))
    assert.deepEqual(released, [{ label: 'old', pid: oldProcess.pid }])
    await bounded(dispose(replacement), 'replacement retirement')
    assert.deepEqual(
      released,
      [oldProcess, fresh].map(({ label, pid }) => ({ label, pid })),
    )
    assert.deepEqual(await ask('same', 0, { text: 'gone' }), absent)
    await dispose(router)
    assert.deepEqual(runtime.inspect().instances, [])
    assert.deepEqual(runtime.inspect().cleanupFailures, [])

    const trace = runtime.takeLifecycleTrace()
    const oldCall = trace.find(({ kind, owner }) => kind === 'call' && owner === oldGeneration)
    assert.ok(oldCall)
    const [close, ack, clean, finished] = [
      trace.findIndex(({ kind, generation }) => kind === 'close' && generation === oldGeneration),
      trace.findIndex(({ kind, call }) => kind === 'ack' && call === oldCall.call),
      trace.findIndex(({ kind, generation }) => kind === 'clean' && generation === oldGeneration),
      trace.findIndex(({ kind, generation }) => kind === 'finish' && generation === oldGeneration),
    ]
    assert.ok(close >= 0 && close < ack && ack < clean && clean < finished)
    return {
      trace,
      note: 'startup-owned child survives old pinned request and retires behind its replacement',
      summary: { close, ack, clean, finished, processes: released.map(({ label }) => label) },
      probes: [
        {
          index: close + 1,
          event: { kind: 'clean', generation: oldGeneration },
          reason: 'clean the old subprocess provider while its admitted request still holds it',
        },
      ],
    }
  } finally {
    finishOldRequest.resolve()
    readController.abort(readCancelled)
    await singleRead?.catch(() => {})
    await oldRequest?.catch(() => {})
    await retiring?.catch(() => {})
    for (const handle of [...handles].reverse()) await runtime.dispose(handle)
  }
}

export async function runManagedInvocationProcessEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService } = api
  const Routes = defineService('scoped subprocess routes', { run: callback() })
  const acquired = []
  const released = []
  const blocked = Promise.withResolvers()
  const releasing = Promise.withResolvers()
  const allowTermination = Promise.withResolvers()
  const controller = new AbortController()
  const cancelled = new Error('stop the file conversion request')
  const Router = defineComponent({ name: 'subprocess router', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
  })
  const Convert = defineComponent(
    { name: 'subprocess converter', requires: [Routes], resources: [ProcessResource] },
    (ctx) => {
      ctx.use(Routes).run(async ({ label, hold, missingCommand }, scope) => {
        if (missingCommand) {
          await scope.acquire(ProcessResource, processDriver(missingCommand))
          assert.fail('An absent executable was handed to the invocation.')
        }
        const pause = hold
          ? async (pid) => {
              releasing.resolve(pid)
              await allowTermination.promise
            }
          : undefined
        const process = await scope.acquire(
          ProcessResource,
          trackedDriver(label, acquired, released, pause),
        )
        const channel = processLines(process)
        assert.deepEqual(await channel.read(scope.signal), {
          phase: 'ready',
          label,
          pid: process.pid(),
        })
        if (!hold) return channel.echo('convert', scope.signal)
        const marker = await channel.echo('block', scope.signal)
        blocked.resolve(marker.pid)
        // The genuine child leaves stdout open without sending another response.
        await channel.read(scope.signal)
        throw new Error('Unexpected data from the blocked worker.')
      })
    },
  )
  const runtime = createLifecycleRuntime({ roots: [Router, Convert], traceLifecycle: true })
  const handles = new Set()
  const install = (component) => {
    const handle = runtime.install(component, undefined)
    handles.add(handle)
    return handle
  }
  const dispose = async (handle) => {
    await runtime.dispose(handle)
    handles.delete(handle)
  }
  const trace = []
  const directory = await mkdtemp(join(tmpdir(), 'cordis-unknown-process-'))
  let blockedRequest
  let retiring
  try {
    const router = install(Router)
    const old = install(Convert)
    await runtime.settle()
    const generation = runtime
      .inspect()
      .instances.find(({ component }) => component === 'subprocess converter').generation
    blockedRequest = runtime
      .bind(Routes, { signal: controller.signal })
      .run({ label: 'old request', hold: true })
    // Install a rejection observer before triggering cancellation.
    const refused = assert.rejects(blockedRequest, (error) => error === cancelled)
    void refused.catch(() => {})
    const pid = await bounded(Promise.race([blocked.promise, blockedRequest]), 'blocked child response')
    assert.equal(acquired.length, 1)
    assert.equal(pid, acquired[0].pid)
    assert.ok(alive(pid))
    retiring = dispose(old)
    assert.deepEqual(await runtime.bind(Routes).run({ label: 'closed', hold: false }), absent)
    assert.ok(alive(pid))
    controller.abort(cancelled)
    assert.equal(await bounded(releasing.promise, 'claim of the cancelled process lease'), pid)
    trace.push(...runtime.takeLifecycleTrace())
    const checkpoint = trace.length
    const oldCall = trace.find(({ kind, owner }) => kind === 'call' && owner === generation)
    assert.ok(oldCall)
    const eventsFor = (call) =>
      trace.filter((event) => event.kind === 'invocation' && event.call === call)
    const actions = eventsFor(oldCall.call).map(({ action }) => action.kind)
    assert.ok(actions.includes('signal'))
    const seenClaims = eventsFor(oldCall.call).filter(({ action }) => action.kind === 'claim')
    assert.equal(seenClaims.length, 1)
    const [oldClaim] = seenClaims
    const ticket = oldClaim.action.ticket
    assert.equal(actions.at(-1), 'claim')
    assert.ok(!trace.some(({ kind, call }) => kind === 'ack' && call === oldCall.call))
    assert.ok(alive(pid))
    assert.deepEqual(released, [])

    allowTermination.resolve()
    await bounded(Promise.all([refused, retiring]), 'cancellation and physical exit')
    assert.equal(alive(pid), false)
    assert.deepEqual(released, [{ label: 'old request', pid }])

    const replacement = install(Convert)
    await runtime.settle()
    const result = await bounded(
      runtime.bind(Routes).run({ label: 'new request', hold: false }),
      'new request',
    )
    assert.equal(acquired.length, 2)
    const newPid = acquired[1].pid
    assert.notEqual(newPid, pid)
    assert.deepEqual(
      result,
      value({ phase: 'echo', label: 'new request', pid: newPid, value: 'convert' }),
    )
    assert.deepEqual(released, [
      { label: 'old request', pid },
      { label: 'new request', pid: newPid },
    ])
    assert.equal(alive(newPid), false)
    await assert.rejects(
      runtime.bind(Routes).run({ missingCommand: join(directory, 'missing-executable') }),
      { code: 'ENOENT' },
    )
    assert.equal(acquired.length, 2)
    assert.equal(released.length, 2)
    await dispose(replacement)
    await dispose(router)
    assert.deepEqual(runtime.inspect().instances, [])
    assert.deepEqual(runtime.inspect().cleanupFailures, [])

    trace.push(...runtime.takeLifecycleTrace())
    const release = trace.findIndex(
      ({ kind, call, action }) =>
        kind === 'invocation' && call === oldCall.call && action.kind === 'released',
    )
    const ack = trace.findIndex(({ kind, call }) => kind === 'ack' && call === oldCall.call)
    const clean = trace.findIndex((event) => event.kind === 'clean' && event.generation === generation)
    assert.ok(checkpoint <= release && release < ack && ack < clean)
    const onlyResources = new Set(['reserve', 'acquired', 'claim', 'released', 'leaked', 'refused'])
    function resourceWord(call) {
      return eventsFor(call)
        .map(({ action }) => action)
        .filter(({ kind }) => onlyResources.has(kind))
        .map(({ kind, ticket }) => [kind, ticket])
    }
    assert.deepEqual(
      resourceWord(oldCall.call),
      ['reserve', 'acquired', 'claim', 'released'].map((kind) => [kind, ticket]),
    )
    const acquisitions = trace.filter(
      ({ kind, action }) => kind === 'invocation' && action.kind === 'acquired',
    )
    assert.equal(acquisitions.length, 2)
    assert.notEqual(acquisitions[1].call, oldCall.call)
    assert.deepEqual(resourceWord(acquisitions[1].call), resourceWord(oldCall.call))
    const launchRefusals = trace.filter(
      ({ kind, action }) => kind === 'invocation' && action.kind === 'refused',
    )
    assert.equal(launchRefusals.length, 1)
    const [failedSpawn] = launchRefusals
    assert.deepEqual(resourceWord(failedSpawn.call), [
      ['reserve', ticket],
      ['refused', ticket],
    ])
    assert.ok(trace.some(({ kind, call }) => kind === 'ack' && call === failedSpawn.call))
    const probe = (event, reason) => ({ index: checkpoint, event, reason })
    const repeatedFinishes = [
      { index: release + 1, phase: 'before acknowledgment' },
      { index: ack + 1, phase: 'after acknowledgment' },
    ].flatMap(({ index, phase }) =>
      ['released', 'leaked'].map((kind) => ({
        index,
        event: { kind: 'invocation', call: oldCall.call, action: { kind, ticket } },
        reason: `finish the already released subprocess ticket as ${kind} ${phase}`,
      })),
    )
    return {
      trace,
      note: 'cancelled subprocess scope joins native exit before resource release and acknowledgment',
      summary: { checkpoint, release, ack, clean, processes: released.map(({ label }) => label) },
      probes: [
        probe(
          { kind: 'invocation', call: oldCall.call, action: { kind: 'scope-closed' } },
          'close the subprocess invocation before its claimed lease finishes',
        ),
        probe(
          { kind: 'ack', call: oldCall.call },
          'acknowledge cancelled subprocess work before physical release',
        ),
        probe(
          { kind: 'clean', generation },
          'clean an owner that still has a draining subprocess invocation',
        ),
        probe(
          { kind: 'invocation', call: oldCall.call, action: { kind: 'released', ticket: ticket + 1 } },
          'finish a different resource ticket',
        ),
        ...repeatedFinishes,
      ],
    }
  } finally {
    controller.abort(cancelled)
    allowTermination.resolve()
    await blockedRequest?.catch(() => {})
    await retiring?.catch(() => {})
    try {
      for (const handle of [...handles].reverse()) await runtime.dispose(handle)
    } finally {
      await rm(directory, { recursive: true, force: true })
    }
  }
}
