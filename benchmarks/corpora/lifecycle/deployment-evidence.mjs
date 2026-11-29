import assert from 'node:assert/strict'

export const awaitedContinuationCases = Object.freeze([
  'direct-twice',
  'alias-twice',
  'object-twice',
  'destructure-twice',
  'closure-twice',
  'generic-twice',
  'cross-module-twice',
  'async-wrapper-twice',
])

/** Accept evidence only from a trusted capture of an actual runtime run. */
export function continuationReuseReceipts(trace) {
  function find(label, predicate) {
    const index = trace.findIndex(predicate)
    assert.ok(index >= 0, 'Missing ' + label)
    assert.equal(index, trace.findLastIndex(predicate), 'Repeated ' + label)
    return index
  }

  return trace.flatMap((event, refusalAt) => {
    if (event.kind !== 'ordered-next-refused') return []
    const { request, index, call } = event
    const sameFrame = (event) =>
      event.request === request && event.index === index && event.call === call
    const enteredAt = find(
      'selected invocation entry',
      (event) => event.kind === 'ordered-enter' && sameFrame(event),
    )
    const forwardedAt = find(
      'first admitted forward',
      (event) => event.kind === 'ordered-next' && sameFrame(event),
    )
    const routeAt = find(
      'ordered route',
      (event) => event.kind === 'route' && event.mode === 'ordered' && event.request === request,
    )
    const routedAt = find(
      'successful ordered route close',
      (event) => event.kind === 'route-end' && event.request === request && event.successful,
    )
    const admittedAt = find(
      'admitted invocation',
      (event) => event.kind === 'call' && event.call === call && event.request === request,
    )
    const { registration, owner } = trace[admittedAt]
    const selectedAt = find(
      'selection for ordered request',
      (event) =>
        event.kind === 'select' &&
        event.request === request &&
        event.result === 'value' &&
        event.registrations[index] === registration,
    )
    const registeredAt = find(
      'generation-owned ordered registration',
      (event) =>
        event.kind === 'own' &&
        event.resource === 'registry' &&
        event.generation === owner &&
        event.token === registration &&
        typeof event.orderKey === 'string',
    )
    const firstWork = trace[forwardedAt].work
    assert.equal(event.work, firstWork)
    const firstCompletedAt = trace.findIndex(
      (event) =>
        event.kind === 'invocation' &&
        event.call === call &&
        event.action.kind === 'operation-finish' &&
        event.action.ticket === firstWork,
    )
    const ackAt = trace.findIndex((event) => event.kind === 'ack' && event.call === call)
    const positions = [
      registeredAt,
      routeAt,
      selectedAt,
      admittedAt,
      routedAt,
      enteredAt,
      forwardedAt,
      refusalAt,
    ]
    assert.ok(positions.every((position, offset) => offset === 0 || positions[offset - 1] < position))
    assert.ok(ackAt === -1 || forwardedAt < ackAt)
    return [
      {
        request,
        index,
        call,
        firstWork,
        firstCompletedBeforeRefusal: firstCompletedAt >= 0 && firstCompletedAt < refusalAt,
        beforeAck: ackAt >= 0 && refusalAt < ackAt,
        afterAck: ackAt >= 0 && ackAt < refusalAt,
        registration,
        owner,
        orderKey: trace[registeredAt].orderKey,
      },
    ]
  })
}

/** Triggers the actual deployment of each case without going through the linter. */
export async function checkContinuationDeployments(run) {
  const observations = []
  const synchronous = ['target-finally-masks-throw', 'target-loop-returns']
  for (const id of [...awaitedContinuationCases, ...synchronous]) {
    const waits = awaitedContinuationCases.includes(id)
    for (const input of waits ? [0, 1] : [1]) {
      const { trace, ...result } = await run(id, input)
      assert.equal(result.phase, 'active', id)
      const receipts = continuationReuseReceipts(trace)
      if (input === 0) {
        assert.equal(result.outcome, 'returned', id)
        assert.deepEqual(result.log, [], id)
        assert.deepEqual(receipts, [], id)
      } else {
        assert.equal(result.outcome, 'threw', id)
        assert.deepEqual(result.log, [1], id)
        assert.equal(receipts.length, 1, id)
        assert.equal(receipts[0].orderKey, 'subject', id)
        assert.equal(receipts[0].firstCompletedBeforeRefusal, waits, id)
        assert.equal(receipts[0].beforeAck, true, id)
        const route = trace.find(
          ({ kind, request }) => kind === 'route' && request === receipts[0].request,
        )
        assert.equal(route.caller, null, id)
      }
      observations.push({ id, input, result, receipts, trace })
    }
  }
  const id = 'target-registration-rolls-back'
  const { trace, ...result } = await run(id, 1)
  assert.equal(result.phase, 'failed')
  assert.equal(result.outcome, 'returned')
  assert.deepEqual(result.log, [1])
  const receipts = continuationReuseReceipts(trace)
  assert.deepEqual(receipts, [])
  observations.push({ id, input: 1, result, receipts, trace })
  return observations
}

export async function runContinuationControls(api) {
  const { createLifecycleRuntime, defineComponent, defineService, executable, orderedContinuations } =
    api
  const results = []
  for (const [test, expectedReceipts, expectedFirstForwards] of [
    ['message-spoof', 0, 0],
    ['foreign-actor', 0, 0],
    ['first-rejected', 0, 1],
    ['caught', 1, 1],
    ['fulfilled-absent', 1, 1],
    ['detached-after-ack', 1, 1],
  ]) {
    const lateGate = Promise.withResolvers()
    const lateError = Promise.withResolvers()
    const Service = defineService('controlled flow', { run: executable(orderedContinuations()) })
    const Provider = defineComponent({ name: 'provider', exports: [Service] }, (ctx) => {
      ctx.provide(Service)
    })
    const Owner = defineComponent({ name: 'owner', requires: [Service] }, (ctx) => {
      ctx.use(Service).run({ key: 'owner', priority: 1 }, async (input, next, scope) => {
        if (test === 'message-spoof') throw new TypeError('Continuation has already been used.')
        if (test === 'foreign-actor') return scope.withScope(() => next(input))
        await next(input)
        if (test === 'detached-after-ack') {
          void lateGate.promise.then(() => {
            try {
              next(input)
              lateError.resolve(undefined)
            } catch (error) {
              lateError.resolve(String(error))
            }
          })
          return { kind: 'value', value: input }
        }
        if (test === 'caught') {
          try {
            return await next(input)
          } catch {
            return { kind: 'value', value: input }
          }
        }
        return next(input)
      })
    })
    const Tail = defineComponent({ name: 'tail', requires: [Service] }, (ctx) => {
      ctx.use(Service).run({ key: 'tail' }, () => {
        throw new Error('downstream refused')
      })
    })
    const runtime = createLifecycleRuntime({ roots: [Provider, Owner, Tail], traceLifecycle: true })
    const provider = runtime.install(Provider, undefined)
    const owner = runtime.install(Owner, undefined)
    const tail = test === 'first-rejected' ? runtime.install(Tail, undefined) : undefined
    let result
    try {
      result = { outcome: 'returned', value: await runtime.bind(Service).run(1) }
      if (test === 'detached-after-ack') {
        lateGate.resolve()
        assert.match(await lateError.promise, /already been used/)
      }
    } catch (error) {
      result = { outcome: 'threw', message: String(error) }
    } finally {
      if (tail) await runtime.dispose(tail)
      await runtime.dispose(owner)
      await runtime.dispose(provider)
    }
    const trace = runtime.takeLifecycleTrace()
    const receipts = continuationReuseReceipts(trace)
    assert.equal(receipts.length, expectedReceipts, test)
    assert.equal(trace.filter(({ kind }) => kind === 'ordered-next').length, expectedFirstForwards)
    if (test === 'caught' || test === 'detached-after-ack') {
      assert.deepEqual(result, { outcome: 'returned', value: { kind: 'value', value: 1 } })
    } else {
      assert.equal(result.outcome, 'threw', test)
    }
    if (test === 'detached-after-ack') assert.equal(receipts[0].afterAck, true)
    if (test === 'message-spoof') assert.match(result.message, /already been used/)
    if (test === 'foreign-actor') assert.match(result.message, /outside its owning invocation/)
    if (test === 'first-rejected') assert.match(result.message, /downstream refused/)
    results.push({ test, result, receipts, trace })
  }
  return results
}

const corpusCaptures = new WeakMap()

function freezeCapture(value) {
  if (value && typeof value === 'object') {
    for (const child of Object.values(value)) freezeCapture(child)
    Object.freeze(value)
  }
  return value
}

/** The join uses live captures from this runner in the current process. */
export function assertCorpusContinuationCapture(observation, expressionRuntimeSha256) {
  assert.ok(corpusCaptures.has(observation), 'Expected the original controlled case capture.')
  assert.equal(
    corpusCaptures.get(observation),
    expressionRuntimeSha256,
    'Expected the runtime script digest of this controlled capture.',
  )
}

export async function runCorpusContinuationEvidence(api, { expressions = false } = {}) {
  const { runContinuation, specimens } = await import('./continuations.ts')
  const observer = expressions
    ? await (await import('./continuation-observer.mjs')).createContinuationObserver()
    : undefined
  const expressionRuns = new Map()
  let observations
  try {
    observations = await checkContinuationDeployments(async (id, input) => {
      let trace
      const component = Object.getOwnPropertyDescriptor(specimens, id)?.value
      assert.ok(component, 'exact exported corpus component ' + id)
      const run = () => runContinuation(component, undefined, input, (events) => (trace = events))
      if (!observer) return { ...(await run()), trace }
      const { result, attempts } = await observer.traceRun(run)
      expressionRuns.set(id + '/' + input, attempts)
      return { ...result, trace }
    })
  } finally {
    await observer?.close()
  }
  for (const observation of observations) {
    if (observer) {
      const attempts = expressionRuns.get(observation.id + '/' + observation.input)
      assert.ok(attempts, 'Expected an expression capture for this controlled run.')
      observation.expressionAttempts = attempts
    }
    corpusCaptures.set(freezeCapture(observation), observer?.runtimeDigest)
  }
  return {
    observations,
    controls: await runContinuationControls(api),
    ...(observer && { expressionRuntimeSha256: observer.runtimeDigest }),
  }
}
