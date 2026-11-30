import assert from 'node:assert/strict'
import { open, readFile } from 'node:fs/promises'
import { setImmediate as nextTurn } from 'node:timers/promises'
import { promiseHooks } from 'node:v8'
import { runGroupedSettlementEvidence } from '../../examples/agent-harness/grouped-settlement-evidence.ts'

async function observeGroupedSettlement() {
  const path = '../../examples/agent-harness/grouped-settlement-evidence.ts'
  const source = (await readFile(new URL(path, import.meta.url), 'utf8')).split('\n')
  // Bind V8 frames to unique source expressions so line shifts do not change the probe.
  function site(expression) {
    const rows = source.flatMap((line, index) => (line.includes(expression) ? [index + 1] : []))
    assert.equal(rows.length, 1, expression)
    return `grouped-settlement-evidence.ts:${rows[0]}:`
  }

  const thenSite = site('const done = work.then(')
  const allSite = site('await Promise.all([disposed.done, settled.done])')
  const observations = [
    { name: 'dispose', site: site('observe(app.dispose(publisher))'), pairs: [] },
    { name: 'settle', site: site('const settled = observe(runtime.settle())'), pairs: [] },
  ]
  const atJoin = []
  const resolutions = new WeakMap()
  const executions = new WeakMap()
  let clock = 0

  // Promise hooks keep the original program and its Promise methods untouched.
  const stop = promiseHooks.createHook({
    init(promise, parent) {
      const frames = new Error().stack
        .split('\n')
        .slice(2)
        .filter((frame) => !frame.includes('node:internal/promise_hooks:'))
        .slice(0, 3)
      const index = frames.findIndex((frame) => frame.includes(thenSite))
      if (index >= 0) {
        for (const entry of observations) {
          if (frames[index + 1]?.includes(entry.site)) {
            entry.pairs.push({ original: parent, derived: promise })
          }
        }
      }
      if (frames.some((frame) => frame.includes(allSite))) atJoin.push({ promise, parent })
    },
    settled(promise) {
      resolutions.set(promise, ++clock)
    },
    before(promise) {
      if (!executions.has(promise)) executions.set(promise, ++clock)
    },
  })
  let evidence
  try {
    evidence = await runGroupedSettlementEvidence()
  } finally {
    stop()
  }

  const pairs = observations.map(({ name, pairs }) => {
    assert.equal(pairs.length, 1, `one authored then invocation for ${name}`)
    assert.ok(pairs[0].original instanceof Promise, `original ${name} promise`)
    return { name, ...pairs[0] }
  })
  const roots = atJoin.filter(({ parent }) => parent === undefined)
  assert.equal(roots.length, 1, 'one aggregate promise')
  const aggregate = roots[0].promise
  const consumers = atJoin.filter(({ parent }) => parent !== undefined && parent !== aggregate)
  assert.equal(consumers.length, pairs.length, 'one Promise.all reaction per selected field')
  for (const [index, { original, derived }] of pairs.entries()) {
    assert.equal(consumers[index].parent, derived, 'Promise.all reads the authored derived field')
    assert.ok(resolutions.get(original) < resolutions.get(derived), 'original before derived')
    assert.ok(resolutions.get(derived) < resolutions.get(aggregate), 'derived before aggregate')
  }
  const continuations = atJoin.filter(({ parent }) => parent === aggregate)
  assert.equal(continuations.length, 1, 'one await continuation of the aggregate')
  const continuation = continuations[0].promise
  assert.ok(resolutions.get(aggregate) < executions.get(continuation), 'aggregate before await resumes')
  const operands = pairs.flatMap(({ original, derived }) => [original, derived])
  assert.equal(new Set([...operands, aggregate]).size, 5)

  const { checkpoints } = evidence
  return {
    distinctPromises: 5,
    selected: pairs.map(({ name }) => `${name}.done (derived)`),
    aggregateFulfilled: true,
    observedOrder: [
      'each original before its derived promise',
      'both derived promises before the aggregate',
      'aggregate before await resumes',
    ],
    checkpoints: {
      ownerDraining: checkpoints.ownerDraining,
      ownerOnlyObsolete: checkpoints.ownerOnlyObsolete,
      ownerFinished: checkpoints.ownerFinished,
    },
  }
}

async function observeEarlyRejection() {
  const failed = Promise.withResolvers()
  const permit = Promise.withResolvers()
  const file = await open(new URL(import.meta.url))
  const descriptor = file.fd
  const reason = new Error('first branch failed while the file was held')
  const receipt = Object.freeze({ released: true })
  const first = { done: failed.promise.then(() => undefined) }
  const second = {
    done: permit.promise.then(async () => {
      await file.close()
      return receipt
    }),
  }
  const selected = /** @type {const} */ ([first.done, second.done])
  const rejection = assert.rejects(Promise.all(selected), (error) => error === reason)
  let allSettledFinished = false
  const drained = Promise.allSettled(selected).finally(() => {
    allSettledFinished = true
  })
  try {
    failed.reject(reason)
    await rejection
    await nextTurn()
    assert.equal(file.fd, descriptor, 'Promise.all rejected while the file was still open')
    assert.equal(allSettledFinished, false, 'Promise.allSettled still waits for the held release')

    permit.resolve()
    const [failure, release] = await drained
    assert.equal(file.fd, -1)
    assert.ok(failure.status === 'rejected' && release.status === 'fulfilled')
    assert.equal(failure.reason, reason)
    assert.equal(release.value, receipt)
    return {
      aggregateRejectedBeforeSecondDerivedFinished: true,
      allSettledPendingWhileFileOpen: true,
      allSettledFulfilledAfterFileClose: true,
      selectedOutcomes: [failure.status, release.status],
      preservedReasonAndReleaseReceipt: true,
    }
  } finally {
    permit.resolve()
    await drained
  }
}

async function pendingThroughFinally(close, enterFinally) {
  try {
    return close
  } finally {
    await enterFinally()
  }
}

const protectedCompletions = [
  {
    name: 'normal finally preserves return adoption',
    waitsForClose: true,
    run: pendingThroughFinally,
  },
  {
    name: 'finally return replaces the pending adoption',
    replacement: true,
    async run(close, enterFinally, replacement) {
      try {
        return close
      } finally {
        await enterFinally()
        return replacement
      }
    },
  },
  {
    name: 'finally rejection replaces the pending adoption',
    rejects: true,
    run: pendingThroughFinally,
  },
  {
    name: 'explicit await joins before finally rejects',
    waitsForClose: true,
    finallyAfterClose: true,
    rejects: true,
    async run(close, enterFinally) {
      try {
        return await close
      } finally {
        await enterFinally()
      }
    },
  },
  {
    name: 'finally joins the exact operand before rejecting',
    waitsForClose: true,
    rejects: true,
    async run(close, enterFinally) {
      try {
        return close
      } finally {
        const completion = enterFinally()
        await close
        await completion
      }
    },
  },
]

async function observeProtectedCompletion(scenario) {
  const file = await open(new URL(import.meta.url))
  const descriptor = file.fd
  const permit = Promise.withResolvers()
  const finalizer = Promise.withResolvers()
  // The finalizer may be selected only after the close settles.
  void finalizer.promise.catch(() => {})
  const receipt = Object.freeze({ closed: true })
  const replacement = Object.freeze({ overridden: true })
  const rejection = new Error('controlled finally rejection')
  const expected = scenario.rejects
    ? { kind: 'rejected', value: rejection }
    : { kind: 'fulfilled', value: scenario.replacement ? replacement : receipt }
  const order = []
  const close = permit.promise.then(async () => {
    await file.close()
    order.push('file-closed')
    return receipt
  })
  const wrapped = scenario.run(
    close,
    () => {
      order.push('finally-entered')
      return finalizer.promise
    },
    replacement,
  )
  let observed
  const finished = wrapped.then(
    (value) => {
      observed = { kind: 'fulfilled', value }
      order.push('wrapper-settled')
      return observed
    },
    (error) => {
      observed = { kind: 'rejected', value: error }
      order.push('wrapper-settled')
      return observed
    },
  )

  try {
    assert.notEqual(wrapped, close)
    if (scenario.rejects) finalizer.reject(rejection)
    else finalizer.resolve()
    await nextTurn()

    const beforeClose = {
      finallyEntered: order.includes('finally-entered'),
      wrapper: observed?.kind ?? 'pending',
      descriptorOpen: file.fd === descriptor,
    }
    assert.equal(beforeClose.finallyEntered, !scenario.finallyAfterClose, scenario.name)
    assert.equal(beforeClose.wrapper, scenario.waitsForClose ? 'pending' : expected.kind, scenario.name)
    assert.ok(beforeClose.descriptorOpen, scenario.name)

    permit.resolve()
    const result = await finished
    assert.equal(await close, receipt)
    assert.equal(file.fd, -1)
    assert.equal(result.kind, expected.kind)
    assert.equal(result.value, expected.value)
    assert.equal(
      order.indexOf('file-closed') < order.indexOf('wrapper-settled'),
      Boolean(scenario.waitsForClose),
      scenario.name,
    )
    assert.deepEqual(order.toSorted(), ['file-closed', 'finally-entered', 'wrapper-settled'])
    return { scenario: scenario.name, beforeClose, order, outcome: result.kind }
  } finally {
    permit.resolve()
    finalizer.resolve()
    await Promise.allSettled([close, finished])
    if (file.fd !== -1) await file.close()
  }
}

async function observeProtectedCompletions() {
  const observations = []
  for (const scenario of protectedCompletions) {
    observations.push(await observeProtectedCompletion(scenario))
  }
  return observations
}

console.log(
  JSON.stringify(
    {
      node: process.version,
      groupedSettlement: await observeGroupedSettlement(),
      earlyRejectionControl: await observeEarlyRejection(),
      protectedCompletion: await observeProtectedCompletions(),
    },
    null,
    2,
  ),
)
