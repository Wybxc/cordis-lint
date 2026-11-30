import assert from 'node:assert/strict'
import { readFile } from 'node:fs/promises'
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
  const held = Promise.withResolvers()
  const reason = new Error('first branch failed while the second was held')
  const first = { done: failed.promise.then(() => undefined) }
  let finished = false
  const second = { done: held.promise.then(() => (finished = true)) }
  const joined = Promise.all([first.done, second.done])
  const rejection = assert.rejects(joined, (error) => error === reason)
  try {
    failed.reject(reason)
    await rejection
    assert.equal(finished, false, 'rejection leaves second branch pending')
  } finally {
    held.resolve()
    await second.done
  }
  assert.equal(finished, true)
  return { aggregateRejectedBeforeSecondDerivedFinished: true }
}

console.log(
  JSON.stringify(
    {
      node: process.version,
      groupedSettlement: await observeGroupedSettlement(),
      earlyRejectionControl: await observeEarlyRejection(),
    },
    null,
    2,
  ),
)
