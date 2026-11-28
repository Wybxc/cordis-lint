import assert from 'node:assert/strict'
import { setImmediate as nextTurn } from 'node:timers/promises'
import { holdCompilation, withGroupedPrompt } from './grouped-observation-evidence.ts'
import { eventually, readGate } from './prompt-publication-domain.ts'

function observe(work: Promise<void>) {
  let complete = false
  const done = work.then(() => {
    complete = true
  })
  return { done, complete: () => complete }
}

/** Runs real HTTP calls across the readiness, retirement, and owner teardown boundaries. */
export function runGroupedSettlementEvidence() {
  return withGroupedPrompt(
    true,
    async (app) => {
      const { runtime, workspace, grouped, split, review, publisher, capture, queuedLatest } = app
      const { splitPolicy, groupedPolicy, obsolete } = workspace
      assert.ok(review && splitPolicy && groupedPolicy && obsolete)
      const owner = () =>
        runtime.inspect().instances.find(({ component }) => component === 'grouped prompt compiler')
      const closed = (key: string) =>
        workspace.actions
          .filter(([op, label]) => op === 'close' && (label === key || label === key + '-manifest'))
          .map(([, label]) => label)
      const open = (key: string) =>
        workspace.actions.some(([op, label]) => op === 'open' && label === key)
      async function released(key: string) {
        await eventually(() => closed(key).length >= 2, Boolean)
        assert.deepEqual(closed(key), [key, key + '-manifest'])
      }
      const checkpoints: Record<string, number> = { queuedLatest }
      const mark = (name: string) => {
        checkpoints[name] = capture()
      }
      const oldGate = readGate()
      const presentGate = readGate()
      const ownerObsolete = holdCompilation()
      const pending: Promise<unknown>[] = []
      try {
        const previous = await grouped.get()
        assert.equal(previous.status, 200)
        assert.equal(previous.build, 'review/internal')
        const oldReply = grouped.hold(oldGate)
        pending.push(oldReply)
        assert.equal(await Promise.race([oldGate.entered.promise, oldReply]), previous.build)

        await app.dispose(review)
        await Promise.all([splitPolicy.wait(), groupedPolicy.wait()])
        const latest = observe(runtime.settle())
        pending.push(latest.done)
        await nextTurn()
        assert.equal(latest.complete(), false)
        assert.deepEqual(await grouped.get(), previous)
        mark('awaitLatest')

        groupedPolicy.resume.resolve()
        splitPolicy.resume.resolve()
        await latest.done
        const fresh = await grouped.get()
        assert.equal(fresh.status, 200)
        assert.equal(fresh.build, 'worktree/public')
        assert.deepEqual(await split.get(), fresh)
        assert.deepEqual(closed('prompt-0'), [])

        const overlay = app.restrict()
        await obsolete.wait()
        assert.ok(open('prompt-2'))
        await app.dispose(overlay)
        await runtime.settle()
        assert.ok(open('prompt-3'))
        assert.equal(owner()?.phase, 'active')
        assert.deepEqual(await grouped.get(), fresh)
        assert.deepEqual(closed('prompt-0'), [])
        assert.deepEqual(closed('prompt-2'), [])
        assert.equal(workspace.signals.get('prompt-2')?.aborted, true)
        mark('activeObsolete')

        const currentReply = grouped.hold(presentGate)
        pending.push(currentReply)
        assert.equal(await Promise.race([presentGate.entered.promise, currentReply]), fresh.build)
        const retirement = observe(runtime.drainRetired())
        pending.push(retirement.done)
        await nextTurn()
        assert.equal(retirement.complete(), false)
        assert.deepEqual(closed('prompt-3'), [])
        mark('retiredDrainPending')

        oldGate.resume.resolve()
        assert.deepEqual(await oldReply, previous)
        await released('prompt-0')
        assert.equal(retirement.complete(), false)
        assert.deepEqual(closed('prompt-2'), [])
        mark('oldPublishedDrained')

        obsolete.resume.resolve()
        await retirement.done
        assert.deepEqual(closed('prompt-2'), ['prompt-2', 'prompt-2-manifest'])
        assert.deepEqual(closed('prompt-3'), [])
        assert.equal(owner()?.phase, 'active')
        assert.ok((owner()?.callsAndDependents ?? 0) > 0)
        mark('retiredDrainedWhileServing')

        // Keep one more acquisition and the admitted latest read in flight during owner teardown.
        workspace.obsolete = ownerObsolete
        app.restrict()
        await ownerObsolete.wait()
        assert.ok(open('prompt-4'))
        const disposed = observe(app.dispose(publisher))
        const settled = observe(runtime.settle())
        pending.push(disposed.done, settled.done)
        await nextTurn()
        assert.equal(disposed.complete(), false)
        assert.equal(settled.complete(), false)
        assert.equal(owner()?.phase, 'draining')
        assert.deepEqual(closed('prompt-3'), [])
        assert.deepEqual(closed('prompt-4'), [])
        assert.deepEqual(await grouped.get(), { status: 404 })
        assert.equal((await split.get()).status, 200)
        mark('ownerDraining')

        presentGate.resume.resolve()
        assert.deepEqual(await currentReply, fresh)
        await released('prompt-3')
        assert.equal(disposed.complete(), false)
        assert.equal(settled.complete(), false)
        assert.deepEqual(closed('prompt-4'), [])
        assert.equal(owner()?.phase, 'draining')
        mark('ownerOnlyObsolete')

        ownerObsolete.resume.resolve()
        await Promise.all([disposed.done, settled.done])
        assert.deepEqual(closed('prompt-4'), ['prompt-4', 'prompt-4-manifest'])
        assert.equal(owner(), undefined)
        mark('ownerFinished')
        return { checkpoints, previous, fresh }
      } finally {
        groupedPolicy.resume.resolve()
        splitPolicy.resume.resolve()
        obsolete.resume.resolve()
        ownerObsolete.resume.resolve()
        oldGate.resume.resolve()
        presentGate.resume.resolve()
        await Promise.allSettled(pending)
      }
    },
    { dependentManifest: true },
  )
}
