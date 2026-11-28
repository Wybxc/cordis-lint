import assert from 'node:assert/strict'
import { test } from 'node:test'
import { runGroupedObservationEvidence } from '../../examples/agent-harness/grouped-observation-evidence.ts'

test(
  'one grouped prompt never exposes the split compilers’ mixed citation policy',
  { timeout: 20_000 },
  async () => {
    const { dynamic, staticAssembly } = await runGroupedObservationEvidence()
    const { chronologicalTrace: history, reactiveTrace, trace, checkpoints, cut, cutEnd } = dynamic
    assert.equal(dynamic.previous.build, 'review/internal')
    assert.equal(dynamic.mixed.build, 'worktree/internal')
    assert.equal(dynamic.mixed.sections[1][1], 'Source: drafts/private-review-notes.md')
    assert.equal(dynamic.published.build, 'worktree/public')
    assert.equal(dynamic.published.sections[1][1], 'Source withheld')
    assert.deepEqual(dynamic.published, staticAssembly.published)

    const group = reactiveTrace.find(({ kind }) => kind === 'watch-group')
    assert.ok(group)
    assert.deepEqual(
      group.sources.map(({ provider }) => provider),
      dynamic.sources,
    )
    assert.equal(group.tokens.length, 2)
    assert.ok(group.tokens.every((bucket) => bucket.length > 0))
    assert.notDeepEqual(group.tokens[0], group.tokens[1])

    const closed = history[cut].generations
    const removed = new Set(
      trace
        .filter(
          ({ kind, resource, generation }) =>
            kind === 'own' && resource === 'data' && closed.includes(generation),
        )
        .map(({ token }) => token),
    )
    assert.equal(removed.size, 2)
    const revisions = history
      .slice(cut + 1, cutEnd)
      .flatMap(({ kind, event }) =>
        kind === 'reactive' && event.watch === group.watch && event.kind === 'revision-group'
          ? [event]
          : [],
      )
    assert.equal(revisions.length, 1)
    assert.deepEqual(
      revisions[0].tokens,
      group.tokens.map((bucket) => bucket.filter((token) => !removed.has(token))),
    )
    assert.ok(
      revisions[0].tokens.every(
        (bucket, i) => bucket.length > 0 && bucket.length !== group.tokens[i].length,
      ),
    )
    assert.notDeepEqual(revisions[0].tokens[0], revisions[0].tokens[1])

    function groupEvents(from, to) {
      return history
        .slice(from, to)
        .flatMap(({ kind, event }) =>
          kind === 'reactive' && event.watch === group.watch ? [event] : [],
        )
    }
    const building = groupEvents(cutEnd, checkpoints.pendingReplacement)
    const attempts = building.filter(({ kind }) => kind === 'attempt')
    assert.equal(attempts.length, 1)
    assert.equal(attempts[0].revision, revisions[0].revision)
    assert.deepEqual(
      attempts[0].observations.map(({ value }) => JSON.parse(value).name),
      ['worktree', 'public'],
    )
    assert.ok(building.every(({ kind }) => kind !== 'publish'))
    const shown = groupEvents(checkpoints.pendingReplacement, checkpoints.published).filter(
      ({ kind }) => kind === 'publish',
    )
    assert.deepEqual(
      shown.map(({ draft, revision }) => [draft, revision]),
      [[attempts[0].draft, attempts[0].revision]],
    )

    const held = groupEvents(0, checkpoints.beforeWithdrawal).findLast(({ kind }) => kind === 'call')
    assert.ok(held && held.draft !== shown[0].draft)
    const drained = groupEvents(checkpoints.published, checkpoints.oldDrained)
    const ack = drained.findIndex(({ kind, call }) => kind === 'ack' && call === held.call)
    const release = drained.findIndex(
      ({ kind, draft, action }) => kind === 'lease' && draft === held.draft && action === 'released',
    )
    assert.ok(ack >= 0 && release > ack)

    const obsolete = groupEvents(checkpoints.oldDrained, checkpoints.lateAcquisition).find(
      ({ kind }) => kind === 'attempt',
    )
    assert.ok(obsolete)
    const latest = groupEvents(checkpoints.lateAcquisition, checkpoints.latestAfterSupersession).find(
      ({ kind }) => kind === 'publish',
    )
    assert.ok(latest && latest.draft !== obsolete.draft)
    const compensation = groupEvents(
      checkpoints.latestAfterSupersession,
      checkpoints.lateCompensated,
    ).filter(({ draft }) => draft === obsolete.draft)
    assert.ok(compensation.some(({ kind, action }) => kind === 'lease' && action === 'acquired'))
    assert.ok(compensation.some(({ kind, action }) => kind === 'lease' && action === 'released'))
    assert.ok(compensation.every(({ kind }) => kind !== 'publish'))
  },
)
