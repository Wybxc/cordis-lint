import assert from 'node:assert/strict'
import { wireChronological } from '../../../verification/conformance/chronological-managed.mjs'
import { runFixture } from '../../dsh-free-search-settings/fixture/run.mjs'

export function verifyWhaleRetirement(replay) {
  const { status, chronology } = runFixture('whale', { traceChronological: true })
  assert.equal(status, 0)
  const { trace, oldGeneration } = chronology
  const oldCut = trace.findIndex(
    (receipt) =>
      receipt.kind === 'visibility-cut' &&
      receipt.action === 'close' &&
      receipt.generations.includes(oldGeneration),
  )
  assert.ok(oldCut >= 0)
  const end = trace.findIndex(({ kind }, index) => index > oldCut && kind === 'visibility-end')
  const queued = trace.findIndex(
    ({ kind, generation }) => kind === 'cleanup-queued' && generation === oldGeneration,
  )
  assert.ok(end > oldCut && queued > end)
  const tape = [...trace.map(wireChronological), 'joint-complete']
  const early = end + 1
  check(tape)
  check([...tape.slice(0, early), 'cleanup-queued ' + oldGeneration, ...tape.slice(early)], early)
  console.log(
    `Rocq Whale retirement: ${trace.length} real receipts and one refused early cleanup enqueue.`,
  )

  function check(commands, refused = -1) {
    const rows = replay(commands.join('\n') + '\n')
      .trimEnd()
      .split('\n')
      .map(JSON.parse)
    assert.equal(rows.length, commands.length)
    for (const [index, { accepted }] of rows.entries()) {
      assert.equal(accepted, index !== refused, 'Whale receipt ' + (index + 1) + ' ' + commands[index])
    }
  }
}
