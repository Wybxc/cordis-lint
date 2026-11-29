import assert from 'node:assert/strict'

/** Replay the authenticated subject capture inside the native two-provider reference. */
export function verifyQualifiedIntersectEvidence(replay, { trace, attachments, peerGeneration }) {
  const commands = []
  const expected = []
  for (const { event, begins } of attachments) {
    const { service: lane, subject } = event
    assert.notEqual(peerGeneration, subject)
    for (const index of begins) {
      const { view } = trace[index]
      assert.deepEqual(view, [[lane, subject]])
      const [capture] = view
      const command = (selected, binding) =>
        [lane, peerGeneration, subject, selected, ...binding].join(' ')
      commands.push(
        command(subject, capture),
        command(peerGeneration, [lane, peerGeneration]),
        command(peerGeneration, capture),
      )
      expected.push([
        [lane, subject],
        [lane, peerGeneration],
      ])
    }
  }
  assert.ok(expected.length > 0)
  const results = replay(commands.join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(results.length, commands.length)
  for (const [index, [subject, peer]] of expected.entries()) {
    const [actual, alternate, mismatched] = results.slice(index * 3, index * 3 + 3)
    assert.equal(actual.accepted, true)
    assert.equal(alternate.accepted, true)
    assert.deepEqual(actual.binding.slice(0, 2), subject)
    assert.deepEqual(alternate.binding.slice(0, 2), peer)
    assert.notEqual(actual.binding[2], alternate.binding[2])
    assert.deepEqual(mismatched, { accepted: false })
  }
  return expected.length
}

/** Compare the two authenticated pending intervals to native attachment schedules. */
export function verifyQualifiedPendingAttachments(replay, { closed, started }) {
  const inputs = [
    ['cancel', closed],
    ['delayed', started],
  ].map(([action, { attachment, peerGeneration }]) => {
    const { service, subject } = attachment
    assert.notEqual(peerGeneration, subject)
    return [action, service, peerGeneration, subject].join(' ')
  })
  const accepted = replay(inputs.join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.deepEqual(accepted, [{ accepted: true }, { accepted: true }])
  return inputs.length
}
