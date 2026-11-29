import assert from 'node:assert/strict'
import { wireChronological } from './chronological-managed.mjs'
import { wireDirectLifecycle } from './direct-lifecycle.mjs'
import { createPublicationFixture, oldPublication } from './publication-lease-evidence.mjs'

/** The old SQLite publication survives its reader while an obsolete draft acquires late. */
export async function runManagedCleanEvidence(api, { throwAfterRelease = false } = {}) {
  const failure = throwAfterRelease
    ? new Error('late SQLite driver failed after closing its handle')
    : undefined
  const rig = createPublicationFixture(api, {
    holdNextAcquisition: true,
    lateReleaseFailure: failure,
  })
  const { actions, late, runtime } = rig
  const reader = rig.pause()
  const direct = []
  const chronology = []
  const checkpoints = {}
  function mark(name) {
    direct.push(...runtime.takeLifecycleTrace())
    chronology.push(...runtime.takeChronologicalTrace())
    checkpoints[name] = { direct: direct.length, chronological: chronology.length }
  }
  let retained, retirePublisher
  let publisherRetired = false
  try {
    await runtime.settle()
    retained = rig.run({ mode: 'publication', pause: reader })
    const first = await Promise.race([reader.entered.promise, retained])
    assert.deepEqual(first.summary, oldPublication.summary)
    rig.update()
    const signal = await late.acquire.entered.promise

    retirePublisher = rig.retirePublisher().then(() => {
      publisherRetired = true
    })
    assert.equal(publisherRetired, false)
    assert.deepEqual(actions, ['open:0'])
    mark('heldReader')

    reader.resume.resolve()
    assert.deepEqual(await retained, { kind: 'value', value: oldPublication })
    await rig.retireReader()
    assert.equal(signal.aborted, true)
    assert.equal(publisherRetired, false)
    assert.deepEqual(actions, ['open:0', 'close:0'])
    mark('pendingAcquisition')

    late.acquire.resume.resolve()
    await late.release.entered.promise
    assert.equal(late.prepared, false, 'The obsolete builder must never receive the SQLite handle.')
    assert.equal(publisherRetired, false)
    assert.deepEqual(actions, ['open:0', 'close:0', 'open:1'])
    mark('pendingCompensation')

    late.release.resume.resolve()
    await retirePublisher
    assert.equal(late.prepared, false)
    assert.deepEqual(actions, ['open:0', 'close:0', 'open:1', 'close:1'])
    mark('publisherRetired')
  } finally {
    reader.resume.resolve()
    late.acquire.resume.resolve()
    late.release.resume.resolve()
    await Promise.allSettled([retained, retirePublisher])
    await rig.close()
  }
  mark('finished')
  const { instances, cleanupFailures } = runtime.inspect()
  assert.deepEqual(instances, [])
  assert.equal(cleanupFailures.length, failure === undefined ? 0 : 1)
  if (failure !== undefined) {
    const { provider } = chronology.find(({ kind }) => kind === 'publication-open')
    const { instance } = direct.find(
      ({ kind, generation }) => kind === 'begin' && generation === provider,
    )
    const [report] = cleanupFailures
    assert.equal(report.instance, instance)
    assert.equal(report.generation, provider)
    assert.equal(report.error, failure)
  }
  return { direct, chronology, checkpoints, outcome: failure === undefined ? 'released' : 'leaked' }
}

export function compareManagedCleanOutcomes(released, leaked) {
  assert.equal(released.outcome, 'released')
  assert.equal(leaked.outcome, 'leaked')
  assert.deepEqual(leaked.direct, released.direct)
  assert.deepEqual(leaked.checkpoints, released.checkpoints)
  const index = at(
    leaked.chronology,
    ({ kind, event }) => kind === 'reactive' && event.kind === 'lease' && event.action === 'leaked',
    'Exactly one late cleanup error is recorded.',
  )
  const normalized = [...leaked.chronology]
  const receipt = normalized[index]
  normalized[index] = { ...receipt, event: { ...receipt.event, action: 'released' } }
  assert.deepEqual(normalized, released.chronology)
}

const at = (trace, predicate, why) => {
  const matches = trace.flatMap((event, index) => (predicate(event) ? [index] : []))
  assert.equal(matches.length, 1, why)
  return matches[0]
}
const rows = (replay, commands) => {
  const replies = replay(commands.join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(replies.length, commands.length)
  return replies.map(({ accepted }) => accepted)
}

export function verifyManagedCleanEvidence(directReplay, chronologicalReplay, evidence) {
  const { direct, chronology, checkpoints, outcome } = evidence
  const { heldReader, pendingAcquisition, pendingCompensation, publisherRetired } = checkpoints
  const leaseAt = at(chronology, ({ kind }) => kind === 'publication-open', 'One held publication.')
  const { watch, draft, provider, parent, scope } = chronology[leaseAt]
  const acquireAt = at(
    chronology,
    ({ kind, event }) =>
      kind === 'reactive' &&
      event.kind === 'lease' &&
      event.watch === watch &&
      event.draft !== draft &&
      event.action === 'start',
    'One active replacement lease enters its driver.',
  )
  const later = chronology[acquireAt].event.draft
  const leaseAction = (action) => (receipt) =>
    receipt.kind === 'reactive' &&
    receipt.event.kind === 'lease' &&
    receipt.event.watch === watch &&
    receipt.event.draft === later &&
    receipt.event.action === action
  const closedWatch = at(
    chronology,
    ({ kind, event }) => kind === 'reactive' && event.kind === 'close' && event.watch === watch,
    'The watch closes before user or compensation releases.',
  )
  const readerAck = at(
    chronology,
    ({ kind, event }) => kind === 'lifecycle' && event.kind === 'ack' && event.call === parent,
    'Physical parent Ack must exist.',
  )
  const leaseClosed = at(
    chronology,
    ({ kind, scope: child }) => kind === 'publication-close' && child === scope,
    'The held publication release must be checked before its parent settles.',
  )
  assert.ok(leaseAt < acquireAt && acquireAt < closedWatch && closedWatch < heldReader.chronological)
  assert.ok(heldReader.chronological <= leaseClosed && leaseClosed < readerAck)
  assert.ok(readerAck < pendingAcquisition.chronological)
  assert.ok(
    chronology
      .slice(closedWatch, heldReader.chronological)
      .some(({ kind }) => kind === 'visibility-end'),
    'The owner close visibility cut must finish before host drain.',
  )
  const lateWord = chronology.slice(pendingAcquisition.chronological, pendingCompensation.chronological)
  const ticket = chronology[acquireAt].event.ticket
  assert.deepEqual(
    lateWord,
    [
      { kind: 'lease', ticket, action: 'acquired' },
      { kind: 'attempt-end', successful: false },
      { kind: 'retire' },
      { kind: 'lease', ticket, action: 'claim' },
    ].map((event) => ({ kind: 'reactive', event: { ...event, watch, draft: later } })),
  )
  assert.equal(pendingAcquisition.direct, pendingCompensation.direct)
  assert.ok(!chronology.some(leaseAction('prepared')))

  const compensated = at(chronology, leaseAction(outcome), 'Late cleanup reports its outcome once.')
  assert.ok(!chronology.some(leaseAction(outcome === 'released' ? 'leaked' : 'released')))
  const draftFinished = at(
    chronology,
    ({ kind, event }) =>
      kind === 'reactive' && event.kind === 'finish' && event.watch === watch && event.draft === later,
    'The obsolete draft finishes only after compensation.',
  )
  const clean = at(
    chronology,
    ({ kind, event }) =>
      kind === 'lifecycle' && event.kind === 'clean' && event.generation === provider,
    'One executed physical Clean for the watched generation.',
  )
  assert.equal(compensated, pendingCompensation.chronological)
  assert.equal(draftFinished, compensated + 1)
  assert.equal(clean, draftFinished + 1)
  assert.ok(clean < publisherRetired.chronological)

  const physical = direct.map(wireDirectLifecycle)
  const tape = chronology.map(wireChronological)
  const sameClean = tape[clean]
  assert.equal(sameClean, 'clean ' + provider)
  const physicalClean = at(
    direct,
    ({ kind, generation }) => kind === 'clean' && generation === provider,
    'One physical Clean in the original Joint projection.',
  )
  assert.equal(pendingAcquisition.direct, physicalClean)
  assert.equal(physical[physicalClean], sameClean)
  assert.ok(rows(directReplay, [...physical, 'joint-complete']).every(Boolean))
  const beforeReaderAck = rows(directReplay, [...physical.slice(0, heldReader.direct), sameClean])
  assert.ok(beforeReaderAck.slice(0, -1).every(Boolean))
  assert.equal(beforeReaderAck.at(-1), false)
  const withoutManagedLedger = rows(directReplay, [
    ...physical.slice(0, pendingAcquisition.direct),
    sameClean,
  ])
  assert.ok(withoutManagedLedger.every(Boolean), 'The physical share alone permits this exact cleanup.')
  const blocked = [
    [pendingAcquisition.chronological, 'acquisition still pending'],
    [pendingCompensation.chronological, 'late handle claimed but release still pending'],
    [draftFinished, 'driver reported ' + outcome + ' but the obsolete draft is still retiring'],
  ]
  const complete = [...tape, 'joint-complete']
  const expected = rows(chronologicalReplay, complete)
  for (const [index, command] of complete.entries())
    assert.equal(expected[index], true, 'Managed chronology at receipt ' + index + ': ' + command)
  for (const [index, why] of blocked) {
    const detected = rows(chronologicalReplay, [
      ...complete.slice(0, index),
      sameClean,
      ...complete.slice(index),
    ])
    assert.equal(detected[index], false, 'Managed chronology allowed Clean with ' + why)
    detected.splice(index, 1)
    assert.deepEqual(detected, expected)
  }
  return { receipts: chronology.length, physicalReceipts: direct.length, blocked: blocked.length }
}
