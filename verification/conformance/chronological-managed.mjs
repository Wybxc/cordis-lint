import assert from 'node:assert/strict'
import { wireDirectLifecycle } from './direct-lifecycle.mjs'
import { wireManagedUpdate } from './managed-update.mjs'

const list = (items) => (items.length ? items.join(',') : '-')
const utf16 = (value) => list(Array.from({ length: value.length }, (_, i) => value.charCodeAt(i)))
const authority = (grant) => (grant ? `${grant.projection}:${grant.member}` : '-')

export function wireChronological(receipt) {
  const { kind, event } = receipt
  switch (kind) {
    case 'lifecycle': {
      if (event.kind === 'provide' && event.derive) {
        const { watch, service, provider, position, authority: grant } = event.derive
        return `derive-provide ${event.generation} ${event.service} ${watch} ${service} ${provider} ${position} ${authority(grant)}`
      }
      if (event.kind === 'own' && event.data) {
        const [lane, provider] = event.binding
        const { position, priority, value } = event.data
        return `data-own ${event.generation} ${event.token} ${lane} ${provider} ${position} ${priority} ${utf16(value)} ${authority(event.authority)}`
      }
      return wireDirectLifecycle(event)
    }
    case 'reactive':
      if (event.kind === 'watch') {
        assert.ok(Number.isSafeInteger(event.service))
        return `reactive watch ${event.watch} ${event.owner} ${event.provider} ${event.service} ${list(event.tokens)}`
      }
      if (event.kind === 'attempt') {
        const { watch, revision, draft, observation } = event
        assert.ok(observation, 'A chronological attempt records the actual observed value.')
        const value = observation.kind === 'value' ? utf16(observation.value) : '-'
        return `reactive attempt ${watch} ${revision} ${draft} ${observation.kind} ${value}`
      }
      return 'reactive ' + wireManagedUpdate(event)
    case 'visibility-cut':
      return `visibility-cut ${receipt.action} ${list(receipt.generations)}`
    case 'visibility-end':
      return kind
    default:
      throw new TypeError('Unrecognized chronological receipt ' + kind)
  }
}

function replayReceipts(replay, commands) {
  assert.ok(commands.length)
  const replies = replay(commands.join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(replies.length, commands.length)
  return replies.map(({ accepted }) => accepted)
}

function verifyChronology(replay, trace, note) {
  const commands = [...trace.map(wireChronological), 'joint-complete']
  const accepted = replayReceipts(replay, commands)
  for (const [i, command] of commands.entries()) {
    assert.equal(accepted[i], true, `Chronological ${note} step ${i + 1}: ${command}`)
  }
}

function closeOfCut(trace, start) {
  const end = trace.findIndex(({ kind }, index) => index > start && kind === 'visibility-end')
  assert.ok(end >= 0, 'A measured visibility cut must finish.')
  return end
}

function rejectVariant(replay, trace, index, through, replacements, reason) {
  assert.ok(index >= 0 && through >= index, reason)
  const prefix = trace.slice(0, index).map(wireChronological)
  const changed = [...replacements, ...trace.slice(index + 1, through + 1)].map(wireChronological)
  const accepted = replayReceipts(replay, [...prefix, ...changed])
  assert.ok(accepted.slice(0, prefix.length).every(Boolean), 'The unmodified prefix must replay.')
  assert.ok(accepted.slice(prefix.length).includes(false), `Accepted invalid evidence: ${reason}`)
}

function reactive(kind) {
  return (entry) => entry.kind === 'reactive' && entry.event.kind === kind
}

function dataOwn(receipt) {
  return receipt.kind === 'lifecycle' && receipt.event.kind === 'own' && receipt.event.data
}

function deriveProvide(receipt) {
  return receipt.kind === 'lifecycle' && receipt.event.kind === 'provide' && receipt.event.derive
}

function withEvent(receipt, fields) {
  return { ...receipt, event: { ...receipt.event, ...fields } }
}

function verifyPossibleMisreports(replay, trace) {
  const watchAt = trace.findIndex(reactive('watch'))
  const revisionAt = trace.findIndex(reactive('revision'))
  const intentAt = trace.findIndex(deriveProvide)
  const attemptAt = trace.findIndex(
    (entry) => reactive('attempt')(entry) && entry.event.observation?.kind === 'value',
  )
  assert.ok(watchAt >= 0 && revisionAt > watchAt && intentAt >= 0 && attemptAt > watchAt)
  const watch = trace[watchAt]
  const revision = trace[revisionAt]
  const watched = trace[intentAt].event.derive
  const end = closeOfCut(trace, revisionAt)

  rejectVariant(replay, trace, revisionAt, end, [], 'omit the watched revision at a genuine cut')
  rejectVariant(replay, trace, end, end + 1, [], 'run ordinary work before a cut has ended')
  rejectVariant(
    replay,
    trace,
    revisionAt,
    end,
    [revision, revision],
    'duplicate one revision inside its cut',
  )
  rejectVariant(
    replay,
    trace,
    intentAt,
    closeOfCut(trace, watchAt),
    [withEvent(trace[intentAt], { derive: undefined })],
    'claim a watch without its accepted derive provision',
  )
  rejectVariant(
    replay,
    trace,
    attemptAt,
    attemptAt,
    [withEvent(trace[attemptAt], { observation: { kind: 'value', value: '"unobserved"' } })],
    'feed an admitted builder a value different from the recomputed priority observation',
  )

  const sameProvider = (entry) =>
    dataOwn(entry) &&
    entry.event.binding[0] === watched.service &&
    entry.event.binding[1] === watched.provider
  const future = trace.find(
    (entry, i) => i > watchAt && sameProvider(entry) && entry.event.data.position === watched.position,
  )
  assert.ok(future, 'The run must contribute to the watched bucket after subscription.')
  rejectVariant(
    replay,
    trace,
    watchAt,
    closeOfCut(trace, watchAt),
    [withEvent(watch, { tokens: [...watch.event.tokens, future.event.token] })],
    'read a token from the future at the initial cut',
  )

  const neighbor = trace.find(
    (entry, i) =>
      i < revisionAt && sameProvider(entry) && entry.event.data.position !== watched.position,
  )
  assert.ok(neighbor, 'The run must record owned data at a different key of the same binding.')
  const polluted = [...revision.event.tokens.slice(0, -1), neighbor.event.token]
  rejectVariant(
    replay,
    trace,
    revisionAt,
    end,
    [withEvent(revision, { tokens: polluted })],
    'substitute an adjacent key token from the same physical generation',
  )
}

export function verifyChronologicalManagedUpdates(replay, dynamic, staticAssembly, batch, priority) {
  verifyChronology(replay, dynamic.chronologicalTrace, 'dynamic prompt')
  verifyChronology(replay, staticAssembly.chronologicalTrace, 'fresh prompt')
  verifyPossibleMisreports(replay, dynamic.chronologicalTrace)

  const trace = batch.chronologicalTrace
  verifyChronology(replay, trace, 'atomic chained retirement')
  const cut = trace.findIndex(
    ({ kind, generations, action }) =>
      kind === 'visibility-cut' && action === 'close' && generations.length > 1,
  )
  assert.ok(cut >= 0)
  const observations = priority.chronologicalTrace
  verifyChronology(replay, observations, 'canonical priority observations')
  const projected = observations.findIndex(
    (entry) => deriveProvide(entry) && entry.event.derive.authority,
  )
  assert.ok(projected >= 0, 'The priority fixture must declare an exact projected observation.')
  const receipt = observations[projected]
  rejectVariant(
    replay,
    observations,
    projected,
    projected,
    [withEvent(receipt, { derive: { ...receipt.event.derive, authority: undefined } })],
    'use base observation authority when the captured declaration only grants a projection',
  )
  const { generations } = trace[cut]
  rejectVariant(
    replay,
    trace,
    cut,
    closeOfCut(trace, cut),
    [{ ...trace[cut], generations: generations.slice(0, -1) }],
    'split a multi-generation closure into a partial visibility cut',
  )
  console.log(
    `Rocq chronological watched membership: ${
      dynamic.chronologicalTrace.length +
      staticAssembly.chronologicalTrace.length +
      trace.length +
      priority.chronologicalTrace.length
    } receipts and 9 rejected variants.`,
  )
}
