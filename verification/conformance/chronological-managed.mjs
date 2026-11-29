import assert from 'node:assert/strict'
import { wireDirectLifecycle } from './direct-lifecycle.mjs'
import { wireManagedUpdate, wireVector } from './managed-update.mjs'

const list = (items) => (items.length ? items.join(',') : '-')
const utf16 = (value) => list(Array.from({ length: value.length }, (_, i) => value.charCodeAt(i)))
const authority = (grant) => (grant ? `${grant.projection}:${grant.member}` : '-')
const observationValue = (item) => (item.kind === 'value' ? utf16(item.value) : '-')
const wireBuckets = (buckets) => wireVector(buckets, list)

export function wireChronological(receipt) {
  const { kind, event } = receipt
  switch (kind) {
    case 'lifecycle': {
      if (event.kind === 'provide' && event.derive) {
        const { watch } = event.derive
        if ('sources' in event.derive) {
          const sources = wireVector(event.derive.sources, (source) =>
            [source.service, source.provider, source.position, authority(source.authority)].join(','),
          )
          return `derive-provide-group ${event.generation} ${event.service} ${watch} ${sources}`
        }
        const { service, provider, position, authority: grant } = event.derive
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
      if (event.kind === 'watch-group') {
        const sources = wireVector(event.sources, ({ service, provider }) => `${service}:${provider}`)
        return `reactive watch-group ${event.watch} ${event.owner} ${sources} ${wireBuckets(event.tokens)}`
      }
      if (event.kind === 'attempt') {
        const { watch, revision, draft } = event
        if ('observations' in event) {
          const values = wireVector(
            event.observations,
            (item) => `${item.kind}:${observationValue(item)}`,
          )
          return `reactive attempt-group ${watch} ${revision} ${draft} ${values}`
        }
        const { observation } = event
        assert.ok(observation, 'A chronological attempt records the actual observed value.')
        return `reactive attempt ${watch} ${revision} ${draft} ${observation.kind} ${observationValue(observation)}`
      }
      return 'reactive ' + wireManagedUpdate(event)
    case 'publication-declare':
      return `publication-declare ${receipt.watch} ${receipt.lane} ${receipt.provider} ${list(receipt.members)}`
    case 'publication-open':
      return `publication-open ${receipt.watch} ${receipt.draft} ${receipt.lease} ${receipt.parent} ${receipt.work} ${receipt.scope} ${receipt.lane} ${receipt.provider} ${receipt.projection ?? '-'}`
    case 'publication-member-start':
      return `publication-member-start ${receipt.scope} ${receipt.work} ${receipt.watch} ${receipt.draft} ${receipt.lease} ${receipt.lane} ${receipt.provider} ${receipt.member}`
    case 'publication-close':
      return `publication-close ${receipt.scope} ${receipt.watch} ${receipt.draft} ${receipt.lease}`
    case 'close-origin':
      assert.equal(receipt.mode, 'sweep')
      return 'close-origin sweep -'
    case 'visibility-cut':
      return `visibility-cut ${receipt.action} ${list(receipt.generations)}`
    case 'cleanup-queued':
      return 'cleanup-queued ' + receipt.generation
    case 'retirement-pump-end':
    case 'retirement-drained':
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

function changedReplies(replay, prefix, changed) {
  const accepted = replayReceipts(replay, [...prefix, ...changed].map(wireChronological))
  assert.ok(accepted.slice(0, prefix.length).every(Boolean), 'The unmodified prefix must replay.')
  return accepted.slice(prefix.length)
}

function rejectVariant(replay, trace, index, through, replacements, reason) {
  assert.ok(index >= 0 && through >= index, reason)
  const suffix = [...replacements, ...trace.slice(index + 1, through + 1)]
  const accepted = changedReplies(replay, trace.slice(0, index), suffix)
  assert.ok(accepted.includes(false), 'Accepted invalid evidence: ' + reason)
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

function verifyDraftLeases(replay, trace) {
  const lease = (ticket, action) => (entry) =>
    reactive('lease')(entry) && entry.event.ticket === ticket && entry.event.action === action
  const sameDraft = (left, right) => left.watch === right.watch && left.draft === right.draft
  const secondStart = trace.findIndex(lease(1, 'start'))
  const secondPrepared = trace.findIndex(lease(1, 'prepared'))
  const newestClaim = trace.findIndex(lease(1, 'claim'))
  const newestReleased = trace.findIndex(lease(1, 'released'))
  assert.ok(
    secondStart >= 0 &&
      secondPrepared > secondStart &&
      newestClaim >= 0 &&
      newestReleased > newestClaim,
  )

  const start = trace[secondStart]
  const attemptEnd = {
    kind: 'attempt-end',
    watch: start.event.watch,
    draft: start.event.draft,
  }
  const rejected = (at, event, reason) => {
    assert.deepEqual(changedReplies(replay, trace.slice(0, at), [event]), [false], reason)
  }

  rejected(secondStart, withEvent(start, { ticket: 2 }), 'Starting out of ordinal order')
  for (const successful of [true, false]) {
    rejected(
      secondStart + 1,
      { ...start, event: { ...attemptEnd, successful } },
      'Ending while the second acquisition is still in flight',
    )
  }
  rejected(
    secondPrepared + 1,
    withEvent(trace[secondPrepared], { ticket: 2, action: 'start' }),
    'Exceeding the physical declaration of two effects per draft',
  )
  rejected(
    newestClaim,
    withEvent(trace[newestClaim], { ticket: 0 }),
    'Claiming an acquired dependency before withdrawing its newer dependent',
  )
  rejected(newestReleased + 1, trace[newestReleased], 'Releasing the same ordinal twice')
  const { watch, draft } = trace[newestClaim].event
  rejected(
    newestClaim,
    { kind: 'reactive', event: { kind: 'finish', watch, draft } },
    'Finishing with live leases',
  )

  const late = trace.findIndex(
    (entry) =>
      lease(1, 'acquired')(entry) &&
      !trace.some(
        (candidate) => lease(1, 'prepared')(candidate) && sameDraft(entry.event, candidate.event),
      ),
  )
  assert.ok(late >= 0, 'The app must record a late second lease that cannot be prepared.')
  rejected(
    late + 1,
    withEvent(trace[late], { action: 'prepared' }),
    'Preparing a late lease after the draft lost its revision',
  )
}

function verifySplitSweep(replay, trace) {
  const cut = trace.findIndex(
    (entry, index) =>
      entry.kind === 'visibility-cut' &&
      entry.action === 'close' &&
      entry.generations.length === 2 &&
      trace[index - 1]?.event?.kind === 'close' &&
      trace[index - 2]?.event?.kind === 'close',
  )
  assert.ok(cut >= 3)
  const origin = cut - 3
  const marker = trace[origin]
  assert.deepEqual(marker, { kind: 'close-origin', mode: 'sweep' })
  const [first, second] = trace[cut].generations
  const end = closeOfCut(trace, cut)
  const prior = trace.slice(0, cut).findLast(reactive('revision')).event
  const update = trace[cut + 1]
  assert.equal(end, cut + 2)
  assert.equal(update.kind, 'reactive')
  assert.equal(update.event.kind, 'revision')
  assert.deepEqual(update.event.tokens, [])
  const owners = new Map(trace.filter(dataOwn).map(({ event }) => [event.token, event.generation]))
  assert.deepEqual(
    prior.tokens.map((token) => owners.get(token)),
    [first, second],
  )

  const onlySecond = prior.tokens.filter((token) => owners.get(token) === second)
  function shift(receipt) {
    const { kind, event } = receipt
    return kind === 'reactive' && event.watch === update.event.watch && event.revision !== undefined
      ? withEvent(receipt, { revision: event.revision + 1 })
      : receipt
  }
  const split = [
    { ...trace[cut], generations: [first] },
    withEvent(update, { tokens: onlySecond }),
    trace[end],
    marker,
    trace[cut - 1],
    { ...trace[cut], generations: [second] },
    shift(update),
    trace[end],
    ...trace.slice(end + 1).map(shift),
  ]
  const replies = changedReplies(replay, trace.slice(0, cut - 1), split)
  assert.equal(replies[0], false, 'A forged close cut split an unfinished scheduler sweep.')

  rejectVariant(replay, trace, origin, origin + 1, [], 'emit a stale close with no scheduler origin')
}

export function verifyReentrantSweep(directReplay, chronologicalReplay, { trace, sweepAt, premature }) {
  verifyChronology(chronologicalReplay, trace, 'reentrant retirement sweep')
  const prefix = trace.slice(0, sweepAt)
  const physical = prefix
    .filter(({ kind }) => kind === 'lifecycle')
    .map(({ event }) => wireDirectLifecycle(event))
  assert.ok(replayReceipts(directReplay, [...physical, wireChronological(premature)]).every(Boolean))
  const actual = [...prefix, premature, ...trace.slice(sweepAt)]
  const checked = replayReceipts(chronologicalReplay, [
    ...actual.map(wireChronological),
    'joint-complete',
  ])
  assert.equal(checked[sweepAt], false, 'Begin cannot overtake a newly required stale-view sweep.')
  checked.splice(sweepAt, 1)
  assert.ok(checked.every(Boolean))
  return trace.length
}

function verifySchedulerOrigins(replay, evidence) {
  const {
    chronologicalTrace: trace,
    gateRequest,
    origin,
    cut,
    end,
    observerGeneration,
    reentryRequest,
  } = evidence
  verifyChronology(replay, trace, 'scheduler optional tie and abort reentry')
  assert.deepEqual(
    changedReplies(replay, trace.slice(0, gateRequest), [trace[origin]]),
    [false],
    'A new sweep with an empty stale plan was admitted before Gate retirement.',
  )
  const omitted = trace.findIndex(
    (entry, index) =>
      index > origin &&
      index < cut &&
      entry.kind === 'lifecycle' &&
      entry.event.kind === 'close' &&
      entry.event.generation === observerGeneration,
  )
  assert.ok(omitted > origin)
  const withoutObserver = [
    ...trace.slice(omitted + 1, cut),
    {
      ...trace[cut],
      generations: trace[cut].generations.filter((generation) => generation !== observerGeneration),
    },
    trace[end],
  ]
  const accepted = changedReplies(replay, trace.slice(0, omitted), withoutObserver)
  assert.ok(accepted.includes(false), 'A transient optional winner required closing the old observer.')

  assert.equal(reentryRequest, end + 1)
  rejectVariant(
    replay,
    trace,
    end,
    reentryRequest,
    [],
    'run the real abort-triggered dispose request before the enclosing sweep ends',
  )
  const explicitClose = reentryRequest + 1
  rejectVariant(
    replay,
    trace,
    explicitClose,
    explicitClose,
    [{ kind: 'close-origin', mode: 'sweep' }, trace[explicitClose]],
    'label the request-owned close as a scheduler sweep',
  )
}

export function verifyChronologicalManagedUpdates(
  replay,
  dynamic,
  staticAssembly,
  batch,
  priority,
  scheduler,
) {
  verifyChronology(replay, dynamic.chronologicalTrace, 'dynamic prompt')
  verifyChronology(replay, staticAssembly.chronologicalTrace, 'fresh prompt')
  verifyPossibleMisreports(replay, dynamic.chronologicalTrace)
  verifyDraftLeases(replay, dynamic.chronologicalTrace)

  const trace = batch.chronologicalTrace
  verifyChronology(replay, trace, 'atomic chained retirement')
  const cut = trace.findIndex(
    ({ kind, generations, action }) =>
      kind === 'visibility-cut' && action === 'close' && generations.length > 1,
  )
  assert.ok(cut >= 0)
  const observations = priority.chronologicalTrace
  verifyChronology(replay, observations, 'canonical priority observations')
  verifySplitSweep(replay, observations)
  verifySchedulerOrigins(replay, scheduler)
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
      observations.length +
      scheduler.chronologicalTrace.length
    } receipts and 23 rejected variants.`,
  )
}

export function verifyChronologicalGroupedObservations(replay, { dynamic, staticAssembly }) {
  const trace = dynamic.chronologicalTrace
  verifyChronology(replay, trace, 'grouped dynamic prompt')
  verifyChronology(replay, staticAssembly.chronologicalTrace, 'grouped fresh prompt')
  const openedAt = trace.findIndex(reactive('watch-group'))
  assert.ok(openedAt >= 0)
  const opened = trace[openedAt]
  const { sources, tokens, watch } = opened.event
  assert.equal(sources.length, 2)
  assert.notEqual(sources[0].service, sources[1].service)
  assert.ok(tokens.every((bucket) => bucket.length > 0))
  assert.notDeepEqual(tokens[0], tokens[1])

  const provisionAt = trace.findIndex(
    (entry) => deriveProvide(entry) && entry.event.derive.watch === watch,
  )
  const provision = trace[provisionAt]
  const derive = provision.event.derive
  assert.ok(derive.sources[1].authority, 'The second source must use its exact projection.')
  const wrongGrant = derive.sources.map((source, index) =>
    index === 1 ? { ...source, authority: undefined } : source,
  )
  const rejectAt = (at, replacements, note) => rejectVariant(replay, trace, at, at, replacements, note)
  rejectAt(
    provisionAt,
    [withEvent(provision, { derive: { ...derive, sources: [] } })],
    'enroll with an empty source vector',
  )
  rejectAt(
    provisionAt,
    [withEvent(provision, { derive: { ...derive, sources: wrongGrant } })],
    'use base authority for a projected tuple slot',
  )
  rejectAt(
    openedAt,
    [withEvent(opened, { sources: [...sources].reverse() })],
    'permute source positions independently of the derive provision',
  )
  rejectAt(
    openedAt,
    [withEvent(opened, { tokens: tokens.slice(0, 1) })],
    'omit the second bucket at enrollment',
  )

  let previous = tokens
  const refreshAt = trace.findIndex((entry, index) => {
    if (index <= openedAt || !reactive('revision-group')(entry) || entry.event.watch !== watch) {
      return false
    }
    const changed = entry.event.tokens.map(
      (bucket, position) => list(bucket) !== list(previous[position]),
    )
    if (changed.every(Boolean)) return true
    previous = entry.event.tokens
    return false
  })
  assert.ok(refreshAt > openedAt, 'The fixture must change both buckets at one physical cut.')
  const refresh = trace[refreshAt]
  const mixed = refresh.event.tokens.map((bucket, index) => (index === 1 ? previous[index] : bucket))
  rejectAt(refreshAt, [withEvent(refresh, { tokens: mixed })], 'report a mixed-cut token vector')
  rejectVariant(
    replay,
    trace,
    refreshAt,
    closeOfCut(trace, refreshAt),
    [],
    'omit the entire grouped revision',
  )
  rejectAt(refreshAt, [refresh, refresh], 'report a second revision at the same cut')

  const attemptAt = trace.findIndex(
    (entry, index) =>
      index > refreshAt &&
      reactive('attempt')(entry) &&
      entry.event.watch === watch &&
      entry.event.revision === refresh.event.revision,
  )
  assert.ok(attemptAt > refreshAt)
  const attempt = trace[attemptAt]
  const { observations } = attempt.event
  assert.equal(observations.length, 2)
  assert.notDeepEqual(observations[0], observations[1])
  rejectAt(
    attemptAt,
    [withEvent(attempt, { observations: [...observations].reverse() })],
    'exchange the slots of a checked snapshot',
  )
  rejectAt(
    attemptAt,
    [withEvent(attempt, { observations: observations.slice(0, 1) })],
    'launch with only half the captured observation vector',
  )
  console.log(
    `Rocq grouped chronological observations: ${trace.length + staticAssembly.chronologicalTrace.length} receipts and 9 rejected variants.`,
  )
}

function verifyCatalogRank(replay, commands, expected, note) {
  const replies = replay([...commands, 'ranked-catalog'].join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(replies.length, commands.length + 1)
  assert.ok(
    replies.slice(0, -1).every(({ accepted }) => accepted),
    note,
  )
  assert.deepEqual(replies.at(-1), { ranked: expected }, note)
}

export function verifyReactiveProgress(replay, { runs, optionalCycleRejected }) {
  assert.equal(optionalCycleRejected, true)
  const measurements = []
  for (const { limit, outsideRestarts, chronologicalTrace: trace } of runs) {
    verifyChronology(replay, trace, 'finite notification sequence')
    verifyCatalogRank(replay, trace.map(wireChronological), true, 'rank the feedback fixture catalog')
    let cutCount = 0
    let visibleActions = 0
    let restarts = 0
    const generations = new Set()
    const attempts = new Map()
    for (const { kind, event } of trace) {
      if (kind === 'visibility-end') cutCount++
      if (kind === 'lifecycle') {
        if (event.kind === 'close' || event.kind === 'publish') visibleActions++
        if (event.kind === 'begin') {
          assert.ok(!generations.has(event.generation))
          generations.add(event.generation)
        }
        if (event.kind === 'request' && event.action === 'restart') restarts++
      }
      if (kind === 'reactive' && event.kind === 'attempt') {
        attempts.set(event.watch, (attempts.get(event.watch) ?? 0) + 1)
      }
    }
    assert.ok(attempts.size > 0, 'Exercise actual draft attempts.')
    assert.ok(cutCount <= visibleActions)
    assert.ok(visibleActions <= 2 * generations.size)
    for (const count of attempts.values()) assert.ok(count <= cutCount)
    assert.equal(restarts, limit)
    assert.equal(generations.size, limit + 3)
    assert.equal(outsideRestarts, 1)
    measurements.push(
      `${restarts} accepted restarts, ${generations.size} begun generations, ${cutCount} complete cuts, ${[...attempts.values()].join('/')} attempts per watch`,
    )
  }
  assert.ok(measurements.length >= 2)
  verifyCatalogRank(
    replay,
    ['declare 0 1 1:0:1 0:0 - -', 'declare 1 1 0:0:0 1:0 - -'],
    false,
    'an optional dependency can close a provider cycle',
  )
  console.log(`Rocq reactive attempt accounting: ${measurements.join(' | ')}.`)
}
