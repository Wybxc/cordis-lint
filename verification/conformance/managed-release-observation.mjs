import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { collectGroupedReleaseEvidence } from '../../evaluation/shared-semantics/grouped-cleanup.mjs'
import { wireChronological } from './chronological-managed.mjs'
import { checkReplay } from './direct-lifecycle.mjs'
import {
  assertManagedReleaseEvidence,
  inspectManagedReleaseSource,
  verifyManagedReleaseSourceControls,
} from './managed-release-source.mjs'

const authored = new URL(
  '../../examples/agent-harness/grouped-observation-evidence.ts',
  import.meta.url,
)
const jointComplete = 'joint-complete'
const scenarios = ['fulfilled-read', 'rejected-read', 'detached-close']

function natural(value) {
  assert.ok(Number.isSafeInteger(value) && value >= 0, 'Expected a natural observation ID or position.')
  return value
}

function traceAt(timeline, position, family, kind) {
  const entry = timeline[natural(position)]
  assert.equal(entry?.kind, 'trace')
  assert.equal(entry.event.kind, family)
  assert.equal(entry.event.event.kind, kind)
  return entry.event.event
}

function chronologicalAt(chronological, position, family, kind) {
  const row = chronological[natural(position)]
  assert.equal(row?.kind, family)
  assert.equal(row.event.kind, kind)
  return row.event
}

function claimAt(chronological, ticket) {
  const claims = chronological.flatMap((row, index) =>
    row.kind === 'reactive' &&
    row.event.kind === 'lease' &&
    row.event.action === 'claim' &&
    row.event.watch === ticket.watch &&
    row.event.draft === ticket.draft &&
    row.event.ticket === ticket.ordinal
      ? [index]
      : [],
  )
  assert.equal(claims.length, 1)
  return claims[0]
}

function bindObservedRelease({ scenario, source, instrumentedSha256, observation }) {
  const detached = scenario === 'detached-close'
  assert.equal(source.disposition, detached ? 'detached' : 'joined')
  assert.match(instrumentedSha256, /^[0-9a-f]{64}$/)
  assert.notEqual(instrumentedSha256, source.sourceSha256)
  const { timeline, chronological, identity, positions, ticket, route, outcome, physical } = observation
  assert.ok(timeline.length > 0)
  Object.values(identity).forEach(natural)
  assert.equal(new Set(Object.values(identity)).size, Object.keys(identity).length)
  for (const value of Object.values(positions)) {
    assert.ok(natural(value) < timeline.length, 'Expected a position in this observation session.')
  }
  for (const key of [
    'acquireStart',
    'acquired',
    'releaseEntered',
    'innerProduced',
    'wrapperReturned',
    'innerSettled',
    'wrapperSettled',
    'ownerDrained',
  ]) {
    assert.deepEqual(timeline[positions[key]], { kind: 'observation', key })
  }

  function lease(position, action) {
    const event = traceAt(timeline, position, 'reactive', 'lease')
    assert.deepEqual(event, {
      kind: 'lease',
      action,
      watch: ticket.watch,
      draft: ticket.draft,
      ticket: ticket.ordinal,
    })
  }
  assert.equal(ticket.claim, positions.claim)
  lease(positions.acquireStart - 1, 'start')
  lease(positions.claim, 'claim')
  lease(positions.providerAck, scenario === 'rejected-read' ? 'leaked' : 'released')
  const finish = traceAt(timeline, positions.draftFinish, 'reactive', 'finish')
  assert.equal(finish.watch, ticket.watch)
  assert.equal(finish.draft, ticket.draft)
  assert.equal(ticket.watch, route.watch)
  assert.equal(ticket.draft, route.draft)
  const routeAck = traceAt(timeline, positions.ack, 'reactive', 'ack')
  assert.equal(routeAck.watch, ticket.watch)
  assert.equal(routeAck.draft, ticket.draft)
  assert.equal(routeAck.call, route.lease)
  const admitted = chronologicalAt(chronological, route.chronological.admitted, 'lifecycle', 'call')
  assert.equal(admitted.call, route.admitted)
  assert.equal(admitted.owner, route.owner)
  assert.equal(
    chronologicalAt(chronological, route.chronological.ack, 'lifecycle', 'ack').call,
    route.admitted,
  )
  const removed = chronologicalAt(
    chronological,
    route.chronological.ownerRemoved,
    'lifecycle',
    'remove',
  )
  assert.ok(
    chronological.some(
      (row) =>
        row.kind === 'lifecycle' &&
        row.event.kind === 'begin' &&
        row.event.instance === removed.instance &&
        row.event.generation === route.owner,
    ),
  )
  const claimed = claimAt(chronological, ticket)
  assert.ok(route.chronological.admitted < claimed && claimed < route.chronological.ownerRemoved)
  assert.ok(positions.admitted < positions.ack && positions.admitted < positions.routeAck)
  assert.ok(positions.ack < positions.claim && positions.routeAck < positions.ownerDrained)
  assert.ok(positions.acquireStart < positions.acquired && positions.acquired < positions.claim)
  assert.ok(positions.claim < positions.releaseEntered)
  assert.ok(positions.releaseEntered < positions.innerProduced)
  assert.ok(positions.releaseEntered < positions.wrapperReturned)
  assert.ok(positions.wrapperSettled < positions.providerAck)
  assert.ok(
    positions.providerAck < positions.draftFinish && positions.draftFinish < positions.ownerDrained,
  )
  assert.equal(outcome.close, 'fulfilled')
  assert.equal(outcome.driver, scenario === 'rejected-read' ? 'rejected' : 'fulfilled')
  assert.equal(physical.beforeIndexUnlink.retired, detached)
  assert.equal(physical.beforeIndexUnlink.manifestClosed, detached)
  assert.equal(physical.beforeIndexUnlink.indexFilePresent, true)
  if (detached) assert.ok(positions.ownerDrained < positions.innerSettled)
  else assert.ok(positions.innerSettled < positions.wrapperSettled)

  const expected = { driver: identity.driver, resource: identity.resource, call: positions.claim }
  return {
    expected,
    scheduled: { at: positions.claim, key: expected },
    selected: { at: positions.innerProduced, key: expected, promise: identity.closeResult },
    returned: { at: positions.wrapperReturned, key: expected, promise: identity.driverResult },
    settled: { at: positions.innerSettled, promise: identity.closeResult, outcome: outcome.close },
    consumed: {
      at: positions.wrapperSettled,
      key: expected,
      promise: identity.driverResult,
      outcome: outcome.driver,
    },
    acknowledged: { at: positions.ownerDrained, key: expected },
    site: natural(source.offsets.site.start),
  }
}

const term = (name, ...args) => '(' + [name, ...args].join(' ') + ')'
const invocation = ({ driver, resource, call }) =>
  term('invocation', natural(driver), natural(resource), natural(call))
const observedAt = (at, event) => term('event_at', natural(at), event)
const resultReceipt = ({ at, key, promise }) =>
  observedAt(at, term('receipt', invocation(key), natural(promise)))
const outcome = (value) => {
  assert.ok(value === 'fulfilled' || value === 'rejected')
  return value === 'fulfilled' ? 'Fulfilled' : 'Rejected'
}

function example(name, witness, accepted, joined = accepted) {
  const { expected, scheduled, selected, returned, settled, consumed, acknowledged, site } = witness
  const observed = term(
    'release_observed',
    observedAt(scheduled.at, invocation(scheduled.key)),
    resultReceipt(selected),
    resultReceipt(returned),
    observedAt(settled.at, term('result_settled', natural(settled.promise), outcome(settled.outcome))),
    consumed
      ? term(
          'Some',
          observedAt(
            consumed.at,
            term(
              'result_consumed',
              invocation(consumed.key),
              natural(consumed.promise),
              outcome(consumed.outcome),
            ),
          ),
        )
      : 'None',
    observedAt(acknowledged.at, invocation(acknowledged.key)),
  )
  const path = joined
    ? term('ViaWrapper', term('AwaitBeforeExit', site, selected.promise))
    : 'DirectResult'
  const use = joined ? 'AwaitResult' : 'Detached'
  return (
    'Example ' +
    name +
    ' : check_observed_release ' +
    invocation(expected) +
    ' ' +
    path +
    ' ' +
    use +
    ' ' +
    observed +
    ' = ' +
    accepted +
    '.\nProof. reflexivity. Qed.\n'
  )
}

function replayByBoundary(replay, { chronological, ticket }, scenario) {
  const trace = chronological.map((row) => ({ command: wireChronological(row) }))
  const claimed = claimAt(chronological, ticket)
  checkReplay(
    replay,
    [...trace.slice(0, claimed + 1), { command: jointComplete, probe: 'release still held' }],
    scenario,
  )
  checkReplay(replay, [...trace, { command: jointComplete }], scenario)
  return trace.length
}

export async function verifyManagedReleaseObservation(checkRocq, chronologicalReplay) {
  let sourceRefusals = 0
  const authenticate = (path, obligation) => {
    const source = inspectManagedReleaseSource(path)
    assert.ok(source, 'Independently authenticated driver source.')
    assertManagedReleaseEvidence(source, obligation)
    if (source.disposition === 'joined' && !sourceRefusals)
      sourceRefusals = verifyManagedReleaseSourceControls(source, obligation)
    return source
  }
  const rows = await collectGroupedReleaseEvidence(authenticate)
  assert.deepEqual(
    rows.map(({ scenario }) => scenario),
    scenarios,
  )
  const sha = (bytes) => createHash('sha256').update(bytes).digest('hex')
  const original = readFileSync(authored)
  assert.equal(sha(original), rows[0].source.sourceSha256)
  assert.equal(rows[0].source.sourceSha256, rows[1].source.sourceSha256)
  const { start, end } = rows[0].source.offsets.boundary
  assert.equal(original.subarray(start, end).toString(), 'await owned.close()')
  const detachedBytes = Buffer.concat([
    original.subarray(0, start),
    Buffer.from('void owned.close()'),
    original.subarray(end),
  ])
  assert.equal(sha(detachedBytes), rows[2].source.sourceSha256)

  const [fulfilled, rejected, detached] = rows.map(bindObservedRelease)
  const proof = [
    'Require Import AnalysisEvidence.',
    'Import CheckedCallCompletion CheckedDriverRelease.',
    '(* Authenticated authored source SHA-256 ' + rows[0].source.sourceSha256 + ' *)',
    example('observed_fulfilled_manifest_release', fulfilled, true),
    example('observed_rejected_manifest_release', rejected, true),
    example('observed_detached_close', detached, false),
    example('detached_completion_cannot_claim_await', detached, false, true),
  ]
  const invalid = [
    [
      'wrong_driver_at_entry',
      {
        selected: {
          ...fulfilled.selected,
          key: { ...fulfilled.expected, driver: fulfilled.expected.driver + 1 },
        },
      },
    ],
    [
      'wrong_resource_at_schedule',
      {
        scheduled: {
          ...fulfilled.scheduled,
          key: { ...fulfilled.expected, resource: fulfilled.expected.resource + 1 },
        },
      },
    ],
    [
      'wrong_release_result',
      {
        settled: { ...fulfilled.settled, promise: fulfilled.returned.promise },
      },
    ],
    [
      'wrong_driver_result',
      {
        consumed: { ...fulfilled.consumed, promise: fulfilled.returned.promise + 1 },
      },
    ],
    [
      'wrong_ack_invocation',
      {
        acknowledged: {
          ...fulfilled.acknowledged,
          key: { ...fulfilled.expected, call: fulfilled.expected.call + 1 },
        },
      },
    ],
    [
      'ack_before_settlement',
      {
        acknowledged: { ...fulfilled.acknowledged, at: fulfilled.scheduled.at },
      },
    ],
    ['no_driver_settlement', { consumed: undefined }],
  ]
  for (const [name, changed] of invalid) {
    proof.push(example(name, { ...fulfilled, ...changed }, false, true))
  }
  await checkRocq(proof.join('\n') + '\n')
  const receipts = chronologicalReplay
    ? rows.reduce(
        (total, { scenario, observation }) =>
          total + replayByBoundary(chronologicalReplay, observation, scenario),
        0,
      )
    : 0
  return { joined: 2, refused: invalid.length + 2, sourceRefusals, receipts }
}
