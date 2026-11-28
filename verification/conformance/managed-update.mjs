import assert from 'node:assert/strict'

const list = (tokens) => (tokens.length ? tokens.join(',') : '-')
export const wireVector = (items, encode) => (items.length ? items.map(encode).join('/') : '!')
const wireBuckets = (buckets) => wireVector(buckets, list)
const draftKey = ({ watch, draft }) => watch + ':' + draft
const members = (tokens) => [...tokens].sort((a, b) => a - b).join(',')

export function wireManagedUpdate(event) {
  const { kind, watch, draft, revision } = event
  switch (kind) {
    case 'watch':
      return `watch ${watch} ${event.owner} ${event.provider} ${list(event.tokens)}`
    case 'watch-group':
      return `watch-group ${watch} ${event.owner} ${list(event.sources.map(({ provider }) => provider))} ${wireBuckets(event.tokens)}`
    case 'revision':
      return `revision ${watch} ${revision} ${list(event.tokens)}`
    case 'revision-group':
      return `revision-group ${watch} ${revision} ${wireBuckets(event.tokens)}`
    case 'attempt':
    case 'publish':
      return kind === 'attempt'
        ? `attempt ${watch} ${revision} ${draft}`
        : `publish ${watch} ${draft} ${revision}`
    case 'lease':
      assert.ok(Number.isSafeInteger(event.ticket) && event.ticket >= 0)
      return `lease ${watch} ${draft} ${event.ticket} ${event.action}`
    case 'attempt-end':
      return `attempt-end ${watch} ${draft} ${Number(event.successful)}`
    case 'call':
    case 'ack':
      return `${kind} ${watch} ${draft} ${event.call}`
    case 'retire':
    case 'finish':
      return `${kind} ${watch} ${draft}`
    case 'close':
      return `close ${watch}`
    case 'complete':
      return kind
    default:
      throw new TypeError('Unknown managed update observation ' + kind)
  }
}

function scenarios(trace) {
  const snapshots = new Map()
  const attempts = new Map()
  const retired = new Set()
  const acquired = new Map()
  const publications = new Map()
  const probes = []
  const add = (index, event, reason) => probes.push({ index, event, reason })
  let aba = false
  let pinned = false
  let duplicate = false

  for (const [index, event] of trace.entries()) {
    const { kind, watch, revision, tokens } = event
    const key = draftKey(event)
    switch (kind) {
      case 'watch':
      case 'revision':
        snapshots.set(watch, members(tokens))
        break
      case 'attempt':
        attempts.set(key, { event, snapshot: snapshots.get(watch), pending: true })
        break
      case 'attempt-end':
        attempts.get(key).pending = false
        break
      case 'publish': {
        publications.set(watch, event.draft)
        if (aba) break
        const previous = [...attempts.values()].find(
          ({ event, snapshot, pending }) =>
            pending &&
            event.watch === watch &&
            event.revision < revision &&
            snapshot === snapshots.get(watch),
        )
        if (previous) {
          add(index + 1, { ...previous.event, kind: 'publish' }, 'publish a superseded ABA draft')
          aba = true
        }
        break
      }
      case 'retire':
        retired.add(key)
        break
      case 'lease':
        if (event.action === 'acquired') acquired.set(key, event.ticket)
        if (event.action === 'claim' && !duplicate) {
          add(index + 1, event, 'claim one lease twice')
          duplicate = true
        }
        break
      case 'close': {
        const draft = publications.get(watch)
        assert.ok(draft !== undefined)
        add(
          index + 1,
          { kind: 'call', watch, draft, call: Number.MAX_SAFE_INTEGER },
          'admit a new call after the watch closed',
        )
        break
      }
      case 'ack':
        if (!pinned && acquired.has(key) && retired.has(key)) {
          const { watch, draft } = event
          add(
            index,
            { kind: 'lease', watch, draft, ticket: acquired.get(key), action: 'claim' },
            'release a still-pinned lease',
          )
          pinned = true
        }
        break
    }
  }
  assert.ok(
    aba && pinned && duplicate,
    'The managed update witness must exercise all three false transitions.',
  )
  return probes
}

function replayTrace(replay, trace, probes = []) {
  const before = new Map()
  for (const { index, event, reason } of probes) {
    const entries = before.get(index) ?? []
    entries.push({ event, reason })
    before.set(index, entries)
  }
  const commands = [...trace, { kind: 'complete' }].flatMap((event, index) => [
    ...(before.get(index) ?? []),
    { event },
  ])
  const replies = replay(commands.map(({ event }) => wireManagedUpdate(event)).join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(replies.length, commands.length)
  for (const [index, { event, reason }] of commands.entries()) {
    assert.deepEqual(
      replies[index],
      { accepted: reason === undefined },
      `Managed update step ${index + 1} (${wireManagedUpdate(event)}) ${reason ?? 'runtime transition'}`,
    )
  }
}

function verifyPhysicalEvidence({ trace, reactiveTrace }) {
  const begins = new Map(
    trace.filter(({ kind }) => kind === 'begin').map((event) => [event.generation, event]),
  )
  const contributions = new Map(
    trace
      .filter(({ kind, resource }) => kind === 'own' && resource === 'data')
      .map((event) => [event.token, event.binding]),
  )
  const closedGenerations = new Set(
    trace.filter(({ kind }) => kind === 'close').flatMap(({ generations }) => generations),
  )
  const watches = new Map()
  for (const event of reactiveTrace) {
    if (event.kind === 'watch' || event.kind === 'watch-group') {
      const { owner } = event
      const sources = event.kind === 'watch' ? [event] : event.sources
      const bindings = sources.map(({ service, provider }) => {
        assert.ok(
          begins
            .get(owner)
            ?.view.some(([lane, generation]) => lane === service && generation === provider),
          'The watch must use an exact binding captured by its owner.',
        )
        return [service, provider]
      })
      watches.set(event.watch, { owner, bindings })
    }
    const single = event.kind === 'watch' || event.kind === 'revision'
    if (single || event.kind === 'watch-group' || event.kind === 'revision-group') {
      const anchored = watches.get(event.watch)
      assert.ok(anchored)
      const groups = single ? [event.tokens] : event.tokens
      assert.equal(groups.length, anchored.bindings.length)
      for (const [index, tokens] of groups.entries()) {
        for (const token of tokens) {
          assert.deepEqual(
            contributions.get(token),
            anchored.bindings[index],
            'Every watched token is an owned contribution to that input.',
          )
        }
      }
    }
    if (event.kind === 'close') {
      assert.ok(closedGenerations.has(watches.get(event.watch)?.owner))
      watches.delete(event.watch)
    }
  }
  assert.equal(watches.size, 0, 'Both completed runs retire all watches.')
}

export function verifyManagedUpdates(replay, dynamic, staticAssembly) {
  verifyPhysicalEvidence(dynamic)
  verifyPhysicalEvidence(staticAssembly)
  const probes = scenarios(dynamic.reactiveTrace)
  replayTrace(replay, dynamic.reactiveTrace, probes)
  replayTrace(replay, staticAssembly.reactiveTrace)
  console.log(
    `Rocq managed update replay: ${dynamic.reactiveTrace.length + staticAssembly.reactiveTrace.length} runtime observations and ${probes.length} refused transitions.`,
  )
}

export function verifyGroupedManagedUpdates(replay, ...profiles) {
  let observations = 0
  for (const profile of profiles) {
    verifyPhysicalEvidence(profile)
    replayTrace(replay, profile.reactiveTrace)
    observations += profile.reactiveTrace.length
  }
  console.log(`Rocq grouped managed drafts: ${observations} runtime observations.`)
}
