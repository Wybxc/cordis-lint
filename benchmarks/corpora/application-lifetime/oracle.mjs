import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { captureDshAttachments } from './reaction-receipts.mjs'
import {
  captureManagedPromptRollback,
  checkManagedPromptMutations,
} from './prompt-managed-receipts.mjs'
import { fileWork, occurrence, reactionCalls, reactionSite } from './source-anchor.mjs'

const root = new URL('../../../', import.meta.url)
const read = (path) => readFileSync(new URL(path, root))
const digest = (bytes) => createHash('sha256').update(bytes).digest('hex')
const bytes = readFileSync(new URL('manifest.json', import.meta.url))
const manifest = JSON.parse(bytes)
assert.equal(manifest.schema, 1)
const cases = new Map(manifest.cases.map((item) => [item.id, item]))
assert.equal(cases.size, manifest.cases.length)

const [option, filename, ...extra] = process.argv.slice(2)
if (option === '--coupled-worker') {
  assert.ok(filename && extra.length === 0)
  const { runFixture } = await import('../../../examples/dsh-free-search-settings/fixture/run.mjs')
  const { status, chronology } = runFixture('coupled', { traceChronological: true })
  assert.equal(status, 0, 'The isolated DSH coupled scenario failed')
  writeFileSync(filename, JSON.stringify(chronology))
} else {
  assert.ok((option === '--agent-only' || option === undefined) && filename === undefined)
  const includeDsh = option !== '--agent-only'
  const observations = []
  const profileName = 'agent-file-lease-handoff'
  const sourceOverrides = {
    'examples/agent-harness/app.ts': 'd7123377e606af03b35e364b00c137544da54d8d1a9f658089d3997175062070',
    'examples/agent-harness/domain.ts':
      '285484d24adcba3ac9ebfc9ebbbc2e59aadf5116b6f37821828e932d10627178',
  }
  assert.ok(Object.keys(sourceOverrides).every((file) => Object.hasOwn(manifest.sourceSha256, file)))
  const expectedSourceSha256 = { ...manifest.sourceSha256, ...sourceOverrides }
  const sourceSha256 = Object.fromEntries(
    Object.entries(expectedSourceSha256).map(([file, expected]) => {
      const actual = digest(read(file))
      assert.equal(actual, expected, 'Application evidence changed for ' + profileName + ': ' + file)
      return [file, actual]
    }),
  )
  const locate = (file, text) => {
    const source = read(file).toString()
    const offset = source.indexOf(text)
    assert.ok(offset >= 0 && offset === source.lastIndexOf(text), 'Expected unique anchor: ' + text)
    return source.slice(0, offset).split('\n').length
  }
  function record(id, truth, observed) {
    const row = cases.get(id)
    assert.equal(row.truth, truth, id)
    assert.ok(!observations.some((item) => item.id === id), id)
    observations.push({
      id,
      truth,
      file: row.file,
      line: locate(row.file, row.anchor.text),
      subjectLine: locate(row.file, row.subject),
      sourceDigest: digest(read(row.file)),
      observed,
    })
  }
  const exactly = (events, predicate, name) => {
    const matches = events.filter(predicate)
    assert.equal(matches.length, 1, name)
    return matches[0]
  }
  function ordered(trace, events) {
    const offsets = events.map((event) => trace.indexOf(event))
    assert.ok(
      offsets[0] >= 0 && offsets.every((offset, i) => i === 0 || offsets[i - 1] < offset),
      JSON.stringify(offsets),
    )
    return offsets
  }
  const ack = (trace, call) =>
    exactly(trace, (e) => e.kind === 'ack' && e.call === call, 'ack for ' + call)
  const action = (trace, call, kind, ticket) =>
    exactly(
      trace,
      (e) =>
        e.kind === 'invocation' &&
        e.call === call &&
        e.action.kind === kind &&
        (ticket === undefined || e.action.ticket === ticket),
      `${kind} for ${call}:${ticket}`,
    )
  const { runAgentHarnessEvidence } = await import('../../../examples/agent-harness/acceptance.ts')
  const { trace, managedActions, nativeActions, checkpoints } = await runAgentHarnessEvidence()
  const fresh = trace.slice(...checkpoints.fresh)
  assert.deepEqual(managedActions, nativeActions)
  const children = trace.filter(({ kind }) => kind === 'local-scope')
  assert.ok(children.length > 0)
  const turns = children.map((fork) => {
    const parent = exactly(
      trace,
      (e) => e.kind === 'call' && e.call === fork.parent,
      'authored parent call',
    )
    const route = exactly(
      trace,
      (e) => e.kind === 'route' && e.request === parent.request,
      'host turn route',
    )
    assert.equal(route.caller, null)
    ordered(trace, [
      parent,
      fork,
      ack(trace, fork.call),
      action(trace, fork.parent, 'operation-finish', fork.work),
      ack(trace, fork.parent),
    ])
    return {
      owner: parent.owner,
      registration: parent.registration,
      parent: fork.parent,
      child: fork.call,
    }
  })
  assert.equal(new Set(turns.map(({ registration }) => registration)).size, 1)
  assert.ok(turns.some(({ parent }) => fresh.some((e) => e.kind === 'call' && e.call === parent)))
  record('agent-turn-local-scope', 'satisfies', { turns })

  const oldClose = trace.slice(0, checkpoints.fresh[0]).findLast(({ kind }) => kind === 'close')
  assert.ok(oldClose)
  const scopeEvents = (call) => trace.filter((e) => e.kind === 'invocation' && e.call === call)
  const reservesFile = ({ call }) => scopeEvents(call).some(({ action }) => action.kind === 'reserve')
  const old = trace.findLast(
    (e, i) =>
      i < checkpoints.fresh[0] &&
      e.kind === 'call' &&
      e.owner === oldClose.generation &&
      reservesFile(e),
  )
  const replacement = exactly(fresh, (e) => e.kind === 'call' && reservesFile(e), 'fresh file callback')
  assert.ok(old)
  assert.notEqual(old.owner, replacement.owner)
  assert.notEqual(old.registration, replacement.registration)
  assert.equal(old.registry, replacement.registry)
  function fileUse(call) {
    const admission = exactly(
      trace,
      (event) => event.kind === 'select' && event.request === call.request,
      'selected tool callback',
    )
    assert.deepEqual(admission.registrations, [call.registration])
    assert.ok(call.pins.includes(call.owner))
    assert.ok(call.pins.includes(call.registry))
    const registration = exactly(
      trace,
      (event) =>
        event.kind === 'own' && event.generation === call.owner && event.token === call.registration,
      'owned workspace tool',
    )
    const route = exactly(
      trace,
      (event) => event.kind === 'route' && event.request === call.request,
      'workspace tool route',
    )
    assert.equal(route.generation, call.registry)
    assert.deepEqual(registration.binding, [route.service, call.registry])
    const began = exactly(
      trace,
      (event) => event.kind === 'begin' && event.generation === call.owner,
      'workspace tool generation',
    )
    const root = exactly(
      trace,
      (event) => event.kind === 'root' && event.instance === began.instance,
      'workspace tool root',
    )
    const declaration = exactly(
      trace,
      (event) => event.kind === 'declare' && event.component === root.component,
      'workspace tool declaration',
    )
    const reserved = action(trace, call.call, 'reserve')
    assert.deepEqual(declaration.resources, [reserved.action.resource])
    const ticket = reserved.action.ticket
    const acquired = action(trace, call.call, 'acquired', ticket)
    const readStart = action(trace, call.call, 'operation-start', ticket)
    const readFinish = action(trace, call.call, 'operation-finish', ticket)
    const claim = action(trace, call.call, 'claim', ticket)
    assert.equal(claim.action.reason, 'body')
    const released = action(trace, call.call, 'released', ticket)
    const closed = action(trace, call.call, 'scope-closed')
    const acknowledged = ack(trace, call.call)
    const offsets = ordered(trace, [
      registration,
      admission,
      call,
      reserved,
      acquired,
      readStart,
      readFinish,
      claim,
      released,
      closed,
      acknowledged,
    ])
    return {
      call,
      registration,
      declaration,
      reserved,
      acquired,
      readStart,
      readFinish,
      claim,
      released,
      closed,
      acknowledged,
      offsets,
    }
  }
  const heldFile = fileUse(old)
  const freshFile = fileUse(replacement)
  assert.equal(heldFile.declaration.component, freshFile.declaration.component)
  assert.equal(heldFile.reserved.action.resource, freshFile.reserved.action.resource)
  const finish = exactly(
    trace,
    (e) => e.kind === 'finish' && e.generation === old.owner,
    'old file owner finish',
  )
  const overlap = ordered(trace, [
    heldFile.acquired,
    oldClose,
    freshFile.call,
    freshFile.released,
    freshFile.acknowledged,
    heldFile.readStart,
    heldFile.released,
    heldFile.acknowledged,
    finish,
  ])
  const physical = [
    'open:review:reader-blue',
    'open:fresh:reader-green',
    'close:fresh:reader-green',
    'close:review:reader-blue',
  ]
  for (const item of physical)
    assert.equal(managedActions.filter((action) => action === item).length, 1)
  ordered(managedActions, physical)
  const fileCase = cases.get('agent-file-tool')
  const fileSource = read(fileCase.file).toString()
  record('agent-file-tool', 'satisfies', {
    enclosing: occurrence(fileSource, fileCase.file, fileCase.anchor.text),
    wrapper: occurrence(fileSource, fileCase.file, fileWork.wrapper),
    work: occurrence(fileSource, fileCase.file, fileCase.subject, fileWork.acquire),
    heldFile,
    freshFile,
    oldClose,
    finish,
    overlap,
    physical,
  })

  const audit = exactly(trace, (e) => e.kind === 'own' && e.orderKey === 'audit', 'audit registration')
  const auditCalls = trace.filter(
    (e) => e.kind === 'call' && e.registration === audit.token && e.owner === audit.generation,
  )
  const audited = auditCalls.flatMap(({ call }) => {
    const entered = trace.find((e) => e.kind === 'ordered-enter' && e.call === call)
    if (!entered) return []
    const next = exactly(
      trace,
      (e) => e.kind === 'ordered-next' && e.call === call,
      'one audit advance per entry',
    )
    assert.ok(!trace.some((e) => e.kind === 'ordered-next-refused' && e.call === call))
    ordered(trace, [entered, next, ack(trace, call)])
    return [next]
  })
  assert.ok(audited.length > 0)
  record('agent-ordered-audit', 'satisfies', { registration: audit.token, audited })

  const {
    native: nativePrompt,
    managed: prompt,
    managedSource,
  } = JSON.parse(
    execFileSync(
      process.execPath,
      [fileURLToPath(new URL('prompt-native-observer.mjs', import.meta.url))],
      {
        cwd: fileURLToPath(root),
        encoding: 'utf8',
        timeout: 30_000,
      },
    ),
  )
  const promptFile = cases.get('native-prompt-rollback').file
  const failedNative = locate(
    promptFile,
    "assert.deepEqual(original.notified, [['failed', 'main'], ...repaired.notified])",
  )
  assert.equal(nativePrompt.source, promptFile)
  assert.equal(nativePrompt.sourceDigest, manifest.sourceSha256[promptFile])
  record('native-prompt-rollback', 'violates', {
    receipt: nativePrompt,
    assertionLine: failedNative,
    survivingNotification: ['failed', 'main'],
  })
  const managedPrompt = cases.get('managed-prompt-rollback')
  const managedSourceText = read(managedPrompt.file).toString()
  const captured = captureManagedPromptRollback(prompt, managedSource, managedPrompt, managedSourceText)
  const mutations = checkManagedPromptMutations(
    prompt,
    managedSource,
    managedPrompt,
    managedSourceText,
    captured,
  )
  record('managed-prompt-rollback', 'satisfies', { ...captured, mutations })

  if (includeDsh) {
    const scratch = mkdtempSync(join(tmpdir(), 'cordis-dsh-lifetime-'))
    try {
      const destination = join(scratch, 'chronology.json')
      const host = JSON.parse(
        execFileSync(
          process.execPath,
          [fileURLToPath(import.meta.url), '--coupled-worker', destination],
          {
            cwd: fileURLToPath(root),
            encoding: 'utf8',
            timeout: 60_000,
          },
        ),
      )
      assert.deepEqual(host, {
        settingsRevisions: [0, 1],
        sameManagedGeneration: true,
        heldMetadata: 'en before and en after actual SQLite query',
        freshMetadata: 'zh before and zh after actual SQLite query',
        nativeParity: true,
      })
      const chronological = JSON.parse(readFileSync(destination))
      const lifecycle = chronological
        .filter(({ kind }) => kind === 'lifecycle')
        .map(({ event }) => event)
      const openings = chronological.filter(({ kind }) => kind === 'publication-open')
      assert.equal(openings.length, 3)
      const [original, held, replacement] = openings
      assert.equal(original.draft, held.draft)
      assert.notEqual(held.draft, replacement.draft)
      const initial = exactly(
        lifecycle,
        (e) => e.kind === 'call' && e.call === original.parent,
        'initial selected tool turn',
      )
      const admissions = openings.map((open) => {
        for (const field of ['lane', 'watch', 'provider']) assert.equal(open[field], held[field])
        const owner = exactly(
          lifecycle,
          (e) => e.kind === 'call' && e.call === open.parent,
          'selected tool turn',
        )
        assert.equal(owner.owner, initial.owner)
        assert.equal(owner.registration, initial.registration)
        const selection = exactly(
          lifecycle,
          (e) => e.kind === 'select' && e.request === owner.request,
          'same routed source registration',
        )
        assert.deepEqual(selection.registrations, [owner.registration])
        const own = exactly(
          lifecycle,
          (e) => e.kind === 'own' && e.generation === owner.owner && e.token === owner.registration,
          'registered publication callback',
        )
        const members = chronological.filter(
          (e) => e.kind === 'publication-member-start' && e.lease === open.lease,
        )
        assert.equal(members.length, 3)
        assert.equal(members[0].member, members[2].member)
        assert.notEqual(members[0].member, members[1].member)
        const close = exactly(
          chronological,
          (e) => e.kind === 'publication-close' && e.lease === open.lease,
          'actual publication retirement',
        )
        const positions = members.flatMap((member) => {
          for (const field of ['lane', 'watch', 'draft', 'provider', 'scope'])
            assert.equal(member[field], open[field])
          const finish = action(lifecycle, open.scope, 'operation-finish', member.work)
          const finishEvent = exactly(
            chronological,
            (e) => e.kind === 'lifecycle' && e.event === finish,
            'joined publication member',
          )
          return [member, finishEvent]
        })
        const parentAck = exactly(
          chronological,
          (e) => e.kind === 'lifecycle' && e.event === ack(lifecycle, open.parent),
          'host turn acknowledgment',
        )
        ordered(chronological, [open, ...positions, close, parentAck])
        return { open, own, members, close }
      })
      const [, old, fresh] = admissions
      assert.equal(new Set(admissions.map(({ own }) => own.token)).size, 1)
      ordered(chronological, [old.open, fresh.open, fresh.close, old.members[1], old.close])
      record('dsh-turn-publication', 'satisfies', {
        host,
        admissions,
        chronologyDigest: digest(readFileSync(destination)),
      })
    } finally {
      rmSync(scratch, { recursive: true, force: true })
    }

    const { scoped, captured } = JSON.parse(
      execFileSync(
        process.execPath,
        [fileURLToPath(new URL('reaction-observer.mjs', import.meta.url))],
        {
          cwd: fileURLToPath(root),
          encoding: 'utf8',
          timeout: 30_000,
        },
      ),
    )
    const reactionCase = cases.get('dsh-scope-withdrawal')
    assert.equal(captured.file, reactionCase.file)
    assert.equal(captured.sourceDigest, manifest.sourceSha256[reactionCase.file])
    const source = read(reactionCase.file).toString()
    const site = occurrence(source, reactionCase.file, reactionSite, 'runtime.react')
    for (const [index, { frames }] of captured.captures.entries()) {
      const [operation, caller] = frames
      assert.equal(operation.file, site.file)
      assert.equal(operation.line, site.line)
      assert.ok(
        operation.column >= site.column && operation.column < site.column + 'runtime.react'.length,
      )
      const expected = occurrence(source, reactionCase.file, reactionCalls[index])
      assert.deepEqual(caller, { file: expected.file, line: expected.line, column: expected.column })
    }
    const withdrawal = scoped.audit.filter((step) => step.startsWith('restriction-withdrawn:'))
    assert.deepEqual(withdrawal, [
      'restriction-withdrawn:alpha',
      'restriction-withdrawn:beta',
      'restriction-withdrawn:replacement',
    ])
    ordered(scoped.audit, [
      'restriction-withdrawn:alpha',
      'native-dispose:alpha',
      'restriction-withdrawn:beta',
      'plugin-dispose:first',
      'restriction-withdrawn:replacement',
      'native-dispose:replacement',
    ])
    record('dsh-scope-withdrawal', 'satisfies', {
      audit: scoped.audit,
      attachmentSite: site,
      attachedSource: captured,
      attachments: captureDshAttachments(scoped),
    })
  }
  assert.deepEqual(
    observations.map(({ id }) => id),
    manifest.cases.filter(({ group }) => includeDsh || group !== 'dsh').map(({ id }) => id),
  )
  process.stdout.write(
    JSON.stringify(
      {
        schema: 1,
        node: process.version,
        manifestDigest: digest(bytes),
        sourceProfile: { name: profileName, sourceSha256 },
        observations,
      },
      null,
      2,
    ) + '\n',
  )
}
