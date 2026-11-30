import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { copyFileSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { pathToFileURL } from 'node:url'
import { runNotebookSqliteHandoffEvidence } from './native-resource-handoff-evidence.mjs'

const proof = new URL('../rocq/NativeResourceHandoff.v', import.meta.url)
const expectedAttempts = new Map([
  ['unchanged', ['transfer', 'compensation', 'compensation']],
  ['omitted-close', ['transfer', 'abandoned', 'abandoned']],
  ['different-connection', ['transfer', 'abandoned', 'abandoned']],
])

function one(rows, predicate, description) {
  const matches = rows.filter(predicate)
  assert.equal(matches.length, 1, description)
  return matches[0]
}

function position(variant, physical) {
  const found = variant.physical.indexOf(physical)
  assert.ok(found >= 0)
  return found
}

function projectAttempt(variant, { owner, generation }) {
  const owned = variant.startupReceipts.filter(({ generation }) => generation === owner)
  const on = (kind) => (receipt) => receipt.kind === kind
  const reservation = one(owned, on('startup-lease'), 'exact startup reservation')
  const job = one(owned, on('startup-job-end'), 'exact startup job completion')
  assert.equal(job.job, reservation.job)
  const actions = owned.filter(on('startup'))
  assert.ok(actions.every(({ ticket }) => ticket === reservation.ticket))
  const start = one(actions, ({ action }) => action === 'start', 'exact startup acquisition')
  const settlements = actions.filter(({ action }) => action === 'acquired' || action === 'refused')
  assert.ok(settlements.length <= 1)
  const [settlement] = settlements
  const physical = variant.physical.filter((row) => row.generation === generation)
  const opened = one(physical, on('opened'), 'successful observed allocation')
  const checked = one(physical, on('checked'), 'independent native liveness check')
  assert.equal(checked.connection, opened.connection)
  assert.ok(reservation.at < start.at && start.at < opened.receipts)
  assert.ok(position(variant, opened) < position(variant, checked))
  assert.ok(job.at < checked.receipts)
  const context = {
    generation,
    owner,
    connection: opened.connection,
    completion: job.successful ? 'resolved' : 'rejected',
  }

  // The observer records the native close only after synchronous fulfillment.
  // The authored lease retains the unique connection in the selected startup
  // attempt. The managed transfer comes from that attempt's acquired receipt.
  // Later native cleanup cannot create evidence about the driver's ownership.
  if (!settlement) return { ...context, word: [{ kind: 'open' }], verdict: 'unknown' }
  assert.ok(opened.receipts <= settlement.at && settlement.at < job.at)
  assert.equal(settlement.action, job.successful ? 'acquired' : 'refused')
  const nativeCloses = physical.filter(on('native-close'))
  const beforeSettlement = nativeCloses.filter(({ receipts }) => receipts <= settlement.at)
  if (job.successful) {
    assert.equal(beforeSettlement.length, 0)
    const { job, ticket, token } = reservation
    return {
      ...context,
      word: [{ kind: 'transfer', connection: opened.connection, owner, job, ticket, token }],
      verdict: 'transfer',
    }
  }

  const failure = one(physical, on('host-failure'), 'post-allocation host rejection')
  assert.equal(failure.connection, opened.connection)
  assert.equal(failure.open, true)
  assert.ok(failure.receipts <= settlement.at)
  assert.ok(position(variant, opened) < position(variant, failure))
  assert.equal(beforeSettlement.length, nativeCloses.length)
  assert.ok(beforeSettlement.every((row) => position(variant, failure) < position(variant, row)))
  const releases = beforeSettlement.map((row) => ({
    kind: 'release',
    connection: row.connection,
    occurrence: position(variant, row) + 1,
  }))
  const exact = releases.filter(({ connection }) => connection === opened.connection)
  assert.ok(exact.length <= 1)
  if (exact.length) {
    assert.equal(checked.open, false)
    return { ...context, word: releases, verdict: 'compensation' }
  }
  if (checked.open) return { ...context, word: releases, verdict: 'abandoned' }
  return { ...context, word: [...releases, { kind: 'open' }], verdict: 'unknown' }
}

function nat(value) {
  assert.ok(Number.isSafeInteger(value) && value >= 0, 'Expected a natural-number receipt identity.')
  return String(value)
}

function wireTicket({ owner, job, ticket, token }) {
  return '(runtime_ticket ' + [owner, job, ticket, token].map(nat).join(' ') + ')'
}

function wirePath({ word, completion }) {
  const actions = word.flatMap((event) => {
    switch (event.kind) {
      case 'transfer':
        return ['Transfer ' + nat(event.connection) + ' ' + wireTicket(event)]
      case 'release': {
        const coordinate = nat(event.connection) + ' ' + nat(event.occurrence)
        return ['BeginRelease ' + coordinate, 'JoinRelease ' + coordinate + ' Succeeded']
      }
      case 'open':
        return ['OpenBehavior']
      default:
        assert.fail('Unsupported raw resource event.')
    }
  })
  assert.ok(completion === 'resolved' || completion === 'rejected')
  return (
    '(path [' + actions.join('; ') + '] ' + (completion === 'resolved' ? 'Resolved' : 'Rejected') + ')'
  )
}

function wireVerdict({ verdict, word, connection }) {
  switch (verdict) {
    case 'transfer':
      return 'ExactTransfer ' + wireTicket(one(word, ({ kind }) => kind === 'transfer'))
    case 'compensation':
      return (
        'ExactCompensation ' +
        nat(
          one(word, (event) => event.kind === 'release' && event.connection === connection).occurrence,
        ) +
        ' Succeeded'
      )
    case 'abandoned':
      return 'Abandoned'
    case 'unknown':
      return 'Unknown'
    default:
      assert.fail('Unsupported resource disposition.')
  }
}

function checkWithRocq(rows) {
  const scratch = mkdtempSync(join(tmpdir(), 'cordis-native-handoff-parity-'))
  try {
    copyFileSync(proof, join(scratch, 'NativeResourceHandoff.v'))
    const checks = rows.map((row, index) =>
      [
        'Example receipt_' + index + ' :',
        '  decide_receipt ' + nat(row.connection) + ' ' + wirePath(row) + ' =',
        '  ' + wireVerdict(row) + '.',
        'Proof. reflexivity. Qed.',
      ].join('\n'),
    )
    writeFileSync(
      join(scratch, 'NotebookHandoffReceipts.v'),
      [
        'From Stdlib Require Import List PeanoNat.',
        'Require NativeResourceHandoff.',
        'Import ListNotations NativeResourceHandoff.NativeHandoff.',
        'Inductive RuntimeTicket := runtime_ticket (owner job ticket token : nat).',
        'Definition decide_receipt := @decide nat nat nat RuntimeTicket Nat.eq_dec Nat.eq_dec.',
        ...checks,
        '',
      ].join('\n'),
    )
    for (const file of ['NativeResourceHandoff.v', 'NotebookHandoffReceipts.v']) {
      try {
        execFileSync('rocq', ['compile', file], {
          cwd: scratch,
          encoding: 'utf8',
          timeout: 30_000,
          stdio: 'pipe',
        })
      } catch (error) {
        throw new Error('Could not check Notebook handoff receipts in Rocq.\n' + error.message, {
          cause: error,
        })
      }
    }
  } finally {
    rmSync(scratch, { recursive: true, force: true })
  }
}

function namedVariant(notebook, name) {
  return one(notebook.cases, (row) => row.name === name, 'exact observed Notebook variant')
}

/** Check populated finite ownership paths against Rocq using independent runtime evidence. */
export function verifyNotebookSqliteHandoffParity(notebook = runNotebookSqliteHandoffEvidence()) {
  assert.equal(notebook.cases.length, expectedAttempts.size)
  const attempts = [...expectedAttempts].flatMap(([name, expected]) => {
    const variant = namedVariant(notebook, name)
    const projected = variant.attempts.map((attempt) => projectAttempt(variant, attempt))
    assert.deepEqual(
      projected.map(({ verdict }) => verdict),
      expected,
      name,
    )
    return projected.map((attempt) => ({ variant: name, ...attempt }))
  })

  const baseline = namedVariant(notebook, 'unchanged')
  const [first, second] = baseline.attempts
  const compensated = projectAttempt(baseline, second)
  const sameSitePeer = projectAttempt(baseline, first)
  assert.notEqual(compensated.connection, sameSitePeer.connection)
  const [compensatingRelease] = compensated.word
  const withoutAcquired = {
    ...baseline,
    startupReceipts: baseline.startupReceipts.filter(
      ({ generation, action }) => generation !== first.owner || action !== 'acquired',
    ),
  }
  const withoutClose = {
    ...baseline,
    physical: baseline.physical.filter(
      ({ generation, kind }) => generation !== second.generation || kind !== 'native-close',
    ),
  }
  const controls = [
    {
      ...compensated,
      name: 'substituted connection from the same allocation site',
      word: [{ ...compensatingRelease, connection: sameSitePeer.connection }],
      verdict: 'abandoned',
    },
    {
      name: 'missing acquired receipt with subsequent physical teardown',
      ...projectAttempt(withoutAcquired, first),
    },
    {
      name: 'closed probe with missing native close evidence',
      ...projectAttempt(withoutClose, second),
    },
  ]
  assert.deepEqual(
    controls.map(({ verdict }) => verdict),
    ['abandoned', 'unknown', 'unknown'],
  )
  checkWithRocq([...attempts, ...controls])
  return { source: notebook.source, sourceSha256: notebook.sourceSha256, attempts, controls }
}

if (process.argv[1] && pathToFileURL(resolve(process.argv[1])).href === import.meta.url) {
  process.stdout.write(JSON.stringify(verifyNotebookSqliteHandoffParity()) + '\n')
}
