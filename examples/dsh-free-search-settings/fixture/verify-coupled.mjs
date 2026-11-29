import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { existsSync, realpathSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { wireChronological } from '../../../verification/conformance/chronological-managed.mjs'
import { runFixture } from './run.mjs'

export function verifyCoupledChronology(replay) {
  const { status, chronology } = runFixture('coupled', { traceChronological: true })
  assert.equal(status, 0, 'The coupled DSH comparison must succeed before replay.')
  assert.ok(chronology.length > 0)

  const [english, held, chinese, ...remaining] = chronology.filter(
    ({ kind }) => kind === 'publication-open',
  )
  assert.deepEqual(remaining, [])
  assert.ok(english && held && chinese, 'Expected three real tool turns.')
  assert.equal(english.watch, held.watch)
  assert.equal(held.watch, chinese.watch)
  assert.equal(english.draft, held.draft)
  assert.notEqual(held.draft, chinese.draft)

  for (const opening of [english, held, chinese]) {
    const members = chronology.filter(
      ({ kind, lease }) => kind === 'publication-member-start' && lease === opening.lease,
    )
    assert.equal(
      members.length,
      3,
      'Each turn assembles, invokes, then assembles from one publication.',
    )
    assert.ok(members.every(({ draft }) => draft === opening.draft))
  }
  const heldClose = chronology.findIndex(
    ({ kind, lease }) => kind === 'publication-close' && lease === held.lease,
  )
  const freshClose = chronology.findIndex(
    ({ kind, lease }) => kind === 'publication-close' && lease === chinese.lease,
  )
  assert.ok(freshClose >= 0 && heldClose > freshClose, 'The earlier turn drains after the fresh turn.')

  const lateMember = chronology.find(
    ({ kind, lease }, index) =>
      kind === 'publication-member-start' && lease === held.lease && index > freshClose,
  )
  assert.ok(lateMember, 'Expected the old publication to serve a member after the fresh turn.')

  const commands = [...chronology.map(wireChronological), 'joint-complete']
  function check(tape, refused, label) {
    const rows = replay(tape.join('\n') + '\n')
      .trimEnd()
      .split('\n')
    assert.equal(rows.length, tape.length, 'The checker must answer every command.')
    for (const [index, row] of rows.entries()) {
      const command = tape[index].split(' ', 1)[0]
      assert.equal(
        JSON.parse(row).accepted,
        index !== refused,
        label + ' at receipt ' + (index + 1) + ' (' + command + ')',
      )
    }
  }

  check(commands, -1, 'Replay the recorded lifetime')
  const changes = [
    [chronology.indexOf(held), { ...held, draft: chinese.draft }, 'Reject a lease on a future draft'],
    [
      chronology.indexOf(lateMember),
      { ...lateMember, draft: chinese.draft },
      'Reject redirecting a held member to the replacement draft',
    ],
    [
      chronology.indexOf(lateMember),
      chronology[heldClose],
      'Reject closing the held lease before the turn has finished',
    ],
  ]
  for (const [index, receipt, label] of changes) {
    const withProbe = [
      ...commands.slice(0, index),
      wireChronological(receipt),
      ...commands.slice(index),
    ]
    check(withProbe, index, label)
  }

  console.log(
    `Rocq accepted ${chronology.length} real lifecycle receipts and joint-complete. ` +
      `It rejected ${changes.length} altered publication receipts.`,
  )
}

async function main() {
  const executable = process.argv[2]
  assert.ok(process.argv.length <= 3, 'Supply at most one extracted replay executable.')
  if (executable) {
    verifyCoupledChronology((input) => {
      const result = spawnSync(resolve(executable), ['reactive'], { input, encoding: 'utf8' })
      if (result.error) throw result.error
      assert.equal(result.status, 0, 'The extracted checker failed: ' + result.stderr)
      return result.stdout
    })
    return
  }

  const { withRocqReference, kernelProtocol, rocqRevision } =
    await import('../../../verification/extraction/build-reference.mjs')
  await withRocqReference(
    (reference, { chronologicalReplay }) => {
      const version = JSON.parse(reference('version\n'))
      assert.equal(version.protocol, kernelProtocol)
      assert.equal(version.revision, rocqRevision)
      verifyCoupledChronology(chronologicalReplay)
    },
    { chronological: true },
  )
}

const entry = process.argv[1]
if (entry && existsSync(entry) && realpathSync(entry) === fileURLToPath(import.meta.url)) await main()
