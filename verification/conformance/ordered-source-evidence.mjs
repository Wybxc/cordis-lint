import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { checkReplay, wireDirectLifecycle } from './direct-lifecycle.mjs'

const root = new URL('../../', import.meta.url)
const fixture = 'benchmarks/corpora/lifecycle/continuations.ts'
const scripts = new Map([
  [fixture, 0],
  ['benchmarks/corpora/lifecycle/helpers.ts', 1],
])

function siteWire({ file, line, column, endLine, endColumn }) {
  const script = scripts.get(file)
  assert.notEqual(script, undefined, 'Expected a checked, frozen source script.')
  return [script, line, column, endLine, endColumn].join(':')
}

function pathWire({ site, via }) {
  return [site, ...via].map(siteWire).join(';')
}

/** Replay observed paths against the frozen, independently measured source ranges. */
export function buildOrderedSourceScenarios(deployment, observations, manifestDigest) {
  const archive = JSON.parse(
    readFileSync(new URL('benchmarks/corpora/lifecycle/expression-comparison.json', root), 'utf8'),
  )
  assert.equal(archive.manifestDigest, manifestDigest)
  const expected = new Map(archive.replaySourcePaths.map((row) => [row.id + '/' + row.input, row]))
  const scenarios = []
  for (const group of deployment.cases) {
    for (const run of group.runs) {
      const reference = expected.get(group.id + '/' + run.input)
      if (!reference) continue
      const match = run.expressionEvidence
      assert.ok(
        match?.attempts.length === 2 && match.attempts.every(({ completePath }) => completePath),
      )
      const observation = observations.find(({ id, input }) => id === group.id && input === run.input)
      assert.ok(observation, 'Expected this controlled run.')
      const bounds = reference.attempts
      const registration = siteWire({ file: fixture, ...group.source.registration })
      const origin = [run.generation, run.provider, run.registration, registration].join(' ')
      const commands = [
        {
          command: ['source-repeat-candidate', '0', origin, ...bounds.map(pathWire)].join(' '),
        },
      ]
      const [first, refused] = match.attempts
      let firstMarked = false
      let refusalMarked = false
      let acknowledged = false
      let refusal
      for (const event of observation.trace) {
        const frame = [event.request, event.index, event.call, event.work].join(' ')
        const sameCall = event.request === run.request && event.call === run.call && event.index === 0
        if (sameCall && event.kind === 'ordered-next') {
          assert.ok(!firstMarked)
          const wrongPath = { ...first, via: [...first.via, first.site] }
          commands.push({
            command: ['source-mark-first', '0', frame, origin, pathWire(wrongPath)].join(' '),
            probe: 'different authored call path',
          })
          commands.push({
            command: ['source-mark-first', '0', frame, origin, pathWire(first)].join(' '),
          })
          firstMarked = true
        } else if (sameCall && event.kind === 'ordered-next-refused') {
          assert.ok(firstMarked && !refusalMarked)
          const wrongWork = [event.request, event.index, event.call, event.work + 1].join(' ')
          commands.push({
            command: ['source-mark-refused', '0', wrongWork, origin, pathWire(refused)].join(' '),
            probe: 'different redeemed work ticket',
          })
          refusal = ['source-mark-refused', '0', frame, origin, pathWire(refused)].join(' ')
          commands.push({ command: refusal })
          refusalMarked = true
        } else {
          commands.push({ command: wireDirectLifecycle(event) })
          if (event.kind === 'ack' && event.call === run.call) {
            assert.ok(refusalMarked && !acknowledged)
            commands.push({ command: refusal, probe: 'source mark after physical acknowledgment' })
            acknowledged = true
          }
        }
      }
      assert.ok(firstMarked && refusalMarked && acknowledged)
      commands.push({ command: 'joint-complete' })
      scenarios.push({ note: group.id, commands })
    }
  }
  assert.equal(scenarios.length, expected.size)
  return scenarios
}

export function verifyOrderedSourceEvidence(replay) {
  // Open the debugger in the same fresh process used for the measured corpus.
  const output = execFileSync(
    process.execPath,
    [
      fileURLToPath(new URL('benchmarks/lifecycle-accuracy.mjs', root)),
      '--deployment-expressions',
      '--source-replay-input',
    ],
    { cwd: fileURLToPath(root), encoding: 'utf8', maxBuffer: 2 * 1024 * 1024, timeout: 60_000 },
  )
  const { orderedSourceReplay } = JSON.parse(output)
  assert.equal(orderedSourceReplay.length, 9)
  for (const { note, commands } of orderedSourceReplay) {
    checkReplay(replay, commands, 'source-marked continuation ' + note)
  }
  const refused = orderedSourceReplay.flatMap(({ commands }) => commands.filter(({ probe }) => probe))
  console.log(
    `Rocq authored continuation marks: ${orderedSourceReplay.length} observed source pairs and ${refused.length} refused changes.`,
  )
}
