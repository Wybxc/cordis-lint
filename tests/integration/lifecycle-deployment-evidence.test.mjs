import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import * as api from 'cordis-safe'
import {
  continuationReuseReceipts,
  runCorpusContinuationEvidence,
} from '../../benchmarks/corpora/lifecycle/deployment-evidence.mjs'
import {
  joinContinuationDeployments,
  joinContinuationRun,
} from '../../benchmarks/corpora/lifecycle/deployment-join.mjs'

const root = new URL('../../', import.meta.url)
const sha256 = (input) => createHash('sha256').update(input).digest('hex')

function readFrozenCases() {
  const manifest = readFileSync(new URL('benchmarks/corpora/lifecycle/manifest.json', root))
  const manifestDigest = sha256(manifest)
  const cases = JSON.parse(manifest).cases.map((item) => {
    const project = realpathSync(fileURLToPath(new URL(item.project, root)))
    const file = realpathSync(fileURLToPath(new URL(item.file, root)))
    const text = readFileSync(file, 'utf8')
    const line = text.slice(0, text.indexOf(item.anchor.text)).split('\n').length
    return {
      ...item,
      project,
      file,
      position: { line, column: item.anchor.column },
      sourceDigest: sha256(text),
    }
  })
  return { manifestDigest, cases }
}

test('controlled continuation evidence joins only the frozen callback and exact admitted call', async () => {
  const { manifestDigest, cases } = readFrozenCases()
  const { observations } = await runCorpusContinuationEvidence(api)
  const inputs = { manifestDigest, cases, scopes: new Map(), observations }
  const joined = joinContinuationDeployments(inputs)
  assert.equal(joined.split, 'development')
  assert.equal(joined.summary.repeatAfterCompletedForward, 8)
  assert.equal(joined.summary.repeatBeforeForwardCompletion, 2)
  assert.equal(joined.summary.shortCircuits, 8)
  assert.equal(joined.summary.rolledBackRegistrations, 1)
  const direct = joined.cases.find(({ id }) => id === 'direct-twice')
  const alias = joined.cases.find(({ id }) => id === 'alias-twice')
  assert.equal(direct.source.binding, 'DirectTwice')
  assert.equal(alias.source.binding, 'AliasTwice')
  assert.deepEqual(
    direct.runs.map(({ outcome }) => outcome),
    ['short-circuited', 'repeat-after-completed-forward'],
  )
  assert.ok(direct.runs[1].refusalBeforeAck)
  assert.ok(direct.runs[1].firstCompletedBeforeRefusal)
  assert.equal(
    joinContinuationDeployments({
      ...inputs,
      cases: cases.filter(({ split }) => split === 'holdout'),
      observations: [],
    }).summary.cases,
    0,
  )

  const actual = observations.find(({ id, input }) => id === direct.id && input === 1)
  const other = observations.find(({ id, input }) => id === alias.id && input === 1)
  assert.throws(
    () =>
      joinContinuationDeployments({
        ...inputs,
        observations: observations.map((entry) =>
          entry === actual ? { ...entry, trace: other.trace } : entry,
        ),
      }),
    /original controlled case capture/,
  )
  assert.throws(
    () =>
      joinContinuationDeployments({
        ...inputs,
        cases: cases.map((entry) =>
          entry.id === direct.id
            ? { ...entry, anchor: cases.find(({ id }) => id === alias.id).anchor }
            : entry,
        ),
      }),
    /frozen anchor/,
  )
  const caseItem = cases.find(({ id }) => id === direct.id)
  assert.throws(
    () =>
      joinContinuationDeployments({
        ...inputs,
        scopes: new Map([
          [
            direct.id,
            {
              file: caseItem.file,
              ...direct.source.callback,
              endColumn: direct.source.callback.endColumn + 1,
            },
          ],
        ]),
      }),
    /callback span endColumn/,
  )
  assert.throws(
    () => joinContinuationDeployments({ ...inputs, manifestDigest: 'incorrect' }),
    /frozen manifest/,
  )

  assert.throws(
    () => joinContinuationDeployments({ ...inputs, expressionRuntimeSha256: '0'.repeat(64) }),
    /runtime script digest/,
  )

  const copy = () => structuredClone(actual)
  const wrongPosition = copy()
  wrongPosition.trace.find(({ kind }) => kind === 'select').position += 1
  assert.throws(() => joinContinuationRun(wrongPosition, direct.source))
  const wrongRefusal = copy()
  wrongRefusal.trace.find(({ kind }) => kind === 'ordered-next-refused').work += 1
  assert.throws(() => joinContinuationRun(wrongRefusal, direct.source))
  const lateRefusal = copy()
  const [refusal] = lateRefusal.trace.splice(
    lateRefusal.trace.findIndex(({ kind }) => kind === 'ordered-next-refused'),
    1,
  )
  const ack = lateRefusal.trace.findIndex(({ kind, call }) => kind === 'ack' && call === refusal.call)
  lateRefusal.trace.splice(ack + 1, 0, refusal)
  lateRefusal.receipts = continuationReuseReceipts(lateRefusal.trace)
  assert.equal(lateRefusal.receipts[0].beforeAck, false)
  assert.throws(() => joinContinuationRun(lateRefusal, direct.source))

  const earlyRefusal = copy()
  const [finish] = earlyRefusal.trace.splice(
    earlyRefusal.trace.findIndex(
      ({ kind, call, action }) =>
        kind === 'invocation' &&
        call === refusal.call &&
        action.kind === 'operation-finish' &&
        action.ticket === refusal.work,
    ),
    1,
  )
  const repeat = earlyRefusal.trace.findIndex(({ kind }) => kind === 'ordered-next-refused')
  earlyRefusal.trace.splice(repeat + 1, 0, finish)
  earlyRefusal.receipts = continuationReuseReceipts(earlyRefusal.trace)
  assert.equal(earlyRefusal.receipts[0].firstCompletedBeforeRefusal, false)
  assert.throws(() => joinContinuationRun(earlyRefusal, direct.source))
})

test('the V8 recorder correlates exact executed call expressions with static helper paths', () => {
  const benchmark = fileURLToPath(new URL('benchmarks/lifecycle-accuracy.mjs', root))
  // Keep the debugger session independent of the already active test process.
  const run = spawnSync(process.execPath, [benchmark, '--split', 'all', '--deployment-expressions'], {
    cwd: fileURLToPath(root),
    encoding: 'utf8',
    timeout: 30_000,
    maxBuffer: 2 * 1024 * 1024,
  })
  assert.ifError(run.error)
  assert.equal(run.status, 0, run.stderr)
  const { cases: joined, summary } = JSON.parse(run.stdout).deployment
  assert.equal(summary.expressionRuns, 19)
  assert.equal(summary.observedExpressionPairs, 10)
  assert.equal(summary.exactStaticCandidateMatches, 9)
  assert.equal(summary.staticUnknownWithObservedRepeat, 9)

  const wrapper = joined.find(({ id }) => id === 'async-wrapper-twice')
  assert.equal(wrapper.staticVerdict, 'unknown')
  assert.deepEqual(wrapper.runs[0].expressionEvidence.attempts, [])
  const { attempts, candidateAgreement } = wrapper.runs[1].expressionEvidence
  assert.equal(candidateAgreement, 'exact')
  assert.deepEqual(attempts[0].site, attempts[1].site)
  assert.deepEqual(
    attempts.map(({ via }) => via.map(({ line, async }) => [line, async])),
    [[[160, true]], [[161, true]]],
  )
  const rollback = joined.find(({ id }) => id === 'target-registration-rolls-back')
  assert.deepEqual(rollback.runs[0].expressionEvidence.attempts, [])
})
