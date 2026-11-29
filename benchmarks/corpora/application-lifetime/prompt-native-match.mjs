import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { resolve } from 'node:path'
import { pathToFileURL } from 'node:url'

const grounds = Object.freeze({
  'native-setup-and-effect-semantics':
    'Actual pinned Cordis engine executes both nested effect callbacks and the repaired cleanup.',
  'selected-prefix-reached':
    'The failed main observer is inserted before native effect invocation and the host registration.',
  'same-set-and-fresh-entry':
    'Exact row membership changes from false to true at insertion and from true to false at the repaired deletion.',
  'synchronous-effect-interruption':
    'An occupied native host registration throws inside the effect, the exact failure is caught, and later enrollment is not entered.',
  'entry-not-removed-by-other-work':
    'After awaited disposal the current Set is still iterated into the failed mode callback in the late profile.',
})

function unique(source, anchor) {
  const start = source.indexOf(anchor)
  assert.ok(start >= 0 && source.lastIndexOf(anchor) === start, anchor)
  return start
}

export function corroborateNativePrompt(finding, observed, sourceFile, source) {
  const { receipt } = observed.observed
  assert.equal(observed.id, 'native-prompt-rollback')
  assert.equal(receipt.source, observed.file)
  assert.equal(receipt.sourceDigest, observed.sourceDigest)
  assert.equal(createHash('sha256').update(source).digest('hex'), observed.sourceDigest)
  assert.equal(receipt.engine.package, 'cordis')
  assert.equal(receipt.engine.version, '4.0.0-rc.13')
  assert.match(receipt.engine.digest, /^[\da-f]{64}$/)
  if (!finding) return { status: 'unrecognized' }
  const { evidence } = finding
  assert.equal(finding.code, 'CL4004')
  assert.equal(finding.sourceVerdict, 'unknown')
  assert.equal(evidence.kind, 'late-cleanup-enrollment')
  assert.equal(evidence.guard.truth, false)

  function sourceRange(range, anchor, token = anchor) {
    const start = anchor === undefined ? undefined : unique(source, anchor) + anchor.indexOf(token)
    assert.equal(realpathSync(range.file), sourceFile)
    if (start !== undefined) assert.deepEqual([range.start, range.end], [start, start + token.length])
    const point = (offset) => {
      const prefix = source.slice(0, offset).split('\n')
      return [prefix.length, prefix.at(-1).length + 1]
    }
    assert.deepEqual([range.line, range.column], point(range.start))
    assert.deepEqual([range.endLine, range.endColumn], point(range.end))
    return { ...range, file: observed.file }
  }
  const interrupt = 'ctx.effect(() => host.register(key, mode))'
  const enrollment = 'if (!enrollFirst) ctx.effect(() => release)'
  const ranges = {
    setup: sourceRange(evidence.setup),
    insertion: sourceRange(evidence.insertion, 'current.rows.add(row)'),
    interruption: sourceRange(evidence.interruption, interrupt),
    effectBody: sourceRange(evidence.effectBody, interrupt, 'host.register(key, mode)'),
    enrollment: sourceRange(evidence.enrollment, enrollment, 'ctx.effect(() => release)'),
    deletion: sourceRange(evidence.deletion, 'current.rows.delete(row)'),
    guard: sourceRange(evidence.guard.site, enrollment, 'enrollFirst'),
  }
  const setupPrefix = 'const handle = root.use((ctx) => {'
  assert.equal(ranges.setup.start, unique(source, setupPrefix) + setupPrefix.length - 1)
  assert.equal(ranges.setup.end, unique(source, '})\n    await Promise.resolve(handle)') + 1)
  assert.equal(ranges.setup.line, observed.line)
  assert.equal(ranges.insertion.line, observed.subjectLine)
  assert.deepEqual(sourceRange(finding, 'current.rows.add(row)').start, ranges.insertion.start)

  function event(profile, kind, field = 'chronology') {
    const matches = profile[field].filter((e) => e.kind === kind)
    assert.equal(matches.length, 1, kind)
    return matches[0]
  }
  function inside(range, hit) {
    assert.equal(hit.file, range.file)
    assert.equal(hit.line, range.line)
    assert.ok(hit.column >= range.column && hit.column < range.endColumn)
  }
  const { late, repaired } = receipt
  assert.equal(late.enrollFirst, false)
  assert.equal(repaired.enrollFirst, true)
  for (const profile of [late, repaired]) {
    const tape = profile.chronology
    assert.deepEqual(
      tape.map(({ kind }) => kind),
      [
        'insertion',
        'observer-added',
        ...(profile.enrollFirst ? ['enroll-before'] : []),
        'interrupting-effect',
        'host-registration',
        'host-collision',
        ...(profile.enrollFirst ? ['release-enter', 'release-return'] : []),
        'collision-caught',
        'dispose-called',
        'dispose-joined',
        ...(profile.enrollFirst ? [] : ['notified']),
      ],
    )
    assert.ok(tape.every((entry, index) => !index || entry.step > tape[index - 1].step))
    for (const [field, kind] of [
      ['insertion', 'insertion'],
      ['interruption', 'interrupting-effect'],
      ['effectBody', 'host-registration'],
    ])
      inside(ranges[field], event(profile, kind).at)
    const skippedCall = event(profile, 'late-enrollment-call', 'absent')
    assert.equal(skippedCall.matchedHits, 0)
    inside(ranges.enrollment, skippedCall.at)
    assert.equal(event(profile, 'insertion').value.present, false)
    assert.equal(event(profile, 'observer-added').value.present, true)
    assert.equal(event(profile, 'observer-added').value.enrollFirst, profile.enrollFirst)
    assert.equal(event(profile, 'host-registration').nativeStack, true)
    assert.equal(event(profile, 'host-collision').nativeStack, true)
    assert.deepEqual(event(profile, 'host-collision').value, {
      name: 'mode-ptc',
      body: 'main',
      occupied: true,
    })
    assert.equal(event(profile, 'collision-caught').value.collision, true)
  }
  inside(ranges.deletion, event(repaired, 'release-enter').at)
  assert.equal(event(repaired, 'release-enter').value.present, true)
  assert.equal(event(repaired, 'release-return').value.present, false)
  assert.equal(event(late, 'release-enter', 'absent').matchedHits, 0)
  assert.equal(event(repaired, 'notified', 'absent').matchedHits, 0)
  const ghost = event(late, 'notified')
  assert.deepEqual(ghost.value, { id: 'failed', mode: 'main' })
  const dispatch = unique(source, 'for (const row of family?.rows ?? []) row.changed()')
  assert.equal(ghost.dispatch.file, observed.file)
  assert.equal(ghost.dispatch.line, source.slice(0, dispatch).split('\n').length)
  assert.ok(event(late, 'dispose-joined').step < ghost.step)
  assert.deepEqual(evidence.premises, Object.keys(grounds))
  return {
    status: 'corroborated',
    code: finding.code,
    sourceVerdict: finding.sourceVerdict,
    scope: 'same frozen deployment and executed host path',
    ranges,
    guardTruth: evidence.guard.truth,
    dischargedForThisRun: grounds,
  }
}

export async function evaluateNativePrompt(root, analyzer, row, observed) {
  const { analyzeProject } = await import(pathToFileURL(analyzer))
  const project = resolve(root, row.project)
  const path = realpathSync(resolve(root, row.file))
  const report = analyzeProject(project, { mode: 'native' })
  const findings = report.diagnostics.filter(({ stableCode }) => stableCode === 'CL4004')
  const obligations = report.obligations.filter(({ kind }) => kind === 'native-rollback')
  assert.equal(findings.length, obligations.length)
  assert.ok(
    findings.length <= 1,
    'Expected one native rollback source candidate in this frozen fixture.',
  )
  const [diagnostic] = findings
  const [obligation] = obligations
  let finding
  if (diagnostic) {
    assert.equal(diagnostic.category, 'finding')
    for (const key of ['file', 'line', 'column', 'endLine', 'endColumn']) {
      assert.equal(diagnostic[key], obligation[key])
      assert.equal(diagnostic[key], obligation.evidence.insertion[key])
    }
    finding = {
      ...obligation.evidence.insertion,
      code: diagnostic.stableCode,
      evidence: obligation.evidence,
      sourceVerdict: obligation.verdict,
    }
  }
  return corroborateNativePrompt(finding, observed, path, readFileSync(path, 'utf8'))
}
