import assert from 'node:assert/strict'
import { readFileSync, writeFileSync } from 'node:fs'
import { observe, specimens } from './programs.ts'

const manifest = JSON.parse(readFileSync(new URL('manifest.json', import.meta.url), 'utf8'))
const source = readFileSync(new URL('programs.ts', import.meta.url), 'utf8')
function unique(rows, predicate, description) {
  const matches = rows.filter(predicate)
  assert.equal(matches.length, 1, description)
  return matches[0]
}
assert.deepEqual(
  manifest.cases.map(({ id }) => id),
  Object.keys(specimens),
)
const observations = []
for (const { id, anchor, expected, truth } of manifest.cases) {
  assert.equal(source.split(anchor.replace(')=>{', ') => {')).length, 2, id)
  const { result, failure, calls, trace } = await observe(specimens[id])
  const entry = unique(trace, (e) => e.kind === 'ordered-enter' && e.index === 0, id)
  const call = unique(
    trace,
    (e) => e.kind === 'call' && e.request === entry.request && e.call === entry.call,
    id,
  )
  const owner = unique(
    trace,
    (e) => e.kind === 'own' && e.generation === call.owner && e.token === call.registration,
    id,
  )
  assert.equal(owner.orderKey, 'screen', id)
  const selected = unique(trace, (e) => e.kind === 'select' && e.request === entry.request, id)
  assert.equal(selected.registrations[0], owner.token, id)
  const attempts = trace.filter((e) => e.kind === 'ordered-next' || e.kind === 'ordered-next-refused')
  const ack = unique(trace, (e) => e.kind === 'ack' && e.call === entry.call, id)
  const untilAck = [entry, ...attempts, ack].map((e) => trace.indexOf(e))
  assert.ok(
    untilAck.every((index, i) => i === 0 || untilAck[i - 1] < index),
    id,
  )
  assert.equal(attempts.length, expected.attempts, id)
  assert.deepEqual(calls, attempts.length ? ['SFO'] : [], id)
  if (attempts.length) {
    for (const key of ['request', 'index', 'call']) assert.equal(attempts[0][key], entry[key], id)
    assert.equal(attempts[0].kind, 'ordered-next', id)
  }
  if (expected.outcome === 'repeat') {
    assert.deepEqual(attempts[1], { ...attempts[0], kind: 'ordered-next-refused' }, id)
    assert.ok(failure instanceof TypeError, id)
    assert.match(failure.message, /already been used/)
  } else if (expected.outcome === 'tdz') {
    assert.ok(failure instanceof ReferenceError, id)
    assert.match(failure.message, /enabled.*before initialization/)
  } else {
    assert.equal(failure, undefined, id)
    assert.deepEqual(
      result,
      { kind: 'value', value: expected.outcome === 'live' ? 'live weather:SFO' : 'cached weather' },
      id,
    )
  }
  observations.push({
    id,
    truth,
    attempts,
    tail: calls,
    result,
    failure: failure && { name: failure.name, message: failure.message },
  })
}
const text = JSON.stringify({ observations }, null, 2) + '\n'
const destination = process.argv[2]
if (destination) writeFileSync(destination, text)
else process.stdout.write(text)
