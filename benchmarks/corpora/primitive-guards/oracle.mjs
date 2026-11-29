import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { runProgram, specimens } from './programs.ts'

const manifest = JSON.parse(readFileSync(new URL('manifest.json', import.meta.url), 'utf8'))
const source = readFileSync(new URL('programs.ts', import.meta.url), 'utf8')
assert.equal(manifest.schema, 1)
const cases = new Map(manifest.cases.map((item) => [item.id, item]))
assert.equal(cases.size, manifest.cases.length)
assert.deepEqual([...cases.keys()].sort(), Object.keys(specimens).sort())
for (const item of cases.values()) {
  assert.equal(source.split(item.anchor.text).length, 2, item.id + ' unique source anchor')
}

const numeric = [
  ['minus-infinity', -Infinity],
  ['minus-two', -2],
  ['minus-one', -1],
  ['minus-zero', -0],
  ['zero', 0],
  ['one', 1],
  ['two', 2],
  ['infinity', Infinity],
  ['nan', NaN],
]
const primitiveInputs = [
  ...numeric,
  ['positive-string', '1'],
  ['zero-string', '0'],
  ['unrelated-string', 'hello'],
  ['true', true],
  ['false', false],
  ['null', null],
  ['undefined', undefined],
  ['zero-bigint', 0n],
  ['symbol', Symbol('coercion cannot convert this symbol')],
]
const objectInputs = ['coercion-flip', 'coercion-throw', 'getter-flip', 'getter-nan', 'getter-throw']
const labels = [...primitiveInputs.map(([id]) => id), ...objectInputs]

function inputFor(id, state) {
  const primitive = primitiveInputs.find(([name]) => name === id)
  if (primitive) return primitive[1]
  if (id.startsWith('coercion-')) {
    return {
      [Symbol.toPrimitive](hint) {
        assert.equal(hint, 'number')
        state.coercions++
        if (id === 'coercion-throw') throw state.sentinel
        return state.coercions === 1 ? 1 : -1
      },
    }
  }
  return {
    get sample() {
      state.reads++
      if (id === 'getter-throw') throw state.sentinel
      if (id === 'getter-nan') return NaN
      return state.reads === 1 ? 1 : -1
    },
  }
}

const isNumber = (id) => numeric.some(([name]) => name === id)
const zeros = ['minus-zero', 'zero']
const positive = ['one', 'two', 'infinity']
const closedAttempts = {
  'ordered-numbers': (id) => Number(isNumber(id) && id !== 'nan'),
  'all-numbers': (id) => Number(isNumber(id)),
  'outside-minus-one-to-one': (id) => Number(['minus-infinity', 'minus-two', ...positive].includes(id)),
  'overlap-zero': (id) => Number(isNumber(id) && id !== 'nan') + Number(zeros.includes(id)),
  'overlap-nan': (id) => Number(isNumber(id)) + Number(id === 'nan'),
  'overlap-positive': (id) => Number(zeros.includes(id)) + 2 * Number(positive.includes(id)),
  'all-inputs': () => 2,
}

function expected(behavior, id) {
  const closed = closedAttempts[behavior]
  if (closed) return { attempts: closed(id), reads: 0, coercions: 0 }
  if (behavior === 'erased-contract') {
    const coercedOnce = ['positive-string', 'zero-string', 'true', 'false', 'null', 'zero-bigint']
    const attempts =
      id === 'coercion-flip' ? 2 : Number((isNumber(id) && id !== 'nan') || coercedOnce.includes(id))
    return {
      attempts,
      reads: 0,
      coercions: id === 'coercion-flip' ? 2 : Number(id === 'coercion-throw'),
      exception: id === 'coercion-throw' ? 'sentinel' : id === 'symbol' ? 'type error' : undefined,
    }
  }
  assert.ok(behavior === 'getter-snapshot' || behavior === 'getter-twice')
  const reads = id === 'getter-throw' ? 1 : Number(id.startsWith('getter-'))
  const accessCount = behavior === 'getter-twice' ? 2 : 1
  return {
    attempts: id === 'getter-flip' ? accessCount : 0,
    reads: id === 'getter-throw' ? reads : reads * accessCount,
    coercions: 0,
    exception: id === 'getter-throw' ? 'sentinel' : undefined,
  }
}

const results = []
for (const { id, behavior, truth } of cases.values()) {
  const repeats = []
  const faults = []
  for (const label of labels) {
    const state = { reads: 0, coercions: 0, sentinel: new Error('host operand did not complete') }
    const input = inputFor(label, state)
    const { result, thrown, log, trace } = await runProgram(specimens[id], input)
    const name = id + ' at ' + label
    const expectedRun = expected(behavior, label)
    assert.equal(state.reads, expectedRun.reads, name)
    assert.equal(state.coercions, expectedRun.coercions, name)

    const [entry] = trace.filter(({ kind, index }) => kind === 'ordered-enter' && index === 0)
    assert.ok(entry, name + ' subject was admitted')
    const admitted = trace.find(({ kind, call }) => kind === 'call' && call === entry.call)
    assert.ok(
      admitted &&
        trace.some(
          (event) =>
            event.kind === 'own' &&
            event.generation === admitted.owner &&
            event.token === admitted.registration &&
            event.orderKey === 'subject',
        ),
      name + ' executed the subject registration',
    )
    const attempts = trace.filter(
      ({ kind }) => kind === 'ordered-next' || kind === 'ordered-next-refused',
    )
    assert.equal(attempts.length, expectedRun.attempts, name)
    assert.equal(log.length, Math.min(attempts.length, 1), name + ' terminal entries')
    if (attempts.length) {
      const [accepted] = attempts
      assert.equal(accepted.kind, 'ordered-next', name)
      for (const field of ['request', 'index', 'call']) {
        assert.equal(accepted[field], entry[field], name)
      }
    }
    if (attempts.length === 2) {
      const [accepted, refused] = attempts
      assert.deepEqual(refused, { ...accepted, kind: 'ordered-next-refused' }, name)
      const ackAt = trace.findIndex(({ kind, call }) => kind === 'ack' && call === refused.call)
      assert.ok(trace.indexOf(accepted) < trace.indexOf(refused) && trace.indexOf(refused) < ackAt)
      assert.ok(thrown instanceof TypeError, name)
      repeats.push(label)
    } else if (expectedRun.exception) {
      if (expectedRun.exception === 'sentinel') assert.equal(thrown, state.sentinel, name)
      else assert.ok(thrown instanceof TypeError, name)
      faults.push(label)
    } else {
      assert.equal(thrown, undefined, name)
      assert.equal(result.kind, 'value', name)
    }
  }
  if (truth === 'satisfies') assert.deepEqual(repeats, [], id)
  if (truth === 'violates') assert.ok(repeats.length > 0, id)
  if (truth === 'contract-dependent') {
    assert.ok(repeats.length > 0 && repeats.every((label) => !isNumber(label)), id)
  }
  results.push({ id, truth, inputs: labels.length, repeats, faults })
}
process.stdout.write(JSON.stringify({ schema: 1, inputs: labels, cases: results }, null, 2) + '\n')
