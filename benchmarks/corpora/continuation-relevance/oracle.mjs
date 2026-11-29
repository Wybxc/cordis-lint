import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { exercise, specimens } from './programs.ts'

const manifestUrl = new URL('./manifest.json', import.meta.url)
const manifestSource = readFileSync(manifestUrl)
const { cases } = JSON.parse(manifestSource)
const inputs = [
  ['manifest.json', manifestSource],
  ...['programs.ts', 'business.ts', 'tsconfig.json'].map((name) => [
    name,
    readFileSync(new URL(name, import.meta.url)),
  ]),
]
const digests = Object.fromEntries(
  inputs.map(([name, bytes]) => [name, createHash('sha256').update(bytes).digest('hex')]),
)
const source = inputs[1][1].toString()

function exact(rows, predicate, description) {
  const matches = rows.filter(predicate)
  assert.equal(matches.length, 1, description)
  return matches[0]
}

const once = (pass) => pass()
const twice = (pass) => {
  void pass()
  return pass()
}

async function checkExecution(component, entry, expected, id) {
  const context = `${id} at ${entry}`
  const lane = entry === 'host-once' || entry === 'host-twice' ? 'ground' : entry
  const job = Object.freeze({ shipment: 'P-417', lane })
  const { result, failure, shipped, trace } = await exercise(
    component,
    job,
    entry === 'host-twice' ? twice : once,
  )
  const enter = exact(trace, (event) => event.kind === 'ordered-enter' && event.index === 0, context)
  const call = exact(trace, (event) => event.kind === 'call' && event.call === enter.call, context)
  assert.equal(call.request, enter.request, context)
  const owner = exact(
    trace,
    (event) => event.kind === 'own' && event.token === call.registration,
    context,
  )
  assert.equal(owner.generation, call.owner, context)
  assert.equal(owner.orderKey, 'screen', context)
  const selected = exact(
    trace,
    (event) => event.kind === 'select' && event.request === enter.request,
    context,
  )
  assert.equal(selected.registrations.length, 2, context)
  assert.equal(selected.registrations[0], owner.token, context)
  const carrier = exact(
    trace,
    (event) => event.kind === 'own' && event.token === selected.registrations[1],
    context,
  )
  assert.equal(carrier.orderKey, 'carrier', context)
  const ack = exact(trace, (event) => event.kind === 'ack' && event.call === enter.call, context)
  const attempts = trace.filter(
    ({ kind }) => kind === 'ordered-next' || kind === 'ordered-next-refused',
  )
  const order = [enter, ...attempts, ack].map((event) => trace.indexOf(event))
  assert.ok(
    order.every((index, i) => i === 0 || order[i - 1] < index),
    context,
  )
  assert.deepEqual(shipped, expected === 'throw' ? [] : [job.shipment], context)
  const carrierEntered = trace.filter(
    (event) => event.kind === 'ordered-enter' && event.request === enter.request && event.index === 1,
  )
  assert.equal(carrierEntered.length, shipped.length, context)
  if (expected === 'throw') {
    assert.equal(attempts.length, 0, context)
    assert.equal(result, undefined, context)
    assert.ok(failure instanceof RangeError, context)
    assert.equal(failure.message, 'unsupported shipping lane', context)
  } else {
    const [first, second] = attempts
    assert.equal(attempts.length, expected === 'repeat' ? 2 : 1, context)
    assert.equal(first.kind, 'ordered-next', context)
    for (const field of ['request', 'index', 'call']) assert.equal(first[field], enter[field], context)
    if (expected === 'repeat') {
      assert.deepEqual(second, { ...first, kind: 'ordered-next-refused' }, context)
      assert.equal(result, undefined, context)
      assert.ok(failure instanceof TypeError, context)
      assert.match(failure.message, /already been used/, context)
    } else {
      assert.equal(failure, undefined, context)
      assert.deepEqual(result, { kind: 'value', value: 'shipped:' + job.shipment }, context)
    }
  }
  return {
    entry,
    expected,
    registration: owner.token,
    generation: owner.generation,
    attempts,
    shipped,
    result,
    failure: failure?.name,
  }
}

assert.deepEqual(
  cases.map(({ component }) => component),
  Object.keys(specimens),
)
const observations = []
for (const { id, anchor, component, truth, expectations } of cases) {
  assert.equal(source.split(anchor.text).length, 2, id)
  const executions = []
  for (const [entry, expected] of Object.entries(expectations)) {
    executions.push(await checkExecution(component, entry, expected, id))
  }
  const repeats = executions.filter(({ expected }) => expected === 'repeat').length
  if (truth === 'satisfies') assert.equal(repeats, 0, id)
  if (truth === 'violates') assert.ok(repeats > 0, id)
  if (truth === 'contract-dependent') assert.ok(repeats > 0 && repeats < executions.length, id)
  observations.push({ id, truth, executions })
}
process.stdout.write(
  JSON.stringify({ schema: 1, runtime: process.version, digests, observations }, null, 2) + '\n',
)
