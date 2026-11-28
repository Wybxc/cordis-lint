import assert from 'node:assert/strict'
import { test } from 'node:test'
import { createRuntime, definePlan } from 'cordis-safe'

const index = 'desktop.index'
const web = 'webServer'
const entry = 'widget-entry'
const event = 'index-inject'
const absent = { kind: 'absent' }
const listed = { kind: 'value', value: 'widget' }

const plan = definePlan({
  components: {
    index: {
      requires: [],
      provides: [index],
      program: [{ op: 'provide', key: index, initial: { builtIn: 'desktop' } }],
    },
    webServer: {
      requires: [],
      provides: [web],
      program: [{ op: 'provide', key: web, initial: { status: 'running' } }],
    },
    widget: {
      requires: [index],
      provides: [],
      program: [],
      reactions: { [event]: 'inject' },
    },
    inject: {
      requires: [index],
      provides: [],
      program: [{ op: 'put', key: index, slot: entry, value: 'widget' }],
    },
  },
})

test('the index dispatch contributes one owned entry with or without webServer', () => {
  const runtime = createRuntime(plan)
  runtime.install('index')
  const webServer = runtime.install('webServer')
  const widget = runtime.install('widget')
  runtime.settle()
  const indexBinding = () => runtime.inspect().bindings.find((binding) => binding.key === index)
  const entries = () => indexBinding().entries.filter((item) => item.slot === entry)
  const initialProvision = indexBinding().provision
  assert.deepEqual(runtime.read(web, 'status'), { kind: 'value', value: 'running' })
  assert.deepEqual(runtime.read(index, entry), absent)

  const first = runtime.react(widget, event)
  const dispatched = runtime.settle()
  assert.ok(dispatched.some(({ label, event }) => label.fiber === first && event.kind === 'put'))
  assert.deepEqual(runtime.read(index, entry), listed)
  const [registered] = entries()
  const counts = [entries().length]

  runtime.dispose(widget)
  const undone = runtime.settle()
  assert.ok(
    undone.some(
      ({ label, event }) =>
        label.fiber === first &&
        event.kind === 'undo' &&
        event.action.kind === 'put' &&
        event.action.token === registered.token &&
        event.action.provision === initialProvision,
    ),
  )
  assert.deepEqual(runtime.read(index, entry), absent)
  counts.push(entries().length)

  runtime.dispose(webServer)
  runtime.settle()
  assert.deepEqual(runtime.read(web, 'status'), absent)
  assert.equal(
    runtime.snapshot().services.some((service) => service.key === web),
    false,
  )
  assert.equal(indexBinding().provision, initialProvision)

  const replacement = runtime.install('widget')
  runtime.settle()
  const second = runtime.react(replacement, event)
  const dispatchedWithoutWeb = runtime.settle()
  assert.ok(
    dispatchedWithoutWeb.some(({ label, event }) => label.fiber === second && event.kind === 'put'),
  )
  assert.deepEqual(runtime.read(index, entry), listed)
  assert.notEqual(entries()[0].token, registered.token)
  counts.push(entries().length)
  assert.deepEqual(counts, [1, 0, 1])

  runtime.dispose(second)
  runtime.settle()
  assert.deepEqual(runtime.read(index, entry), absent)
  assert.deepEqual(runtime.read(index, 'builtIn'), { kind: 'value', value: 'desktop' })
  assert.equal(runtime.snapshot().fibers.find((fiber) => fiber.id === replacement)?.status, 'active')
})
