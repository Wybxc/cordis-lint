import assert from 'node:assert/strict'
import { DatabaseSync } from 'node:sqlite'
import { wireChronological } from './chronological-managed.mjs'

const route = '/documents'
const searchTerm = 'lifecycle'
const documents = ['scoped lifecycle', 'reversible effects']
const parentName = 'document workspace'
const childName = 'document search page'

function openDatabase(prepare) {
  const db = new DatabaseSync(':memory:')
  try {
    prepare(db)
    return db
  } catch (error) {
    db.close()
    throw error
  }
}

function instanceByName(runtime, name) {
  const found = runtime.inspect().instances.find(({ component }) => component === name)
  assert.ok(found, `Missing runtime instance ${name}.`)
  return found
}

export async function runChildCaptureCausalityEvidence(api, mode) {
  const {
    callback,
    createLifecycleRuntime,
    defineComponent,
    defineRealm,
    defineService,
    local,
    operation,
    published,
    select,
  } = api
  assert.ok(mode === 'host' || mode === 'notification')
  const Routes = defineService('document routes', { get: callback() })
  const Workspace = defineService('private document database', { find: operation() })
  const Index = defineService('SQLite search index', { schema: published() })
  const LegacyIndex = select(Index, { startup: ['schema'] })
  const Rotate = defineService('index rotation notification', {})
  const Router = defineComponent({ name: 'document router', exports: [Routes] }, (ctx) =>
    ctx.provide(Routes),
  )
  const indexConnections = []
  const workspaces = []
  const released = []
  const IndexOwner = defineComponent({ name: 'legacy SQLite index', exports: [Index] }, (ctx) => {
    const db = ctx.acquire({
      acquire() {
        const db = openDatabase((opened) => opened.exec('PRAGMA user_version = 1'))
        indexConnections.push(db)
        return db
      },
      release(db) {
        db.close()
        released.push('index')
      },
    })
    ctx.provide(Index, { schema: db.prepare('PRAGMA user_version').get().user_version })
  })
  const schemaMismatch = new Error('The page requires index schema 2.')
  const schemaReads = []
  const Child = defineComponent(
    { name: childName, requires: [Routes], optional: [local(Workspace), LegacyIndex] },
    (ctx) => {
      const indexed = ctx.has(LegacyIndex)
      ctx.use(Routes).get(route, (query, scope) => scope.use(Workspace).find(query))
      if (indexed) {
        ctx.start((startup) => {
          const { schema } = startup.read(LegacyIndex)
          schemaReads.push(schema)
          if (schema !== 2) throw schemaMismatch
        })
      }
    },
  )
  const Parent = defineComponent(
    {
      name: parentName,
      requires: [Routes],
      optional: [LegacyIndex],
      provides: [Workspace],
      children: [Child],
    },
    (ctx) => {
      const epoch = workspaces.length + 1
      const db = ctx.acquire({
        acquire() {
          const db = openDatabase((opened) => {
            opened.exec('CREATE TABLE documents (title TEXT NOT NULL)')
            const insert = opened.prepare('INSERT INTO documents VALUES (?)')
            for (const title of documents) insert.run(title)
          })
          workspaces.push(db)
          return db
        },
        release(db) {
          db.close()
          released.push(epoch)
        },
      })
      const matches = db.prepare('SELECT title FROM documents WHERE instr(title, ?) ORDER BY title')
      ctx.provide(Workspace, {
        find: (term) => ({ epoch, matches: matches.all(term).map(({ title }) => title) }),
      })
      ctx.spawn(Child, undefined)
    },
  )
  const Rotation = defineComponent({ name: 'index rotation', exports: [Rotate] }, (ctx) =>
    ctx.provide(Rotate),
  )
  let index
  let duringNotification
  let notifyRetirement = false
  const Notification = defineComponent(
    { name: 'index rotation subscriber', optional: [Rotate] },
    (ctx) => {
      ctx.acquire({
        acquire() {
          function retire() {
            if (!notifyRetirement) return
            notifyRetirement = false
            runtime.requestDispose(index)
            duringNotification = {
              parent: instanceByName(runtime, parentName),
              child: instanceByName(runtime, childName),
            }
          }
          ctx.signal.addEventListener('abort', retire, { once: true })
          return retire
        },
        release(retire) {
          ctx.signal.removeEventListener('abort', retire)
        },
      })
    },
  )

  const realm = defineRealm('document search')
  const runtime = createLifecycleRuntime({
    roots: [Router, IndexOwner, Parent, Notification, Rotation].map((component) => ({
      component,
      realm,
    })),
    traceChronological: true,
  })
  const live = []
  function install(component) {
    const handle = runtime.install(component, undefined, { realm })
    live.push(handle)
    return handle
  }
  const endpoint = runtime.bind(Routes, { realm })
  let before
  let rebuilt
  let response
  try {
    install(Router)
    index = install(IndexOwner)
    install(Parent)
    install(Notification)
    await runtime.settle()
    before = {
      index: instanceByName(runtime, 'legacy SQLite index'),
      parent: instanceByName(runtime, parentName),
      child: instanceByName(runtime, childName),
    }
    assert.equal(before.index.phase, 'active')
    assert.equal(before.parent.phase, 'active')
    assert.equal(before.child.phase, 'failed')
    assert.equal(before.child.failure, schemaMismatch)
    assert.deepEqual(schemaReads, [1])
    assert.deepEqual(await endpoint.get(route, searchTerm), { kind: 'absent' })

    if (mode === 'host') runtime.requestDispose(index)
    else notifyRetirement = true
    install(Rotation)
    await runtime.drainRetired()
    rebuilt = { parent: instanceByName(runtime, parentName), child: instanceByName(runtime, childName) }
    assert.equal(rebuilt.parent.phase, 'active')
    assert.equal(rebuilt.child.phase, 'active')
    assert.equal(rebuilt.parent.instance, before.parent.instance)
    assert.notEqual(rebuilt.parent.generation, before.parent.generation)
    assert.notEqual(rebuilt.child.instance, before.child.instance)
    assert.deepEqual(rebuilt.child.scope, before.child.scope)
    assert.deepEqual(schemaReads, [1])
    response = await endpoint.get(route, searchTerm)
    assert.deepEqual(response, { kind: 'value', value: { epoch: 2, matches: ['scoped lifecycle'] } })
  } finally {
    notifyRetirement = false
    for (const handle of live.reverse()) await runtime.dispose(handle)
  }

  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  assert.deepEqual([...released].sort(), [1, 2, 'index'])
  for (const connection of [...indexConnections, ...workspaces]) {
    assert.throws(() => connection.prepare('SELECT 1'))
  }
  if (mode === 'notification') {
    assert.equal(duringNotification.parent.phase, 'active')
    assert.equal(duringNotification.parent.generation, before.parent.generation)
    assert.equal(duringNotification.child.instance, before.child.instance)
    assert.equal(duringNotification.child.phase, 'failed')
  }

  const trace = runtime.takeChronologicalTrace()
  const events = trace.flatMap((receipt) => (receipt.kind === 'lifecycle' ? [receipt.event] : []))
  const oldBegins = events.filter(
    ({ kind, instance }) => kind === 'begin' && instance === before.child.instance,
  )
  const oldParent = events.find(
    ({ kind, generation }) => kind === 'begin' && generation === before.parent.generation,
  )
  const replacement = events.find(
    ({ kind, generation }) => kind === 'begin' && generation === rebuilt.child.generation,
  )
  const owner = events.find(
    ({ kind, instance }) => kind === 'spawn' && instance === before.child.instance,
  )
  assert.equal(owner.generation, oldParent.generation)
  const row = events.find(({ kind, component }) => kind === 'declare' && component === owner.component)
  const optionalIndex = row.dependencies.find(([, local, optional]) => !local && optional)
  const optionalWorkspace = row.dependencies.find(([, local, optional]) => local && optional)
  assert.ok(optionalIndex)
  assert.ok(optionalWorkspace)
  const rejected = oldBegins[0]
  const [indexLane] = optionalIndex
  const [workspaceLane] = optionalWorkspace
  const [routes] = rejected.view
  assert.deepEqual(rejected.view, [
    routes,
    [workspaceLane, oldParent.generation],
    [indexLane, before.index.generation],
  ])
  assert.deepEqual(replacement.view, [routes, [workspaceLane, rebuilt.parent.generation]])
  const fault = events.find(
    ({ kind, generation }) => kind === 'fault' && generation === rejected.generation,
  )
  assert.ok(fault)
  const indexClose = events.find(
    ({ kind, generation }) => kind === 'close' && generation === before.index.generation,
  )
  const parentClose = events.find(
    ({ kind, generation }) => kind === 'close' && generation === oldParent.generation,
  )
  assert.ok(events.indexOf(fault) < events.indexOf(indexClose))
  assert.ok(events.indexOf(indexClose) < events.indexOf(parentClose))
  assert.ok(events.indexOf(parentClose) < events.indexOf(replacement))
  assert.ok(
    events.every(({ kind, instance }) => kind !== 'request' || instance !== before.child.instance),
  )

  if (mode === 'notification') {
    assert.equal(oldBegins.length, 2)
    const transient = oldBegins[1]
    assert.deepEqual(transient.view, [routes, [workspaceLane, oldParent.generation]])
    assert.ok(events.indexOf(indexClose) < events.indexOf(transient))
    assert.ok(events.indexOf(transient) < events.indexOf(parentClose))
    assert.deepEqual(parentClose.generations, [oldParent.generation, transient.generation])
    assert.ok(
      events.some(({ kind, generation }) => kind === 'publish' && generation === transient.generation),
    )
  } else {
    assert.equal(oldBegins.length, 1)
    assert.deepEqual(parentClose.generations, [oldParent.generation])
  }

  return { mode, trace, oldBegins, parentClose, indexInstance: before.index.instance }
}

function expectTape(replay, commands, description, terminal = true) {
  const receipts = replay(commands.join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(receipts.length, commands.length)
  for (const [index, receipt] of receipts.slice(0, -1).entries()) {
    assert.equal(
      receipt.accepted,
      true,
      `${description} step ${index + 1} rejected ${commands[index]}.`,
    )
  }
  assert.equal(receipts.at(-1).accepted, terminal, description)
}

export function verifyChildCaptureCausalityEvidence(replay, host, notification) {
  for (const { mode, trace } of [host, notification]) {
    expectTape(replay, [...trace.map(wireChronological), 'joint-complete'], mode + ' retirement')
  }

  const { trace, oldBegins, indexInstance } = notification
  const [rejected, retry] = oldBegins
  const withdrawal = trace.findIndex(
    ({ kind, event }) =>
      kind === 'lifecycle' &&
      event.kind === 'request' &&
      event.action === 'dispose' &&
      event.instance === indexInstance,
  )
  const begin = trace.findIndex(({ kind, event }) => kind === 'lifecycle' && event === retry)
  assert.ok(0 < withdrawal && withdrawal < begin)
  expectTape(
    replay,
    [...trace.slice(0, withdrawal).map(wireChronological), wireChronological(trace[begin])],
    'The same child cannot start with the new view before inherited provider withdrawal',
    false,
  )
  expectTape(
    replay,
    [
      ...trace.slice(0, begin).map(wireChronological),
      wireChronological({ kind: 'lifecycle', event: { ...retry, view: rejected.view } }),
    ],
    'The same child cannot retain the withdrawn provider in its retry view',
    false,
  )
  console.log(
    `Rocq child-capture evidence: ${host.oldBegins.length} original child Begin in host retirement, ${oldBegins.length} under one unchanged parent in notification retirement, 2 causal probes refused.`,
  )
}
