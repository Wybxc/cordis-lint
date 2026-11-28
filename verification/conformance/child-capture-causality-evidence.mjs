import assert from 'node:assert/strict'
import { DatabaseSync } from 'node:sqlite'
import { wireChronological } from './chronological-managed.mjs'

const route = '/documents'
const searchTerm = 'lifecycle'
const documents = ['scoped lifecycle', 'reversible effects']
const ancestorName = 'tenant archive root'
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

export async function runChildCaptureCausalityEvidence(api, mode, { deepAncestry = false } = {}) {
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
  const Archive = defineService('private ancestor archive', { find: operation() })
  const Index = defineService('SQLite search index', { schema: published() })
  const LegacyIndex = select(Index, { startup: ['schema'] })
  const Rotate = defineService('index rotation notification', {})
  const Router = defineComponent({ name: 'document router', exports: [Routes] }, (ctx) =>
    ctx.provide(Routes),
  )
  const indexConnections = []
  const workspaces = []
  const epochs = { archive: 0, workspace: 0 }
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
    {
      name: childName,
      requires: [Routes],
      optional: [local(Workspace), ...(deepAncestry ? [local(Archive)] : []), LegacyIndex],
    },
    (ctx) => {
      const indexed = ctx.has(LegacyIndex)
      ctx.use(Routes).get(route, (query, scope) => {
        const workspace = scope.use(Workspace).find(query)
        if (!deepAncestry) return workspace
        return { workspace, archive: scope.use(Archive).find(query) }
      })
      if (indexed) {
        ctx.start((startup) => {
          const { schema } = startup.read(LegacyIndex)
          schemaReads.push(schema)
          if (schema !== 2) throw schemaMismatch
        })
      }
    },
  )
  function acquireSearch(ctx, kind, titles) {
    const epoch = ++epochs[kind]
    const db = ctx.acquire({
      acquire() {
        const db = openDatabase((opened) => {
          opened.exec('CREATE TABLE documents (title TEXT NOT NULL)')
          const insert = opened.prepare('INSERT INTO documents VALUES (?)')
          for (const title of titles) insert.run(title)
        })
        workspaces.push(db)
        return db
      },
      release(db) {
        db.close()
        released.push(kind + ':' + epoch)
      },
    })
    const matches = db.prepare('SELECT title FROM documents WHERE instr(title, ?) ORDER BY title')
    return { find: (term) => ({ epoch, matches: matches.all(term).map(({ title }) => title) }) }
  }
  const Parent = defineComponent(
    {
      name: parentName,
      requires: [Routes],
      optional: [LegacyIndex],
      provides: [Workspace],
      children: [Child],
    },
    (ctx) => {
      ctx.provide(Workspace, acquireSearch(ctx, 'workspace', documents))
      ctx.spawn(Child, undefined)
    },
  )
  const Grandparent = defineComponent(
    {
      name: ancestorName,
      requires: [Routes],
      optional: [LegacyIndex],
      provides: [Workspace, Archive],
      children: [Parent],
    },
    (ctx) => {
      const archive = acquireSearch(ctx, 'archive', ['archived lifecycle', 'old receipts'])
      ctx.provide(Workspace, archive)
      ctx.provide(Archive, archive)
      ctx.spawn(Parent, undefined)
    },
  )
  const familyRoot = deepAncestry ? Grandparent : Parent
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
            duringNotification = family()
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
    roots: [Router, IndexOwner, familyRoot, Notification, Rotation].map((component) => ({
      component,
      realm,
    })),
    traceChronological: true,
  })
  function family() {
    return {
      parent: instanceByName(runtime, parentName),
      child: instanceByName(runtime, childName),
      ...(deepAncestry && { ancestor: instanceByName(runtime, ancestorName) }),
    }
  }
  const live = []
  function install(component) {
    const handle = runtime.install(component, undefined, { realm })
    live.push(handle)
    return handle
  }
  const endpoint = runtime.bind(Routes, { realm })
  let before
  let rebuilt
  try {
    install(Router)
    index = install(IndexOwner)
    install(familyRoot)
    install(Notification)
    await runtime.settle()
    before = {
      index: instanceByName(runtime, 'legacy SQLite index'),
      ...family(),
    }
    assert.equal(before.index.phase, 'active')
    if (deepAncestry) assert.equal(before.ancestor.phase, 'active')
    assert.equal(before.parent.phase, 'active')
    assert.equal(before.child.phase, 'failed')
    assert.equal(before.child.failure, schemaMismatch)
    assert.deepEqual(schemaReads, [1])
    assert.deepEqual(await endpoint.get(route, searchTerm), { kind: 'absent' })

    if (mode === 'host') runtime.requestDispose(index)
    else notifyRetirement = true
    install(Rotation)
    await runtime.drainRetired()
    rebuilt = family()
    const previousRoot = before.ancestor ?? before.parent
    const replacementRoot = rebuilt.ancestor ?? rebuilt.parent
    assert.equal(replacementRoot.phase, 'active')
    assert.equal(replacementRoot.instance, previousRoot.instance)
    assert.notEqual(replacementRoot.generation, previousRoot.generation)
    if (deepAncestry) {
      assert.notEqual(rebuilt.parent.instance, before.parent.instance)
      assert.deepEqual(rebuilt.parent.scope, before.parent.scope)
    }
    assert.equal(rebuilt.parent.phase, 'active')
    assert.equal(rebuilt.child.phase, 'active')
    assert.notEqual(rebuilt.parent.generation, before.parent.generation)
    assert.notEqual(rebuilt.child.instance, before.child.instance)
    assert.deepEqual(rebuilt.child.scope, before.child.scope)
    assert.deepEqual(schemaReads, [1])
    const workspace = { epoch: 2, matches: ['scoped lifecycle'] }
    const expected = deepAncestry
      ? { workspace, archive: { epoch: 2, matches: ['archived lifecycle'] } }
      : workspace
    assert.deepEqual(await endpoint.get(route, searchTerm), { kind: 'value', value: expected })
  } finally {
    notifyRetirement = false
    for (const handle of live.reverse()) await runtime.dispose(handle)
  }

  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  const expectedReleases = ['index', 'workspace:1', 'workspace:2']
  if (deepAncestry) expectedReleases.unshift('archive:1', 'archive:2')
  assert.deepEqual([...released].sort(), expectedReleases)
  for (const connection of [...indexConnections, ...workspaces]) {
    assert.throws(() => connection.prepare('SELECT 1'))
  }
  if (mode === 'notification') {
    if (deepAncestry) {
      assert.equal(duringNotification.ancestor.phase, 'active')
      assert.equal(duringNotification.ancestor.generation, before.ancestor.generation)
    }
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
  const privateRequirements = row.dependencies.filter(([, local, optional]) => local && optional)
  assert.ok(optionalIndex)
  assert.equal(privateRequirements.length, deepAncestry ? 2 : 1)
  const rejected = oldBegins[0]
  const [indexLane] = optionalIndex
  const [[workspaceLane], archiveRequirement] = privateRequirements
  const archiveLane = archiveRequirement?.[0]
  const [routes] = rejected.view
  function withPrivateCapture({ parent, ancestor }) {
    const privateBindings = [[workspaceLane, parent.generation]]
    if (deepAncestry) privateBindings.push([archiveLane, ancestor.generation])
    return [routes, ...privateBindings]
  }
  if (deepAncestry) {
    const providedWorkspace = events
      .filter(({ kind, service }) => kind === 'provide' && service === workspaceLane)
      .map(({ generation }) => generation)
    assert.ok(providedWorkspace.includes(before.parent.generation))
    assert.ok(providedWorkspace.includes(before.ancestor.generation))
  }
  assert.deepEqual(rejected.view, [...withPrivateCapture(before), [indexLane, before.index.generation]])
  assert.deepEqual(replacement.view, withPrivateCapture(rebuilt))
  const fault = events.find(
    ({ kind, generation }) => kind === 'fault' && generation === rejected.generation,
  )
  assert.ok(fault)
  const indexClose = events.find(
    ({ kind, generation }) => kind === 'close' && generation === before.index.generation,
  )
  const lineage = deepAncestry
    ? [before.ancestor.generation, oldParent.generation]
    : [oldParent.generation]
  const parentClose = events.find(
    ({ kind, generation }) => kind === 'close' && generation === lineage[0],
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
    assert.deepEqual(transient.view, withPrivateCapture(before))
    assert.ok(events.indexOf(indexClose) < events.indexOf(transient))
    assert.ok(events.indexOf(transient) < events.indexOf(parentClose))
    assert.deepEqual(parentClose.generations, [...lineage, transient.generation])
    assert.ok(
      events.some(({ kind, generation }) => kind === 'publish' && generation === transient.generation),
    )
  } else {
    assert.equal(oldBegins.length, 1)
    assert.deepEqual(parentClose.generations, lineage)
  }

  return {
    mode,
    trace,
    oldBegins,
    parentClose,
    indexInstance: before.index.instance,
    ...(deepAncestry && {
      privateAncestry: {
        workspaceLane,
        archiveLane,
        grandparent: before.ancestor.generation,
        parent: before.parent.generation,
      },
    }),
  }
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

  const { trace, oldBegins, indexInstance, privateAncestry } = notification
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
  if (privateAncestry) {
    const { workspaceLane, archiveLane, grandparent, parent } = privateAncestry
    const substitutions = [
      [workspaceLane, grandparent, 'A live farther Workspace cannot bypass its nearer shadow'],
      [archiveLane, parent, 'The parent cannot supply the private Archive owned by the grandparent'],
    ]
    for (const [lane, reported, description] of substitutions) {
      const view = retry.view.map(([name, provider]) => [name, name === lane ? reported : provider])
      expectTape(
        replay,
        [
          ...trace.slice(0, begin).map(wireChronological),
          wireChronological({ kind: 'lifecycle', event: { ...retry, view } }),
        ],
        description,
        false,
      )
    }
  }
  const scope = privateAncestry ? 'deep child-capture' : 'child-capture'
  const refused = privateAncestry ? 4 : 2
  console.log(
    `Rocq ${scope} evidence: ${host.oldBegins.length} original child Begin in host retirement, ${oldBegins.length} under one unchanged parent in notification retirement, ${refused} causal probes refused.`,
  )
}
