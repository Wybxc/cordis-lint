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

export async function runChildCaptureCausalityEvidence(
  api,
  mode,
  { deepAncestry = false, withStandby = false } = {},
) {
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
  assert.ok(!withStandby || mode === 'notification')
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
  function indexOwner(name, schema, priority) {
    return defineComponent({ name, exports: [{ service: Index, priority }] }, (ctx) => {
      const db = ctx.acquire({
        acquire() {
          const db = openDatabase((opened) => opened.exec(`PRAGMA user_version = ${schema}`))
          indexConnections.push(db)
          return db
        },
        release(db) {
          db.close()
          released.push('index:' + schema)
        },
      })
      ctx.provide(Index, { schema: db.prepare('PRAGMA user_version').get().user_version })
    })
  }
  const IndexOwner = indexOwner('legacy SQLite index', 1, 1)
  const StandbyIndex = indexOwner('standby SQLite index', 2, 0)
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
    roots: [Router, IndexOwner, StandbyIndex, familyRoot, Notification, Rotation].map((component) => ({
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
  let fallback
  try {
    install(Router)
    index = install(IndexOwner)
    if (withStandby) install(StandbyIndex)
    install(familyRoot)
    install(Notification)
    await runtime.settle()
    before = {
      index: instanceByName(runtime, 'legacy SQLite index'),
      ...family(),
    }
    assert.equal(before.index.phase, 'active')
    if (withStandby) {
      fallback = instanceByName(runtime, 'standby SQLite index')
      assert.equal(fallback.phase, 'active')
    }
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
    if (fallback) {
      assert.equal(instanceByName(runtime, 'standby SQLite index').generation, fallback.generation)
    }
    assert.deepEqual(schemaReads, fallback ? [1, 2] : [1])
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
  const expectedReleases = ['index:1', 'workspace:1', 'workspace:2']
  if (fallback) expectedReleases.splice(1, 0, 'index:2')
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
  assert.equal(oldBegins.length, 1)
  const oldParent = events.find(
    ({ kind, generation }) => kind === 'begin' && generation === before.parent.generation,
  )
  const newParent = events.find(
    ({ kind, generation }) => kind === 'begin' && generation === rebuilt.parent.generation,
  )
  const replacement = events.find(
    ({ kind, generation }) => kind === 'begin' && generation === rebuilt.child.generation,
  )
  const owner = events.find(
    ({ kind, instance }) => kind === 'spawn' && instance === before.child.instance,
  )
  assert.equal(owner.generation, oldParent.generation)
  const newOwner = events.find(
    ({ kind, instance }) => kind === 'spawn' && instance === replacement.instance,
  )
  assert.equal(newOwner.generation, newParent.generation)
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
  const oldIndex = [indexLane, before.index.generation]
  assert.deepEqual(oldParent.view, [routes, oldIndex])
  const absentView = withPrivateCapture(before)
  assert.deepEqual(rejected.view, [...absentView, oldIndex])
  const publicReplacement = fallback && [indexLane, fallback.generation]
  assert.deepEqual(replacement.view, [
    ...withPrivateCapture(rebuilt),
    ...(publicReplacement ? [publicReplacement] : []),
  ])
  assert.deepEqual(newParent.view, [routes, ...(publicReplacement ? [publicReplacement] : [])])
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

  assert.deepEqual(parentClose.generations, lineage)
  assert.ok(events.indexOf(parentClose) < events.indexOf(newParent))
  assert.ok(events.indexOf(newParent) < events.indexOf(replacement))

  // At the end of this cut, Index is closed and the old lexical parent is still active.
  const indexCut = trace.findIndex(({ event }) => event === indexClose)
  const indexCutEnd = trace.findIndex(
    ({ kind }, position) => position > indexCut && kind === 'visibility-end',
  )
  const parentCloseAt = trace.findIndex(({ event }) => event === parentClose)
  assert.ok(0 <= indexCut && indexCut < indexCutEnd && indexCutEnd < parentCloseAt)
  const nextBegin = events.slice(events.indexOf(indexClose) + 1).find(({ kind }) => kind === 'begin')
  assert.ok(nextBegin)
  if (fallback) {
    const publishedAt = events.findIndex(
      ({ kind, generation }) => kind === 'publish' && generation === fallback.generation,
    )
    const closedAt = events.findIndex(
      ({ kind, generation }) => kind === 'close' && generation === fallback.generation,
    )
    assert.ok(0 <= publishedAt && publishedAt < events.indexOf(rejected))
    assert.ok(events.indexOf(replacement) < closedAt)
  }

  return {
    mode,
    trace,
    oldBegins,
    parentClose,
    replacement,
    refusal: {
      afterIndexCut: indexCutEnd + 1,
      staleBegin: { ...rejected, generation: nextBegin.generation },
      absentView,
      fallbackView: publicReplacement && [...absentView, publicReplacement],
    },
    ...(deepAncestry && {
      privateAncestry: {
        workspaceLane,
        archiveLane,
        grandparent: before.ancestor.generation,
        parent: before.parent.generation,
        replacementGrandparent: rebuilt.ancestor.generation,
        replacementParent: rebuilt.parent.generation,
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

export function verifyChildCaptureCausalityEvidence(replay, host, notification, standby) {
  for (const [evidence, description] of [
    [host, 'Host retirement'],
    [notification, 'Notification retirement'],
    [standby, 'Notification retirement with a standby Index'],
  ]) {
    expectTape(replay, [...evidence.trace.map(wireChronological), 'joint-complete'], description)
  }

  let refused = 0
  for (const { trace, refusal } of [notification, standby]) {
    const { afterIndexCut, staleBegin, absentView, fallbackView } = refusal
    const prefix = trace.slice(0, afterIndexCut).map(wireChronological)
    const probes = [
      [absentView, 'The old child cannot drop its withdrawn inherited Index'],
      [staleBegin.view, 'The old child cannot retain its withdrawn Index'],
    ]
    if (fallbackView) probes.push([fallbackView, 'The old child cannot adopt the active standby Index'])
    for (const [view, description] of probes) {
      expectTape(
        replay,
        [...prefix, wireChronological({ kind: 'lifecycle', event: { ...staleBegin, view } })],
        description,
        false,
      )
      refused++
    }
  }

  const { trace, replacement, privateAncestry } = standby
  if (privateAncestry) {
    const { workspaceLane, archiveLane, replacementGrandparent, replacementParent } = privateAncestry
    const substitutions = [
      [
        workspaceLane,
        replacementGrandparent,
        'A live farther Workspace cannot bypass its nearer shadow',
      ],
      [
        archiveLane,
        replacementParent,
        'The parent cannot supply the private Archive owned by the grandparent',
      ],
    ]
    const begin = trace.findIndex(({ event }) => event === replacement)
    assert.ok(0 <= begin)
    for (const [lane, reported, description] of substitutions) {
      const view = replacement.view.map(([name, provider]) => [
        name,
        name === lane ? reported : provider,
      ])
      expectTape(
        replay,
        [
          ...trace.slice(0, begin).map(wireChronological),
          wireChronological({ kind: 'lifecycle', event: { ...replacement, view } }),
        ],
        description,
        false,
      )
      refused++
    }
  }
  const scope = privateAncestry ? 'deep child-capture' : 'child-capture'
  console.log(
    `Rocq ${scope} evidence: replacement children start under fresh parents after withdrawal, with an absent or standby Index. ${refused} stale capture or private ancestry probes refused.`,
  )
}
