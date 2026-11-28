import assert from 'node:assert/strict'
import { runLexicalAssemblyPair } from './lexical-assembly-evidence.mjs'

function namedEndpoint(history) {
  const trace = history.trace.slice(0, history.settled)
  const roots = new Map(
    trace.filter((event) => event.kind === 'root').map((event) => [event.instance, event]),
  )
  assert.ok(history.active.every((row) => row.phase === 'active'))
  const rootManifest = history.active
    .filter(({ parent }) => parent === undefined)
    .map(({ instance, scope, component }) => {
      const root = roots.get(instance)
      assert.ok(root)
      const name = history.anchors.components[root.component]
      assert.equal(name, component)
      assert.equal(history.anchors.realms[root.realm], 'workspace')
      assert.deepEqual(scope, [['root', root.root]])
      return [root.root, name]
    })
    .sort(([left], [right]) => left - right)
  const catalog = trace.flatMap((event) =>
    event.kind === 'realm-admit'
      ? event.roots.map((component) => {
          const name = history.anchors.components[component]
          assert.ok(name)
          return name
        })
      : [],
  )
  const lexicalInstances = history.active
    .map(({ component, scope }) => [JSON.stringify(scope), component])
    .sort()
  return { ...history, rootManifest, catalog, lexicalInstances }
}

async function runCatalog(optionalIndex) {
  const pair = await runLexicalAssemblyPair({ changingCatalog: true, optionalIndex })
  const dynamic = namedEndpoint(pair.dynamic)
  const staticAssembly = namedEndpoint(pair.staticAssembly)

  const before = dynamic.trace.slice(0, dynamic.beforeExtension)
  const held = new Set()
  for (const event of before) {
    if (event.kind === 'call') held.add(event.call)
    else if (event.kind === 'ack') held.delete(event.call)
  }
  assert.equal(held.size, 1, 'the old Alpha call is still admitted when the catalog changes')
  const [oldCall] = held
  const ordinal = namedOrdinal(dynamic.anchors.components, 'replacement alpha workspace')
  const admission = dynamic.trace.findIndex(
    (event, index) =>
      index >= dynamic.beforeExtension &&
      index < dynamic.afterExtension &&
      event.kind === 'realm-admit' &&
      event.roots.includes(ordinal),
  )
  assert.ok(admission >= 0)
  const introducedRoots = optionalIndex
    ? [ordinal, namedOrdinal(dynamic.anchors.components, 'search provider')]
    : [ordinal]
  assert.deepEqual(dynamic.trace[admission].roots, introducedRoots)
  assert.ok(
    introducedRoots.every(
      (candidate) => !before.some((event) => event.kind === 'declare' && event.component === candidate),
    ),
  )
  const retirementAck = dynamic.trace.findIndex(
    (event) => event.kind === 'ack' && event.call === oldCall,
  )
  const mount = dynamic.trace.findIndex((event) => event.kind === 'root' && event.component === ordinal)
  assert.ok(admission < retirementAck && retirementAck < mount)

  for (const category of ['realms', 'lanes', 'protocols', 'components', 'definitions']) {
    assert.deepEqual(
      Object.values(dynamic.anchors[category]).sort(),
      Object.values(staticAssembly.anchors[category]).sort(),
    )
  }
  assert.notDeepEqual(dynamic.anchors.components, staticAssembly.anchors.components)
  assert.notDeepEqual(dynamic.anchors.definitions, staticAssembly.anchors.definitions)
  assert.deepEqual(dynamic.catalog.toSorted(), staticAssembly.catalog.toSorted())
  assert.deepEqual(dynamic.rootManifest, [
    [3, 'router'],
    [21, 'replacement alpha workspace'],
    [22, 'beta workspace'],
    ...(optionalIndex
      ? [
          [31, 'index view'],
          [32, 'search provider'],
        ]
      : []),
  ])
  assert.deepEqual(dynamic.rootManifest, staticAssembly.rootManifest)
  assert.deepEqual(dynamic.lexicalInstances, staticAssembly.lexicalInstances)
  return { ...pair, dynamic: { ...dynamic, admission }, staticAssembly }
}

function namedOrdinal(table, name) {
  const row = Object.entries(table).find(([, value]) => value === name)
  assert.ok(row, name)
  return Number(row[0])
}

function activeIndex(rows) {
  function row(name) {
    const entry = rows.find(({ component }) => component === name)
    assert.ok(entry && entry.phase === 'active', name)
    return entry
  }
  const parent = row('index view')
  const child = row('index view reader')
  assert.equal(child.parent, parent.instance)
  assert.deepEqual(child.scope, [['spawn', 0], ...parent.scope])
  return { parent, child }
}

function indexCaptures(history, instances, present) {
  const { parent, child } = activeIndex(instances)
  const router = instances.find(({ component }) => component === 'router')
  const source = instances.find(({ component }) => component === 'search provider')
  assert.ok(router)
  assert.equal(Boolean(source), present)
  const lane = (name) => namedOrdinal(history.anchors.lanes, name)
  const routes = [lane('routes'), router.generation]
  const fallback = [lane('fallback'), parent.generation]
  const search = present ? [[lane('search'), source.generation]] : []
  function getBegin(row, view) {
    const event = history.trace.find(
      (event) => event.kind === 'begin' && event.generation === row.generation,
    )
    assert.ok(event)
    assert.equal(event.instance, row.instance)
    assert.deepEqual(event.view, view)
    return event
  }
  return {
    parent: getBegin(parent, [routes, ...search]),
    child: getBegin(child, [routes, fallback, ...search]),
    search: search[0],
  }
}

export function runCatalogAssemblyEvidence() {
  return runCatalog(false)
}

export async function runOptionalCatalogAssemblyEvidence() {
  const pair = await runCatalog(true)
  const { dynamic, staticAssembly } = pair
  const { trace, optionalChange } = dynamic
  const absent = indexCaptures(dynamic, optionalChange.original, false)
  const present = indexCaptures(dynamic, optionalChange.active, true)
  const assembled = indexCaptures(staticAssembly, staticAssembly.active, true)
  const [searchLane, provider] = present.search
  assert.equal(absent.parent.instance, present.parent.instance)
  assert.notEqual(absent.parent.generation, present.parent.generation)
  assert.notEqual(absent.child.instance, present.child.instance)

  const publication = trace.findIndex(
    (event) => event.kind === 'publish' && event.generation === provider,
  )
  const close = trace.findIndex(
    (event) => event.kind === 'close' && event.generation === absent.parent.generation,
  )
  assert.ok(dynamic.admission < optionalChange.before && optionalChange.before < publication)
  assert.equal(close, publication + 1)
  assert.deepEqual(trace[close].generations, [absent.parent.generation, absent.child.generation])
  const staleOptionalCut = publication + 1

  const held = trace
    .slice(0, optionalChange.before)
    .findLast((event) => event.kind === 'call' && event.owner === absent.child.generation)
  assert.ok(held)
  assert.deepEqual(
    new Set(held.pins),
    new Set([absent.child.generation, ...absent.child.view.map(([, generation]) => generation)]),
  )
  assert.ok(!held.pins.includes(provider))
  const ack = trace.findIndex((event) => event.kind === 'ack' && event.call === held.call)
  assert.ok(optionalChange.draining <= ack && ack < trace.indexOf(present.parent))
  assert.ok(trace.indexOf(present.child) < optionalChange.repaired)

  const staleRoots = trace
    .slice(staleOptionalCut, optionalChange.repaired)
    .filter((event) => ['root', 'request', 'realm-admit'].includes(event.kind))
  assert.deepEqual(staleRoots, [])
  const probes = [present.parent, present.child].map((event) => ({
    index: trace.indexOf(event),
    event: { ...event, view: event.view.filter(([lane]) => lane !== searchLane) },
    reason: 'omit the current optional Search provider from the captured view',
  }))
  assert.ok(probes.every(({ index }) => index > close && index < optionalChange.repaired))
  return {
    ...pair,
    dynamic: {
      ...dynamic,
      staleOptionalCut,
      repairedOptionalCut: optionalChange.repaired,
      optionalCaptures: { absent, present },
      probes,
    },
    staticAssembly: { ...staticAssembly, optionalCaptures: { present: assembled } },
  }
}
