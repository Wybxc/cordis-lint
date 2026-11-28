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

export async function runCatalogAssemblyEvidence() {
  const pair = await runLexicalAssemblyPair({ changingCatalog: true })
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
  const late = Object.entries(dynamic.anchors.components).find(
    ([, name]) => name === 'replacement alpha workspace',
  )
  assert.ok(late)
  const ordinal = Number(late[0])
  const admission = dynamic.trace.findIndex(
    (event, index) =>
      index >= dynamic.beforeExtension &&
      index < dynamic.afterExtension &&
      event.kind === 'realm-admit' &&
      event.roots.includes(ordinal),
  )
  assert.ok(admission >= 0)
  assert.deepEqual(dynamic.trace[admission].roots, [ordinal])
  assert.ok(!before.some((event) => event.kind === 'declare' && event.component === ordinal))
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
  ])
  assert.deepEqual(dynamic.rootManifest, staticAssembly.rootManifest)
  assert.deepEqual(dynamic.lexicalInstances, staticAssembly.lexicalInstances)
  return { ...pair, dynamic: { ...dynamic, admission }, staticAssembly }
}
