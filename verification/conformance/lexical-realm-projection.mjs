import assert from 'node:assert/strict'
import { mapStructuralWord } from './catalog-physical-names.mjs'

const byFirst = ([left], [right]) => left - right
const isPrivate = (priority) => priority == null

/** Reindex a fixed physical catalog by lexical ancestry for the upstream Scoped witness. */
export function projectLexicalRealm(runs, { extend = false } = {}) {
  function observedCatalog({ trace }) {
    const declarations = new Map()
    const admitted = new Set()
    let started = false
    for (const event of trace) {
      if (event.kind === 'root') started = true
      if (event.kind === 'realm-admit') {
        assert.ok(
          extend || !started,
          'This endpoint comparison requires a fixed catalog before installing roots.',
        )
        for (const root of event.roots) admitted.add(root)
      }
      if (event.kind === 'declare') declarations.set(event.component, event)
    }
    return { declarations, admitted }
  }
  const [catalog, ...others] = runs.map(observedCatalog)
  for (const other of others) {
    assert.deepEqual(other, catalog, 'The executions must share one physical catalog.')
  }
  const { declarations, admitted } = catalog
  const rootIds = new Set(admitted)
  for (const { trace } of runs) {
    for (const event of trace) if (event.kind === 'root') rootIds.add(event.component)
  }
  let maxName = -1
  for (const { dependencies, provisions, resources } of declarations.values()) {
    for (const [name] of [...dependencies, ...provisions]) maxName = Math.max(maxName, name)
    for (const name of resources) maxName = Math.max(maxName, name)
  }
  for (const { trace } of runs) {
    for (const event of trace) {
      if (event.kind === 'lane') maxName = Math.max(maxName, event.lane)
      else if ('service' in event) maxName = Math.max(maxName, event.service)
    }
  }
  const privateNames = new Map()
  const vacantNames = new Map()
  for (const [source, row] of [...declarations].sort(byFirst)) {
    const names = new Map()
    const missing = new Map()
    for (const [name, priority] of row.provisions) {
      if (isPrivate(priority)) names.set(name, ++maxName)
    }
    for (const [name, local, optional] of row.dependencies) {
      if (local && optional) missing.set(name, ++maxName)
    }
    privateNames.set(source, names)
    vacantNames.set(source, missing)
  }

  const contexts = new Map()
  const roots = new Map()
  function context(component, environment, ancestors) {
    assert.ok(!ancestors.has(component), 'A lexical path cannot revisit one admitted placement.')
    const key = JSON.stringify([component, [...environment].sort(byFirst)])
    const present = contexts.get(key)
    if (present) return present
    const declaration = declarations.get(component)
    assert.ok(declaration, 'A contextual row must come from an observed placement declaration.')
    const owned = privateNames.get(component)
    const local = new Map()
    for (const [name, scoped, optional] of declaration.dependencies) {
      if (!scoped) continue
      const resolved = environment.get(name)
      assert.ok(resolved !== undefined || optional, 'A required lexical dependency needs an ancestor.')
      local.set(name, resolved ?? vacantNames.get(component).get(name))
    }
    const clone = { id: contexts.size, declaration, owned, local, children: new Map() }
    contexts.set(key, clone)
    const path = new Set(ancestors).add(component)
    const visible = new Map([...environment, ...owned])
    for (const child of declaration.children) clone.children.set(child, context(child, visible, path))
    return clone
  }
  for (const root of [...rootIds].sort((a, b) => a - b))
    roots.set(root, context(root, new Map(), new Set()))

  const rows = [...contexts.values()].map(({ id, declaration, owned, local, children }) => ({
    ...declaration,
    component: id,
    dependencies: declaration.dependencies.map(([name, scoped, optional]) => [
      local.get(name) ?? name,
      scoped,
      optional,
    ]),
    provisions: declaration.provisions.map(([name, priority]) => [owned.get(name) ?? name, priority]),
    children: [...children.values()].map(({ id }) => id),
    projectionGrants: undefined,
    published: undefined,
  }))

  function contextualWords(physicalWords) {
    if (!physicalWords) return
    return new Map(
      [...contexts.values()].map(({ id, declaration, owned, children }) => {
        const word = physicalWords.get(declaration.component)
        assert.ok(word, 'The sealed source supplies every contextual body.')
        return [
          id,
          {
            body: mapStructuralWord(
              word.body,
              (name) => owned.get(name) ?? name,
              (target) => {
                const child = children.get(target)
                assert.ok(child, 'A sealed spawn needs its declared contextual target.')
                return child.id
              },
            ),
            fails: word.fails,
            observed: word.observed,
          },
        ]
      }),
    )
  }

  function rewrite({
    trace,
    settled,
    physicalWords,
    beforeExtension,
    staleOptionalCut,
    repairedOptionalCut = settled,
  }) {
    assert.ok(Number.isInteger(settled) && settled >= 0 && settled <= trace.length)
    if (beforeExtension !== undefined) {
      assert.ok(
        extend &&
          Number.isInteger(beforeExtension) &&
          beforeExtension >= 0 &&
          beforeExtension < settled,
      )
    }
    if (staleOptionalCut !== undefined) {
      assert.ok(
        extend &&
          Number.isInteger(staleOptionalCut) &&
          staleOptionalCut > beforeExtension &&
          Number.isInteger(repairedOptionalCut) &&
          staleOptionalCut < repairedOptionalCut &&
          repairedOptionalCut <= settled &&
          trace[staleOptionalCut - 1]?.kind === 'publish',
        'The stale capture cut follows a recorded publication.',
      )
    }
    const instances = new Map()
    const episodes = new Map()
    const events = [...rows]
    let endpoint = rows.length
    let oldPrefix
    let staleOptionalEndpoint
    let repairedOptionalEndpoint
    const provision = (name, generation) => {
      const owner = episodes.get(generation)
      assert.ok(owner, 'An observed binding must have a begun physical owner.')
      return owner.owned.get(name) ?? name
    }
    for (const [index, event] of trace.entries()) {
      if (index === settled) endpoint = events.length
      if (index === beforeExtension) oldPrefix = events.length
      if (index === staleOptionalCut) staleOptionalEndpoint = events.length
      if (index === repairedOptionalCut) repairedOptionalEndpoint = events.length
      switch (event.kind) {
        case 'declare':
          break
        case 'root': {
          const clone = roots.get(event.component)
          instances.set(event.instance, clone)
          events.push({ ...event, component: clone.id })
          break
        }
        case 'spawn': {
          const clone = episodes.get(event.generation)?.children.get(event.component)
          assert.ok(clone, 'Spawn must use its parent context.')
          instances.set(event.instance, clone)
          events.push({ ...event, component: clone.id })
          break
        }
        case 'begin': {
          const clone = instances.get(event.instance)
          assert.ok(clone, 'Begin must use the instance context.')
          episodes.set(event.generation, clone)
          const view = event.view.map(([name, provider]) => {
            const resolved = provision(name, provider)
            assert.equal(
              resolved,
              clone.local.get(name) ?? name,
              'Capture must address the nearest lexical provision.',
            )
            return [resolved, provider]
          })
          events.push({ ...event, view })
          break
        }
        case 'provide':
        case 'startup-provide':
        case 'provider-call':
          events.push({ ...event, service: provision(event.service, event.generation) })
          break
        case 'own':
          events.push(
            event.binding
              ? { ...event, binding: [provision(...event.binding), event.binding[1]] }
              : event,
          )
          break
        case 'route':
          events.push(
            event.generation == null
              ? event
              : { ...event, service: provision(event.service, event.generation) },
          )
          break
        default:
          events.push(event)
      }
    }
    const sourceWords = contextualWords(physicalWords)
    const projected = {
      trace: events,
      settled: settled === trace.length ? events.length : endpoint,
      sourceWords,
    }
    if (oldPrefix === undefined) return projected
    const old = new Set()
    function include(clone) {
      if (old.has(clone.id)) return
      old.add(clone.id)
      for (const child of clone.children.values()) include(child)
    }
    const observedRows = new Set()
    for (const event of trace.slice(0, beforeExtension)) {
      if (event.kind === 'realm-admit') for (const root of event.roots) include(roots.get(root))
      if (event.kind === 'root') include(roots.get(event.component))
      if (event.kind === 'declare') observedRows.add(event.component)
    }
    for (const { id, declaration } of contexts.values()) {
      if (old.has(id)) {
        assert.ok(
          observedRows.has(declaration.component),
          'Every old contextual row was already declared.',
        )
      }
    }
    assert.ok(
      old.size > 0 && old.size < rows.length,
      'The late admission must add a new contextual row.',
    )
    return {
      ...projected,
      oldComponents: old,
      ...(staleOptionalCut === undefined
        ? {}
        : {
            staleOptionalEndpoint,
            repairedOptionalEndpoint:
              repairedOptionalCut === trace.length ? events.length : repairedOptionalEndpoint,
          }),
      oldTrace: events
        .slice(0, oldPrefix)
        .filter((event) => event.kind !== 'declare' || old.has(event.component)),
    }
  }

  return runs.map(rewrite)
}

/** Supply a candidate rank for Rocq to check against all reindexed provisions and children. */
export function lexicalRank(trace) {
  const rows = trace.filter(({ kind }) => kind === 'declare')
  const successors = new Map(rows.map(({ component, children }) => [component, new Set(children)]))
  const consumers = new Map()
  for (const { component, dependencies } of rows) {
    for (const [name] of dependencies) {
      let current = consumers.get(name)
      if (!current) consumers.set(name, (current = new Set()))
      current.add(component)
    }
  }
  for (const { component, provisions } of rows) {
    const next = successors.get(component)
    for (const [name] of provisions)
      for (const consumer of consumers.get(name) ?? []) next.add(consumer)
  }
  const incoming = new Map(rows.map(({ component }) => [component, 0]))
  for (const next of successors.values())
    for (const target of next) incoming.set(target, incoming.get(target) + 1)
  const ordered = [...incoming].flatMap(([component, count]) => (count === 0 ? [component] : []))
  const rank = new Map(rows.map(({ component }) => [component, 0]))
  for (const component of ordered) {
    for (const target of successors.get(component)) {
      rank.set(target, Math.max(rank.get(target), rank.get(component) + 1))
      const count = incoming.get(target) - 1
      incoming.set(target, count)
      if (!count) ordered.push(target)
    }
  }
  assert.equal(ordered.length, rows.length, 'The reindexed rows must have a feasible witness order.')
  return [...rank].map(([component, height]) => `${component}:${height}`).join(',')
}
