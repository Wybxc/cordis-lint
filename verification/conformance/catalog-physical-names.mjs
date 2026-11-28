import assert from 'node:assert/strict'

export function mapStructuralWord(body, provision, spawn) {
  return body.map((step) => {
    const match = /^(p|s):(\d+)$/.exec(step)
    assert.ok(match, 'Expected a provision or spawn from the sealed source catalog.')
    const [, op, number] = match
    const ordinal = Number(number)
    assert.ok(Number.isSafeInteger(ordinal))
    return `${op}:${op === 'p' ? provision(ordinal) : spawn(ordinal)}`
  })
}

/** Reindex structural observations using exact reference anchors provided by the host fixture. */
export function alignPhysicalCatalogs(runs) {
  function symbols(field) {
    return new Map(
      [...new Set(runs.flatMap(({ anchors }) => Object.values(anchors[field])))]
        .sort()
        .map((label, id) => [label, id]),
    )
  }
  const realms = symbols('realms')
  const components = symbols('components')
  const definitions = symbols('definitions')
  const protocols = symbols('protocols')
  const lanes = symbols('lanes')
  function resolver(anchors, canonical, label) {
    const entries = Object.entries(anchors)
    assert.equal(
      entries.length,
      new Set(Object.values(anchors)).size,
      `Duplicate ${label} identity anchor.`,
    )
    const numbers = new Map(
      entries.map(([original, stable]) => [Number(original), canonical.get(stable)]),
    )
    return (original) => {
      const id = numbers.get(original)
      assert.ok(id !== undefined, `Missing exact ${label} identity anchor for ordinal ${original}.`)
      return id
    }
  }
  const aligned = runs.map((run) => {
    const realm = resolver(run.anchors.realms, realms, 'Realm')
    const component = resolver(run.anchors.components, components, 'placement')
    const definition = resolver(run.anchors.definitions, definitions, 'component definition')
    const protocol = resolver(run.anchors.protocols, protocols, 'logical protocol')
    const lane = resolver(run.anchors.lanes, lanes, 'owned lane')
    const trace = run.trace.map((event) => {
      switch (event.kind) {
        case 'realm-placement':
          return {
            ...event,
            component: component(event.component),
            realm: realm(event.realm),
            definition: definition(event.definition),
          }
        case 'lane':
          return {
            ...event,
            lane: lane(event.lane),
            realm: realm(event.realm),
            protocol: protocol(event.protocol),
          }
        case 'declare':
          return {
            ...event,
            component: component(event.component),
            dependencies: event.dependencies.map(([name, local, optional]) => [
              lane(name),
              local,
              optional,
            ]),
            provisions: event.provisions.map(([name, priority]) => [lane(name), priority]),
            children: event.children.map(component),
            resources: event.resources.map(lane),
            // The joint checker authenticates these against the original trace.
            projectionGrants: undefined,
            published: undefined,
          }
        case 'root':
          return {
            ...event,
            component: component(event.component),
            realm: event.realm === undefined ? undefined : realm(event.realm),
          }
        case 'spawn':
          return { ...event, component: component(event.component) }
        case 'realm-admit':
          return { ...event, roots: event.roots.map(component) }
        case 'begin':
          return { ...event, view: event.view.map(([name, provider]) => [lane(name), provider]) }
        case 'provide':
        case 'startup-provide':
        case 'provider-call':
          return { ...event, service: lane(event.service) }
        case 'own':
          return event.binding
            ? { ...event, binding: [lane(event.binding[0]), event.binding[1]] }
            : event
        case 'route':
          return {
            ...event,
            service: lane(event.service),
            realm: event.realm === undefined ? undefined : realm(event.realm),
          }
        default:
          return event
      }
    })
    const physicalWords = run.sourceRows?.map(({ component: ordinal, body, fails, observed }) => [
      component(ordinal),
      { body: mapStructuralWord(body, lane, component), fails, observed },
    ])
    return { ...run, trace, physicalWords: physicalWords && new Map(physicalWords) }
  })
  function catalog({ trace }) {
    const placements = new Map()
    const lanes = new Map()
    for (const event of trace) {
      if (event.kind === 'realm-placement')
        placements.set(event.component, [event.realm, event.definition])
      if (event.kind === 'lane') lanes.set(event.lane, [event.realm, event.protocol])
    }
    return { placements, lanes }
  }
  const [expected, ...others] = aligned.map(catalog)
  for (const other of others)
    assert.deepEqual(other, expected, 'Aligned lanes and placements agree by exact identity.')
  return aligned
}
