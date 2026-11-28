import assert from 'node:assert/strict'

const inert = new Set([
  'realm',
  'lane',
  'realm-placement',
  'realm-admit',
  'declare',
  'effect',
  'request',
  'clean',
  'finish',
  'remove',
])

/** Matches the observed physical catalog and every structural attempt to the sealed source rows. */
export function observeSourceCatalog(assembly, runtime, trace, anchor, sourceSite) {
  const definitions = trace.filter(({ kind }) => kind === 'declare')
  assert.equal(definitions.length, assembly.rows.length, 'Expected the full declared final catalog.')
  const declarations = new Map(definitions.map((row) => [row.component, row]))
  assert.equal(definitions.length, declarations.size)
  const lookup = (probe) => {
    const id = runtime.lifecycleTraceIdentity(probe)
    assert.ok(Number.isSafeInteger(id), 'The exact source identity was not issued by this runtime.')
    return id
  }
  const reference = (site) => {
    const value = anchor.get(sourceSite(site))
    assert.ok(value, 'Expected an actual module reference from the sealed export site.')
    return value
  }
  const variants = new Map()
  const labels = new Map()
  const anchors = {
    realms: Object.create(null),
    components: Object.create(null),
    definitions: Object.create(null),
    protocols: Object.create(null),
    lanes: Object.create(null),
  }
  const realmEvents = trace.filter(({ kind }) => kind === 'realm')
  assert.equal(realmEvents.length, 1, 'Expected the same single physical Realm as the source.')
  assert.deepEqual(realmEvents[0].imports, [], 'This profile requires no Realm imports.')
  const [sourceRealm] = assembly.realms
  const realm = reference(sourceRealm.reference)
  const realmId = lookup({ kind: 'realm', realm })
  assert.equal(realmEvents[0].realm, realmId)
  anchors.realms[realmId] = sourceRealm.reference.id
  const placements = trace.filter(({ kind }) => kind === 'realm-placement')
  assert.equal(placements.length, definitions.length)
  const physicalLanes = trace.filter(({ kind }) => kind === 'lane')
  const lane = (ref) => {
    const id = lookup({ kind: 'lane', realm, service: reference(ref) })
    const physical = physicalLanes.find((event) => event.lane === id)
    assert.ok(physical && physical.realm === realmId)
    anchors.lanes[id] = ref.id
    anchors.protocols[physical.protocol] = ref.id
    return id
  }
  const componentId = (ref) => lookup({ kind: 'placement', realm, component: reference(ref) })
  for (const row of assembly.rows) {
    const component = componentId(row.component)
    const declaration = declarations.get(component)
    assert.ok(
      declaration && !variants.has(component),
      'Each source row must have one exact runtime placement.',
    )
    assert.equal(reference(row.realm), realm)
    const placement = placements.find((candidate) => candidate.component === component)
    assert.ok(placement && placement.realm === realmId)
    anchors.components[component] = row.component.id
    anchors.definitions[placement.definition] = row.component.id
    assert.equal(declaration.budget, row.budget)
    assert.deepEqual(
      declaration.dependencies,
      row.requirements.map(({ service, local, optional }) => [lane(service), local, optional]),
    )
    assert.deepEqual(
      declaration.provisions,
      row.provisions.map(({ service, priority }) => [lane(service), priority]),
    )
    assert.deepEqual(declaration.children, row.declaredChildren.map(componentId))
    assert.deepEqual(declaration.resources, [])
    assert.equal(declaration.projectionGrants, undefined)
    assert.equal(declaration.published, undefined)
    const body = row.word.map((step) =>
      step.op === 'spawn' ? `s:${componentId(step.component)}` : `p:${lane(step.service)}`,
    )
    variants.set(component, { declaration, body, fails: false, source: row.component.id })
    labels.set(row.component.id, component)
  }
  assert.equal(
    physicalLanes.length,
    Object.keys(anchors.lanes).length,
    'Unexpected physical lane in the source profile.',
  )
  const admitted = new Set(
    trace.filter(({ kind }) => kind === 'realm-admit').flatMap(({ roots }) => roots),
  )
  assert.deepEqual(admitted, new Set(assembly.roots.map(({ id }) => labels.get(id))))

  const instances = new Map()
  const current = new Map()
  const begun = new Set()
  function step(generation, operation) {
    const attempt = current.get(generation)
    assert.ok(attempt, 'An observed structural operation needs a begun source row.')
    assert.equal(
      operation,
      attempt.body[attempt.offset++],
      'Observed operation differs from the sealed source word.',
    )
  }
  for (const event of trace) {
    if (inert.has(event.kind)) continue
    switch (event.kind) {
      case 'root':
        assert.ok(admitted.has(event.component) && event.realm === realmId)
        instances.set(event.instance, event.component)
        break
      case 'spawn':
        step(event.generation, `s:${event.component}`)
        instances.set(event.instance, event.component)
        break
      case 'begin': {
        const component = instances.get(event.instance)
        assert.ok(variants.has(component) && !current.has(event.generation))
        current.set(event.generation, { body: variants.get(component).body, offset: 0 })
        begun.add(component)
        break
      }
      case 'provide':
        assert.equal(event.asynchronous, false)
        step(event.generation, `p:${event.service}`)
        break
      case 'effect-end':
        assert.equal(event.successful, true, 'This profile requires normally returning effects.')
        break
      case 'publish': {
        const attempt = current.get(event.generation)
        assert.ok(attempt)
        assert.equal(
          attempt.offset,
          attempt.body.length,
          'A publication must complete its source word.',
        )
        current.delete(event.generation)
        break
      }
      case 'close':
        for (const generation of event.generations) current.delete(generation)
        break
      default:
        assert.fail(`Unsupported runtime event ${event.kind} in the sealed structural source profile.`)
    }
  }
  assert.equal(current.size, 0, 'An unacknowledged source attempt has no complete observation.')
  return {
    trace,
    anchors,
    sourceRows: [...variants].map(([component, row]) => ({
      ...row,
      component,
      observed: begun.has(component),
    })),
  }
}
