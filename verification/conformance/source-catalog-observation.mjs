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
  'remove',
])

/** Checks one trusted host retirement anchor against the finite observed lifecycle. */
export function observeUnbegunRemoval(trace, { at, begins, event }, retirement) {
  const { instance } = event
  assert.ok(
    (retirement.endpoint === 'owner' || retirement.endpoint === 'subject') &&
      retirement.generation === event[retirement.endpoint],
    'Unbegun removal must refer to the independently anchored attachment endpoint.',
  )
  assert.ok(at < retirement.at, 'Retirement must follow the observed attachment.')
  assert.deepEqual(
    trace[retirement.at],
    { kind: 'request', instance: retirement.instance, action: 'dispose' },
    'Expected the independently anchored retirement request.',
  )
  assert.ok(
    begins.length === 0 &&
      !trace.some((entry) => entry.kind === 'begin' && entry.instance === instance),
    'The cancelled attachment must never begin.',
  )
  const close = trace.findIndex(
    (entry) =>
      entry.kind === 'close' &&
      entry.generation === retirement.generation &&
      entry.generations.includes(retirement.generation),
  )
  assert.ok(retirement.at < close, 'Expected physical Close of the exact requested endpoint.')
  const removals = trace.flatMap((entry, index) =>
    entry.kind === 'remove' && entry.instance === instance ? [index] : [],
  )
  assert.ok(
    removals.length === 1 && close < removals[0],
    'Expected one physical child Remove after the exact endpoint Close.',
  )
  return { ...retirement, close, remove: removals[0] }
}

/** Matches the observed physical catalog and every structural attempt to the sealed source rows. */
export function observeSourceCatalog(
  assembly,
  runtime,
  trace,
  anchor,
  sourceSite,
  expectedAttachments = [],
) {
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
    const edges = (row.declaredReactions ?? []).map(({ component, service }) => ({
      component: componentId(component),
      service: lane(service),
    }))
    assert.deepEqual(
      declaration.reactions,
      edges.length ? edges : undefined,
      'Ordered reaction declarations must match the sealed source rows.',
    )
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
  const active = new Map()
  const begun = new Set()
  const attachments = []
  function addInstance(instance, component, attachment) {
    assert.ok(!instances.has(instance), 'A source attempt needs a fresh runtime instance.')
    instances.set(instance, { component, attachment })
  }
  function step(generation, operation) {
    const attempt = current.get(generation)
    assert.ok(attempt, 'An observed structural operation needs a begun source row.')
    assert.equal(
      operation,
      attempt.body[attempt.offset++],
      'Observed operation differs from the sealed source word.',
    )
  }
  for (const [index, event] of trace.entries()) {
    if (inert.has(event.kind)) continue
    switch (event.kind) {
      case 'root':
        assert.ok(admitted.has(event.component) && event.realm === realmId)
        addInstance(event.instance, event.component)
        break
      case 'spawn':
        step(event.generation, `s:${event.component}`)
        addInstance(event.instance, event.component)
        break
      case 'attach-reaction': {
        const { retirement, ...expected } = expectedAttachments[attachments.length] ?? {}
        assert.deepEqual(
          { at: index, owner: event.owner, subject: event.subject, component: event.component },
          expected,
          'A reaction must match an observed host attachment of the exact endpoint generations.',
        )
        const owner = variants.get(active.get(event.owner))?.declaration
        const subject = variants.get(active.get(event.subject))?.declaration
        assert.deepEqual(
          owner?.reactions?.[event.edge],
          { component: event.component, service: event.service },
          'The active owner must declare the exact ordered reaction edge.',
        )
        assert.ok(
          subject?.provisions.some(
            ([service, priority]) => service === event.service && priority !== null,
          ),
          'The independently anchored subject must export the exact physical lane.',
        )
        const attachment = { at: index, event, begins: [], ...(retirement && { retirement }) }
        addInstance(event.instance, event.component, attachment)
        attachments.push(attachment)
        break
      }
      case 'begin': {
        const { component, attachment } = instances.get(event.instance) ?? {}
        assert.ok(
          variants.has(component) && !current.has(event.generation) && !active.has(event.generation),
        )
        if (attachment) {
          const { service, subject } = attachment.event
          assert.deepEqual(
            event.view.filter(([lane]) => lane === service),
            [[service, subject]],
            'The reaction Begin must capture its independently anchored subject generation.',
          )
          attachment.begins.push(index)
        }
        current.set(event.generation, { component, body: variants.get(component).body, offset: 0 })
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
        active.set(event.generation, attempt.component)
        break
      }
      case 'close':
        for (const generation of event.generations) {
          current.delete(generation)
          active.delete(generation)
        }
        break
      case 'finish':
        active.delete(event.generation)
        break
      default:
        assert.fail(`Unsupported runtime event ${event.kind} in the sealed structural source profile.`)
    }
  }
  assert.equal(current.size, 0, 'An unacknowledged source attempt has no complete observation.')
  assert.equal(attachments.length, expectedAttachments.length, 'Missing observed reaction attachment.')
  for (const attachment of attachments) {
    if (attachment.retirement) {
      attachment.retirement = observeUnbegunRemoval(trace, attachment, attachment.retirement)
    } else {
      assert.ok(attachment.begins.length, 'Each sealed host attachment must reach an observed Begin.')
    }
  }
  return {
    trace,
    anchors,
    ...(attachments.length && { attachments }),
    sourceRows: [...variants].map(([component, row]) => ({
      ...row,
      component,
      observed: begun.has(component),
    })),
  }
}
