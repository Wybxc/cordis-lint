import assert from 'node:assert/strict'

/** Replay the authenticated subject capture inside the native two-provider reference. */
export function verifyQualifiedIntersectEvidence(replay, { trace, attachments, peerGeneration }) {
  const commands = []
  const expected = []
  for (const { event, begins } of attachments) {
    const { service: lane, subject } = event
    assert.notEqual(peerGeneration, subject)
    for (const index of begins) {
      const { view } = trace[index]
      assert.deepEqual(view, [[lane, subject]])
      const [capture] = view
      const command = (selected, binding) =>
        [lane, peerGeneration, subject, selected, ...binding].join(' ')
      commands.push(
        command(subject, capture),
        command(peerGeneration, [lane, peerGeneration]),
        command(peerGeneration, capture),
      )
      expected.push([
        [lane, subject],
        [lane, peerGeneration],
      ])
    }
  }
  assert.ok(expected.length > 0)
  const results = replay(commands.join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(results.length, commands.length)
  for (const [index, [subject, peer]] of expected.entries()) {
    const [actual, alternate, mismatched] = results.slice(index * 3, index * 3 + 3)
    assert.equal(actual.accepted, true)
    assert.equal(alternate.accepted, true)
    assert.deepEqual(actual.binding.slice(0, 2), subject)
    assert.deepEqual(alternate.binding.slice(0, 2), peer)
    assert.notEqual(actual.binding[2], alternate.binding[2])
    assert.deepEqual(mismatched, { accepted: false })
  }
  return expected.length
}

/** Compare the two authenticated pending intervals to native attachment schedules. */
export function verifyQualifiedPendingAttachments(replay, { closed, started }) {
  const inputs = [
    ['cancel', closed],
    ['delayed', started],
  ].map(([action, { attachment, peerGeneration }]) => {
    const { service, subject } = attachment
    assert.notEqual(peerGeneration, subject)
    return [action, service, peerGeneration, subject].join(' ')
  })
  const accepted = replay(inputs.join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.deepEqual(accepted, [{ accepted: true }, { accepted: true }])
  return inputs.length
}

/** Replay the SQLite restart's structural receipts in a single qualified native state.
 * Root and Begin receipts identify each physical provider generation and its logical slot.
 * Publish opens the mapped root. Attach/Begin use the exact reported subject coordinate.
 * Close, Finish and Remove translate to checked native retirement steps. Call receipts and
 * database values belong to the runtime and chronological checks of this same tape.
 */
export function verifyQualifiedReactionSchedule(replay, { trace, attaches, checkpoints }) {
  const [old, pending, standby, replacement] = attaches
  const lane = old.service
  assert.equal(attaches.length, 4)
  assert.ok(
    attaches.every(
      ({ service, owner, component, edge }) =>
        service === lane && owner === old.owner && component === old.component && edge === old.edge,
    ),
  )
  const rootRows = new Map(
    trace.filter(({ kind }) => kind === 'root').map((row) => [row.instance, row]),
  )
  const begins = new Map(
    trace.filter(({ kind }) => kind === 'begin').map((row) => [row.generation, row]),
  )
  const identify = (generation) => rootRows.get(begins.get(generation)?.instance)
  const oldRoot = identify(old.subject)
  const standbyRoot = identify(standby.subject)
  const newRoot = identify(replacement.subject)
  const ownerRoot = identify(old.owner)
  const declarations = new Map(
    trace.filter(({ kind }) => kind === 'declare').map((row) => [row.component, row]),
  )
  assert.ok([oldRoot, standbyRoot, newRoot, ownerRoot].every(({ realm }) => realm === ownerRoot.realm))
  const handler = declarations.get(ownerRoot.component).reactions[old.edge]
  assert.equal(handler.component, old.component)
  assert.equal(handler.service, lane)
  assert.deepEqual(declarations.get(old.component).dependencies, [[lane, false, false]])
  assert.equal(oldRoot.component, standbyRoot.component)
  assert.equal(oldRoot.instance, newRoot.instance)
  assert.equal(oldRoot.root, newRoot.root)
  assert.notEqual(oldRoot.root, standbyRoot.root)
  assert.notEqual(old.subject, replacement.subject)
  const roles = new Map([
    [ownerRoot.instance, 'owner'],
    [oldRoot.instance, 'provider'],
    [standbyRoot.instance, 'provider'],
  ])
  const attachedChildren = new Map(attaches.map((row) => [row.instance, row]))
  const registered = new Map()
  const commands = []
  const test = (line, accepted = true) =>
    commands.push({ line, check: (result) => assert.deepEqual(result, { accepted }, line) })
  const providerBindings = new Map()
  const capturePids = new Set()
  const childFibers = new Map()
  const rootFibers = new Map()
  const provisions = trace.filter(({ kind }) => kind === 'provide')
  const query = (line, check) => commands.push({ line, check })
  const binding = (g, open) =>
    query(`binding ${lane} ${g}`, ({ binding }) => {
      if (open === null) return assert.equal(binding, null)
      assert.equal(binding.generation, g)
      assert.equal(binding.fiber, rootFibers.get(g))
      assert.equal(binding.visible, open)
      const previous = providerBindings.get(g)
      if (previous) {
        assert.equal(binding.pid, previous.pid)
        assert.equal(binding.fiber, previous.fiber)
      } else {
        assert.ok(
          !capturePids.has(binding.pid),
          'separate provider generations need distinct native provision IDs',
        )
        capturePids.add(binding.pid)
        providerBindings.set(g, binding)
      }
    })
  const observeRoot = (g, accepting) =>
    query(`root ${g}`, ({ root }) => {
      assert.equal(root.slot, identify(g).root)
      assert.equal(root.present, accepting !== null)
      assert.equal(root.accepting, accepting === true)
      if (!rootFibers.has(g)) {
        assert.ok(![...rootFibers.values()].includes(root.fiber))
        rootFibers.set(g, root.fiber)
      } else assert.equal(root.fiber, rootFibers.get(g))
    })
  const checkedEdge = (row, state, view = state) =>
    query(`edge ${row.instance}`, ({ edge }) => {
      if (state === null) return assert.equal(edge, null)
      assert.equal(edge.lane, lane)
      assert.equal(edge.owner, rootFibers.get(row.owner))
      if (!childFibers.has(row.instance)) {
        assert.ok(![...childFibers.values()].includes(edge.fiber))
        childFibers.set(row.instance, edge.fiber)
      } else assert.equal(edge.fiber, childFibers.get(row.instance))
      assert.equal(edge.generation, row.subject)
      assert.equal(edge.pid, providerBindings.get(row.subject).pid)
      assert.equal(edge.subject, providerBindings.get(row.subject).fiber)
      assert.equal(edge.begun, state)
      assert.equal(edge.capture, view)
    })

  for (const [at, event] of trace.entries()) {
    switch (event.kind) {
      case 'attach-reaction': {
        const { owner, subject, service, instance, edge } = event
        const actual = `attach ${owner} ${subject} ${service} ${subject} ${instance} ${edge}`
        if (event === old) {
          test(`attach ${owner} ${standby.subject} ${service} ${subject} ${instance} ${edge}`, false)
        } else if (event === standby) {
          test(`attach ${owner} ${old.subject} ${service} ${old.subject} ${instance} ${edge}`, false)
          test(`attach ${owner} ${subject} ${service} ${old.subject} ${instance} ${edge}`, false)
        } else if (event === replacement) {
          test(`attach ${owner} ${old.subject} ${service} ${old.subject} ${instance} ${edge}`, false)
        }
        test(actual)
        checkedEdge(event, false)
        break
      }
      case 'begin': {
        if (!attachedChildren.has(event.instance)) break
        assert.equal(event.view.length, 1)
        const [[capturedLane, capturedProvider]] = event.view
        const row = attachedChildren.get(event.instance)
        assert.deepEqual([capturedLane, capturedProvider], [row.service, row.subject])
        test(`begin ${event.instance} ${capturedLane} ${capturedProvider}`)
        checkedEdge(row, true)
        if (at === checkpoints.overlapBegin) {
          checkedEdge(old, true)
          observeRoot(old.subject, false)
          observeRoot(standby.subject, true)
          binding(old.subject, false)
          binding(standby.subject, true)
          observeRoot(old.owner, true)
        }
        break
      }
      case 'publish': {
        const { generation: g } = event
        const { instance } = begins.get(g)
        const role = roles.get(instance)
        if (role === 'owner') {
          test(`owner ${g} ${identify(g).root}`)
          registered.set(g, role)
          observeRoot(g, true)
        } else if (role === 'provider') {
          assert.deepEqual(
            provisions.filter((p) => p.generation === g).map((p) => p.service),
            [lane],
          )
          test(`provider ${lane} ${g} ${identify(g).root}`)
          registered.set(g, role)
          observeRoot(g, true)
          binding(g, true)
        } else if (attachedChildren.has(instance)) {
          test(`publish ${instance}`)
          registered.set(g, 'child')
        }
        break
      }
      case 'close':
        for (const g of event.generations) {
          const type = registered.get(g)
          if (type === 'owner' || type === 'provider') test(`close-root ${g}`)
          else if (type === 'child') test(`close-child ${begins.get(g).instance}`)
        }
        if (at === checkpoints.close) {
          binding(old.subject, false)
          binding(standby.subject, true)
          checkedEdge(pending, false)
          test(`begin ${pending.instance} ${lane} ${old.subject}`, false)
          test(`check-undo ${old.subject}`, false)
          test(`provider ${lane} ${replacement.subject} ${oldRoot.root}`, false)
        }
        break
      case 'finish': {
        const { generation: g } = event
        const type = registered.get(g)
        if (type === 'child') {
          const child = begins.get(g).instance
          test(`finish-child ${child}`)
          const row = attachedChildren.get(child)
          checkedEdge(row, true, false)
          if (row === old) test(`check-undo ${old.subject}`, false)
        } else if (type === 'owner' || type === 'provider') {
          test(`finish-root ${g}`)
          if (type === 'provider') binding(g, null)
          else observeRoot(g, null)
        }
        break
      }
      case 'remove': {
        const row = attachedChildren.get(event.instance)
        if (!row) break
        test(`remove-child ${event.instance}`)
        checkedEdge(row, null)
        if (row === pending) {
          checkedEdge(old, true)
          test(`check-undo ${old.subject}`, false)
        }
        break
      }
      default:
        break
    }
  }

  test('complete')
  const results = replay(commands.map(({ line }) => `live ${line}`).join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(results.length, commands.length)
  for (const [index, { line, check }] of commands.entries()) {
    try {
      check(results[index])
    } catch (cause) {
      throw new Error(`Native reaction receipt ${index + 1}: ${line}`, { cause })
    }
  }
  assert.equal(providerBindings.size, 3)
  assert.equal(childFibers.size, 4)
  return {
    commands: results.length,
    refusals: results.filter(({ accepted }) => accepted === false).length,
  }
}
