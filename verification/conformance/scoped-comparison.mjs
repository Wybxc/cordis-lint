import assert from 'node:assert/strict'
import { internKey, makeInterner } from './runtime.mjs'

const scopeKinds = ['root', 'spawn', 'reaction']
const scopePath = (wire) => wire.map(([kind, index, ...tick]) => [scopeKinds[kind], index, ...tick])
const physicalKey = (scope, name) => JSON.stringify([scope, name])
const statuses = ['inactive', 'inactive', 'loading', 'active', 'unloading']
const failures = [null, 'user', 'operation', 'unresolved', 'conflict']
const byText = (a, b) => (a < b ? -1 : a > b ? 1 : 0)
const bySlot = ([a], [b]) => byText(a, b)
const byKey = (a, b) => byText(a.key, b.key)
const byOwner = (a, b) => a.owner - b.owner
const byToken = ([a], [b]) => a - b
const byLabel = ([a, idA], [b, idB]) => idA - idB || byText(a, b)

export function encodeScopedPlan(plan, observedNames) {
  const components = makeInterner(Object.keys(plan.components))
  const names = makeInterner(observedNames)
  const slots = makeInterner()
  const values = makeInterner()
  const list = (items) => (items.length ? items.join(',') : '-')
  const declarations = [`exports ${list(observedNames.map(names.intern))}`]

  for (const [component, body] of Object.entries(plan.components)) {
    const deps = body.requires.map(
      ({ kind, key }) => `${names.intern(key)}:${Number(kind === 'global')}`,
    )
    const privateKeys = body.private.map(names.intern)
    const publicKeys = Object.entries(body.exports).map(
      ([key, priority]) => `${names.intern(key)}:${priority}`,
    )
    const handlers = Object.values(body.reactions ?? {}).map(components.intern)
    declarations.push(
      `component ${components.intern(component)} ${list(deps)} ${list(privateKeys)} ${list(publicKeys)} ${list(handlers)} ${body.program.length}`,
    )
    for (const instruction of body.program) {
      switch (instruction.op) {
        case 'provide': {
          const initial = Object.entries(instruction.initial ?? {}).map(
            ([slot, value]) => `${slots.intern(slot)}:${values.intern(value)}`,
          )
          declarations.push(`provide ${names.intern(instruction.key)} ${list(initial)}`)
          break
        }
        case 'put':
          declarations.push(
            `put ${names.intern(instruction.key)} ${slots.intern(instruction.slot)} ${instruction.priority ?? 0} ${values.intern(instruction.value)}`,
          )
          break
        case 'spawn':
          declarations.push(`spawn ${components.intern(instruction.component)}`)
          break
        case 'fail':
          declarations.push('fail')
          break
        default:
          throw new Error(`Unknown scoped fixture instruction ${instruction.op}`)
      }
    }
  }
  return { declarations, components, names, slots, values }
}

function resolution({ kind, value }) {
  return kind === 'value' ? [kind, internKey(value)] : [kind]
}

function hostServices(bindings, exports) {
  return exports
    .flatMap(({ name, selection }) => {
      if (selection.kind !== 'selected') return []
      const binding = bindings.find((item) => item.owner === selection.fiber && item.name === name)
      assert.ok(binding?.visible)
      return [{ key: name, owner: binding.owner, slots: binding.slots }]
    })
    .sort(byKey)
}

function readResults(exports, services, slots) {
  // Exercise absent slots independently of implementation-specific slot enumeration.
  const querySlots = [...slots, 'missing scoped slot']
  return exports.map(({ name, selection }) => {
    const service = services.find(({ key }) => key === name)
    return querySlots.map((slot) =>
      selection.kind === 'selected'
        ? (service.slots.find(([key]) => key === slot)?.[1] ?? ['absent'])
        : [selection.kind],
    )
  })
}

function modelObservation(state, ids) {
  const decodeKey = ([scope, name]) => physicalKey(scopePath(scope), ids.names.values[name])
  const fibers = state.fibers.map(
    ([id, component, parent, status, disposed, error, scope, view, undo]) => ({
      id,
      component: ids.components.values[component],
      parent,
      status: statuses[status],
      disposed,
      failure: failures[error],
      scope: scopePath(scope),
      view: view.map(([key, provision]) => [decodeKey(key), provision]),
      undo: undo.map(([kind, key, provision, token]) => {
        if (kind === 2) return ['child', provision]
        if (kind === 1) return ['provide', decodeKey(key), provision]
        return ['put', decodeKey(key), provision, token]
      }),
    }),
  )

  const bindings = state.bindings
    .map(([key, owner, provision, visible, entries, slots]) => ({
      key: decodeKey(key),
      name: ids.names.values[key[1]],
      scope: scopePath(key[0]),
      owner,
      provision,
      visible,
      initial: entries
        .filter(([tag]) => tag === 0)
        .map(([, slot, , value]) => [ids.slots.values[slot], internKey(ids.values.values[value])])
        .sort(bySlot),
      entries: entries
        .filter(([tag]) => tag !== 0)
        .map(([tag, slot, priority, value]) => [
          tag - 1,
          ids.slots.values[slot],
          priority,
          internKey(ids.values.values[value]),
        ])
        .sort(byToken),
      slots: slots
        .filter(([, kind]) => kind !== 0)
        .map(([slot, kind, value]) => [
          ids.slots.values[slot],
          kind === 2 ? ['conflict'] : ['value', internKey(ids.values.values[value])],
        ])
        .sort(bySlot),
    }))
    .sort(byKey)

  const exports = state.exports.map(([nameId, winner, tied, candidates]) => {
    const name = ids.names.values[nameId]
    const owners = candidates
      .map(([scope, priority]) => {
        const binding = bindings.find(({ key }) => key === decodeKey([scope, nameId]))
        assert.ok(binding?.visible)
        return { owner: binding.owner, priority }
      })
      .sort(byOwner)
    let selection = { kind: 'absent' }
    if (winner) {
      const binding = bindings.find(({ key }) => key === decodeKey([winner, nameId]))
      const chosen = owners.find(({ owner }) => owner === binding.owner)
      selection = { kind: 'selected', fiber: chosen.owner, priority: chosen.priority }
    } else if (tied) {
      const priority = Math.max(...owners.map((item) => item.priority))
      selection = {
        kind: 'conflict',
        fibers: owners.filter((item) => item.priority === priority).map(({ owner }) => owner),
        priority,
      }
    }
    return { name, selection, candidates: owners }
  })
  const services = hostServices(bindings, exports)
  return {
    next: state.next,
    enabled: [...state.enabled].sort(byLabel),
    fibers,
    bindings: bindings.map(({ slots, ...binding }) => binding),
    exports,
    services,
    reads: readResults(exports, services, ids.slots.values),
  }
}

function runtimeObservation(runtime, plan, observedNames, slots) {
  const inspection = runtime.inspect()
  const fibers = inspection.fibers
    .map(({ id, component, parent, status, disposed, failure, scope, view, undo }) => ({
      id,
      component,
      parent,
      status,
      disposed,
      failure: failure ?? null,
      scope,
      view: view.map(({ key, provision }) => [key, provision]),
      undo: undo.map((item) => {
        if (item.kind === 'child') return ['child', item.child]
        if (item.kind === 'provide') return ['provide', item.key, item.provision]
        return ['put', item.key, item.provision, item.token]
      }),
    }))
    .sort((a, b) => a.id - b.id)
  const owners = new Map(fibers.map((item) => [item.id, item]))
  const bindings = inspection.bindings
    .map(({ key, name, scope, owner, provision, initial, entries }) => ({
      key,
      name,
      scope,
      owner,
      provision,
      visible: owners.get(owner)?.status === 'active',
      initial: Object.entries(initial)
        .map(([slot, value]) => [slot, internKey(value)])
        .sort(bySlot),
      entries: entries
        .map(({ token, slot, priority, value }) => [token, slot, priority, internKey(value)])
        .sort(byToken),
    }))
    .sort(byKey)
  const exports = observedNames.map((name) => ({
    name,
    selection: runtime.selectExport(name),
    candidates: bindings
      .filter(
        (binding) =>
          binding.visible &&
          binding.name === name &&
          Object.hasOwn(plan.components[owners.get(binding.owner).component].exports, name),
      )
      .map(({ owner }) => ({
        owner,
        priority: plan.components[owners.get(owner).component].exports[name],
      }))
      .sort(byOwner),
  }))
  const services = runtime
    .snapshot()
    .services.map(({ key, owner, slots }) => ({
      key,
      owner,
      slots: slots.map(({ slot, resolution: result }) => [slot, resolution(result)]).sort(bySlot),
    }))
    .sort(byKey)
  const querySlots = [...slots, 'missing scoped slot']

  return {
    next: inspection.next,
    enabled: runtime
      .enabled()
      .map(({ kind, fiber }) => [kind, fiber])
      .sort(byLabel),
    fibers,
    bindings,
    exports,
    services,
    reads: observedNames.map((name) => querySlots.map((slot) => resolution(runtime.read(name, slot)))),
  }
}

function perform(api, runtime, plan, ids, label, accepted) {
  const [kind, idWord, indexWord] = label.split(' ')
  const id = Number(idWord)
  const next = runtime.inspect().next
  if (
    kind === 'install' ||
    kind === 'react' ||
    kind === 'dispose' ||
    kind === 'restart' ||
    kind === 'reset'
  ) {
    const call = () => {
      if (kind === 'install') return runtime.install(ids.components.values[id], Number(indexWord))
      if (kind === 'react') {
        const parent = runtime.inspect().fibers.find((fiber) => fiber.id === id)
        const events = Object.keys(plan.components[parent.component].reactions ?? {})
        return runtime.react(id, events[Number(indexWord)])
      }
      return runtime[kind](id)
    }
    if (!accepted) assert.throws(call, api.TransitionRejected, label)
    else {
      const done = call()
      if (kind === 'install' || kind === 'react') assert.equal(done, next, label)
    }
    return
  }
  const input = { kind, fiber: id }
  const transition = runtime.advance(input)
  assert.equal(transition !== undefined, accepted, label)
  if (transition) assert.deepEqual(transition.label, input, label)
}

export function compareScopedRuntime(api, plan, observedNames, ids, actions, trace) {
  const runtime = api.createScopedRuntime(api.defineScopedPlan(plan))
  trace.forEach((state, index) => {
    const name = index === 0 ? 'initial' : actions[index - 1]
    const label = Array.isArray(name) ? name[0] : name
    if (index > 0) perform(api, runtime, plan, ids, label, state.accepted)
    assert.deepEqual(
      runtimeObservation(runtime, plan, observedNames, ids.slots.values),
      modelObservation(state, ids),
      label,
    )
  })
}
