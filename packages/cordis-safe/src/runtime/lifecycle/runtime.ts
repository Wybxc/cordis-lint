import {
  componentsOf,
  describePlan,
  PlanRejected,
  presenceKey,
  type Component,
  type Instruction,
  type Plan,
} from '../../model/index.js'

import {
  TransitionRejected,
  type Failure,
  type FiberId,
  type FiberSnapshot,
  type Inspection,
  type LifecycleEvent,
  type LifecycleKind,
  type LifecycleLabel,
  type Resolution,
  type Runtime,
  type RuntimeOptions,
  type RuntimeProfile,
  type Snapshot,
  type Status,
  type Transition,
  type Undo,
} from './types.js'

import { ContributionBag } from '../services/contribution.js'
import type { ResourceRequest } from '../resources/types.js'

interface Fiber {
  readonly id: FiberId
  readonly name: string
  readonly component: Component
  readonly parent: FiberId | null
  readonly children: Set<FiberId>
  status: Status
  disposed: boolean
  failure?: Failure
  pc: number
  optional: readonly string[]
  program: readonly Instruction[]
  view: Map<string, number>
  failureView?: ReadonlyMap<string, number>
  undo: Undo[]
  provisionsHeld: number
}

interface Binding {
  readonly key: string
  readonly owner: FiberId
  readonly provision: number
  readonly contributions: ContributionBag
}

function statusEvent(status: Status, failure?: Failure): LifecycleEvent {
  return failure === undefined ? { kind: 'status', status } : { kind: 'status', status, failure }
}

function fiberSnapshot(fiber: Fiber): FiberSnapshot {
  const { id, name: component, parent, status, disposed, failure } = fiber
  const state = { id, component, parent, status, disposed }
  return failure === undefined ? state : { ...state, failure }
}

export class LifecycleRuntime implements Runtime {
  readonly #profile: RuntimeProfile
  readonly #components: ReadonlyMap<string, Component>
  readonly #variants = new Map<Component, ReadonlyMap<string, readonly Instruction[]>>()
  readonly #fibers = new Map<FiberId, Fiber>()
  readonly #reservations = new Map<string, FiberId>()
  readonly #bindings = new Map<string, Binding>()
  readonly #users = new Map<number, number>()
  readonly #bindingsByProvision = new Map<number, Binding>()
  #next = 0

  constructor(plan: Plan, { profile = 'core' }: RuntimeOptions, resourceRuntime = false) {
    const components = componentsOf(plan)
    if (!resourceRuntime) {
      const sites = describePlan(plan).resourceAcquisitions
      if (sites.length) {
        throw new PlanRejected(
          sites.map(({ path }) => ({
            code: 'resource-runtime-required',
            path,
            message: 'This instruction requires createResourceRuntime and an installed driver.',
          })),
        )
      }
    }
    if (
      profile !== 'core' &&
      profile !== 'superseded' &&
      profile !== 'view-scoped-failures' &&
      profile !== 'confluent-failures'
    ) {
      throw new TypeError(`Unknown lifecycle profile ${profile}.`)
    }
    this.#profile = profile
    if (profile === 'confluent-failures') {
      const { blockers } = describePlan(plan).trackedFailure
      if (blockers.length > 0) {
        throw new PlanRejected(
          blockers.map(({ kind, path }) => ({
            code: 'failure-profile',
            path,
            message: `Confluent startup cannot include ${kind.replaceAll('-', ' ')}.`,
          })),
        )
      }
    }
    this.#components = new Map(Object.entries(components))
    for (const component of this.#components.values()) {
      if (
        profile !== 'core' &&
        (component.optional?.length ||
          component.variants?.length ||
          Object.values(component.reactions ?? {}).some((handler) => typeof handler !== 'string'))
      ) {
        throw new TypeError(`The ${profile} lifecycle profile requires core component declarations.`)
      }
      if (component.variants?.length) {
        this.#variants.set(
          component,
          new Map(component.variants.map((variant) => [presenceKey(variant.when), variant.program])),
        )
      }
    }
  }

  #nextIdentity(): number {
    if (this.#next >= Number.MAX_SAFE_INTEGER) throw new RangeError('Cordis identity space exhausted.')
    return this.#next
  }

  #fresh(): number {
    const token = this.#nextIdentity()
    this.#next++
    return token
  }

  #operationBinding(fiber: Fiber, key: string): Binding | undefined {
    const binding = this.#bindings.get(key)
    const expected = fiber.view.get(key)
    if (
      binding &&
      (expected === undefined ? binding.owner === fiber.id : binding.provision === expected)
    ) {
      return binding
    }
  }

  #fiber(id: FiberId): Fiber {
    const fiber = this.#fibers.get(id)
    if (!fiber) throw new TransitionRejected('unknown-fiber', `Fiber ${id} is absent.`)
    return fiber
  }

  #rootInput(id: FiberId): Fiber {
    const fiber = this.#fiber(id)
    if (this.#profile === 'confluent-failures' && fiber.parent !== null) {
      throw new TransitionRejected(
        'disabled-input',
        'Confluent startup only accepts root orchestration inputs.',
      )
    }
    return fiber
  }

  #tracksFailureView(): boolean {
    return this.#profile === 'view-scoped-failures' || this.#profile === 'confluent-failures'
  }

  #component(name: string): Component {
    const component = this.#components.get(name)
    if (!component) throw new TransitionRejected('unknown-component', `Unknown component ${name}.`)
    return component
  }

  #conflict(component: Component): string | undefined {
    return component.provides.find((key) => this.#reservations.has(key))
  }

  #allocate(name: string, component: Component, parent: Fiber | null): FiberId {
    const id = this.#fresh() as FiberId
    const fiber: Fiber = {
      id,
      name,
      component,
      parent: parent?.id ?? null,
      children: new Set(),
      status: 'inactive',
      disposed: false,
      pc: 0,
      optional: [],
      program: component.program,
      view: new Map(),
      undo: [],
      provisionsHeld: 0,
    }
    this.#fibers.set(id, fiber)
    for (const key of component.provides) this.#reservations.set(key, id)
    if (parent) {
      parent.children.add(id)
      parent.undo.push({ kind: 'child', child: id })
    }
    return id
  }

  #admit(name: string, parent: Fiber | null): FiberId {
    const component = this.#component(name)
    const conflict = this.#conflict(component)
    if (conflict !== undefined) {
      throw new TransitionRejected(
        'provision-conflict',
        `A present fiber already reserves service ${conflict}.`,
      )
    }
    return this.#allocate(name, component, parent)
  }

  install(name: string): FiberId {
    return this.#admit(name, null)
  }

  dispose(id: FiberId): void {
    this.#rootInput(id).disposed = true
  }

  reset(id: FiberId): void {
    const fiber = this.#rootInput(id)
    if (fiber.status !== 'inactive' || fiber.failure === undefined) {
      throw new TransitionRejected('disabled-input', `Fiber ${id} has no inactive failure to clear.`)
    }
    fiber.failure = undefined
  }

  restart(id: FiberId): void {
    const fiber = this.#rootInput(id)
    if (fiber.disposed || (fiber.status !== 'loading' && fiber.status !== 'active')) {
      throw new TransitionRejected('disabled-input', `Fiber ${id} cannot restart in its current state.`)
    }
    this.#unload(fiber)
  }

  react(id: FiberId, event: string, payload?: string): FiberId {
    if (this.#profile === 'confluent-failures') {
      throw new TransitionRejected('disabled-input', 'Runtime reactions are outside confluent startup.')
    }
    const fiber = this.#fiber(id)
    const reaction = fiber.component.reactions?.[event]
    const child =
      typeof reaction === 'string'
        ? payload === undefined
          ? reaction
          : undefined
        : payload === undefined
          ? undefined
          : reaction?.cases[payload]
    if (fiber.status !== 'active' || fiber.disposed || child === undefined) {
      throw new TransitionRejected('disabled-input', `Fiber ${id} cannot handle event ${event}.`)
    }
    return this.#admit(child, fiber)
  }

  #visible(key: string): Binding | undefined {
    const binding = this.#bindings.get(key)
    return binding && this.#fibers.get(binding.owner)?.status === 'active' ? binding : undefined
  }

  #present(fiber: Fiber): readonly string[] {
    return (fiber.component.optional ?? []).filter((key) => this.#visible(key) !== undefined)
  }

  #freshPresence(fiber: Fiber): boolean {
    const present = this.#present(fiber)
    return (
      present.length === fiber.optional.length &&
      present.every((key, index) => key === fiber.optional[index])
    )
  }

  #target(fiber: Fiber, optional = fiber.optional): Map<string, number> | undefined {
    if (fiber.disposed) return
    const target = new Map<string, number>()
    for (const key of [...fiber.component.requires, ...optional]) {
      const binding = this.#visible(key)
      if (!binding) return
      target.set(key, binding.provision)
    }
    return target
  }

  #sameTarget(fiber: Fiber, view: ReadonlyMap<string, number> = fiber.view): boolean {
    const target = this.#target(fiber)
    if (!target || target.size !== view.size) return false
    return [...target].every(([key, provision]) => view.get(key) === provision)
  }

  *#enabledAt(fiber: Fiber): Generator<LifecycleKind> {
    switch (fiber.status) {
      case 'inactive':
        if (fiber.failure === undefined && this.#target(fiber, this.#present(fiber))) yield 'begin'
        if (fiber.disposed && fiber.children.size === 0) yield 'remove'
        if (
          this.#tracksFailureView() &&
          fiber.failure !== undefined &&
          fiber.failureView &&
          !this.#sameTarget(fiber, fiber.failureView)
        )
          yield 'clear-failure'
        break
      case 'loading': {
        const fresh = this.#freshPresence(fiber)
        const same = fresh && this.#sameTarget(fiber)
        if (fresh && (fiber.program[fiber.pc] !== undefined || same)) yield 'step'
        if (!same) yield 'divert'
        break
      }
      case 'active':
        if (!this.#freshPresence(fiber) || !this.#sameTarget(fiber)) yield 'leave'
        break
      case 'unloading': {
        const head = fiber.undo.at(-1)
        if (!head) {
          yield 'unloaded'
        } else if (fiber.provisionsHeld === 0) {
          const child = head.kind === 'child' ? this.#fibers.get(head.child) : undefined
          if (!child) yield 'undo'
          else if (!child.disposed) yield 'retire-child'
        }
        break
      }
    }
  }

  enabled(): readonly LifecycleLabel[] {
    const labels: LifecycleLabel[] = []
    for (const fiber of this.#fibers.values()) {
      for (const kind of this.#enabledAt(fiber)) labels.push({ kind, fiber: fiber.id })
    }
    return labels
  }

  #preferred(): LifecycleLabel | undefined {
    // In a diverted episode, prefer rollback over landing another pending instruction.
    for (const fiber of this.#fibers.values()) {
      const [first, second] = this.#enabledAt(fiber)
      const kind = second === 'divert' ? second : first
      if (kind !== undefined) return { kind, fiber: fiber.id }
    }
  }

  #unload(fiber: Fiber, failure?: Failure): LifecycleEvent {
    fiber.status = 'unloading'
    fiber.failure = failure
    return statusEvent('unloading', failure)
  }

  #fail(fiber: Fiber, failure: Failure): LifecycleEvent {
    const stale = this.#profile === 'superseded' && !this.#sameTarget(fiber)
    return this.#unload(fiber, stale ? undefined : failure)
  }

  #trackView(fiber: Fiber, delta: 1 | -1): void {
    for (const provision of fiber.view.values()) {
      const binding = this.#bindingsByProvision.get(provision)!
      const count = (this.#users.get(provision) ?? 0) + delta
      const otherOwner = this.#fibers.get(binding.owner)!
      if (delta === 1 && count === 1) otherOwner.provisionsHeld++
      if (delta === -1 && count === 0) otherOwner.provisionsHeld--
      if (count === 0) this.#users.delete(provision)
      else this.#users.set(provision, count)
    }
  }

  #loadStep(fiber: Fiber): LifecycleEvent {
    const item = fiber.program[fiber.pc]
    if (item === undefined) {
      fiber.status = 'active'
      return statusEvent('active')
    }
    switch (item.op) {
      case 'fail':
        return this.#fail(fiber, 'user')
      case 'spawn': {
        const target = this.#component(item.component)
        if (this.#conflict(target) !== undefined) return this.#fail(fiber, 'conflict')
        const child = this.#allocate(item.component, target, fiber)
        fiber.pc++
        return { kind: 'spawn', child }
      }
      case 'provide': {
        if (this.#bindings.has(item.key)) return this.#fail(fiber, 'conflict')
        const provision = this.#fresh()
        const binding: Binding = {
          key: item.key,
          provision,
          owner: fiber.id,
          contributions: new ContributionBag(item.initial),
        }
        this.#bindings.set(item.key, binding)
        this.#bindingsByProvision.set(provision, binding)
        fiber.undo.push({ kind: 'provide', key: item.key, provision })
        fiber.pc++
        return { kind: 'provide', key: item.key }
      }
      case 'acquire':
      case 'put': {
        const binding = this.#operationBinding(fiber, item.key)
        if (!binding) return this.#fail(fiber, 'unresolved')
        const token = this.#fresh()
        binding.contributions.put({
          token,
          slot: item.slot,
          value: item.value,
          priority: item.priority ?? 0,
        })
        fiber.undo.push({ kind: 'put', key: item.key, provision: binding.provision, token })
        fiber.pc++
        return { kind: 'put', key: item.key, slot: item.slot }
      }
    }
  }

  #undo(fiber: Fiber): LifecycleEvent {
    const undo = fiber.undo.pop()!
    if (undo.kind !== 'child') {
      const binding = this.#bindings.get(undo.key)
      if (binding?.provision === undo.provision) {
        if (undo.kind === 'provide') {
          this.#bindings.delete(undo.key)
          this.#bindingsByProvision.delete(undo.provision)
        } else {
          binding.contributions.withdraw(undo.token)
        }
      }
    }
    return { kind: 'undo', action: { ...undo } }
  }

  #advanceAt(fiber: Fiber, kind: LifecycleKind): LifecycleEvent {
    switch (kind) {
      case 'begin':
        fiber.optional = this.#present(fiber)
        fiber.program =
          this.#variants.get(fiber.component)?.get(presenceKey(fiber.optional)) ??
          fiber.component.program
        fiber.view = this.#target(fiber)!
        this.#trackView(fiber, 1)
        fiber.pc = 0
        fiber.status = 'loading'
        return statusEvent('loading')
      case 'step':
        return this.#loadStep(fiber)
      case 'divert':
      case 'leave':
        return this.#unload(fiber)
      case 'undo':
        return this.#undo(fiber)
      case 'retire-child': {
        const head = fiber.undo.at(-1)! as Extract<Undo, { kind: 'child' }>
        this.#fibers.get(head.child)!.disposed = true
        return { kind, child: head.child }
      }
      case 'unloaded':
        this.#trackView(fiber, -1)
        if (this.#tracksFailureView()) fiber.failureView = fiber.view
        fiber.view = new Map()
        fiber.status = 'inactive'
        return statusEvent('inactive', fiber.failure)
      case 'clear-failure':
        fiber.failure = undefined
        return statusEvent('inactive')
      case 'remove':
        this.#fibers.delete(fiber.id)
        for (const key of fiber.component.provides) this.#reservations.delete(key)
        if (fiber.parent !== null) this.#fibers.get(fiber.parent)!.children.delete(fiber.id)
        return { kind }
    }
  }

  #select(label?: LifecycleLabel): { label: LifecycleLabel; fiber: Fiber } | undefined {
    const next = label === undefined ? this.#preferred() : { kind: label.kind, fiber: label.fiber }
    if (!next) return
    const fiber = this.#fibers.get(next.fiber)
    if (!fiber || (label !== undefined && ![...this.#enabledAt(fiber)].includes(next.kind))) return
    return { label: next, fiber }
  }

  advance(label?: LifecycleLabel): Transition | undefined {
    const selected = this.#select(label)
    if (!selected) return
    return { label: selected.label, event: this.#advanceAt(selected.fiber, selected.label.kind) }
  }

  /** The resource wrapper holds an exclusive turn from preparation to commit. */
  prepareResourceStep(label?: LifecycleLabel):
    | {
        label: LifecycleLabel
        acquisition?: ResourceRequest
        withdrawal?: number
      }
    | undefined {
    const selected = this.#select(label)
    if (!selected) return
    const { label: next, fiber } = selected
    if (next.kind === 'step') {
      const item = fiber.program[fiber.pc]
      if (item?.op === 'acquire' && this.#operationBinding(fiber, item.key)) {
        const { driver, key, slot, value } = item
        return {
          label: next,
          acquisition: { driver, key, slot, value, token: this.#nextIdentity(), fiber: fiber.id },
        }
      }
    }
    if (next.kind === 'undo') {
      const undo = fiber.undo.at(-1)
      if (undo?.kind === 'put') return { label: next, withdrawal: undo.token }
    }
    return { label: next }
  }

  rejectAcquisition(label: LifecycleLabel): Transition {
    const prepared = this.prepareResourceStep(label)
    if (!prepared?.acquisition) throw new Error('Expected a pending resource acquisition.')
    this.#fresh()
    return { label: prepared.label, event: this.#fail(this.#fiber(label.fiber), 'operation') }
  }

  settle(): readonly Transition[] {
    const transitions: Transition[] = []
    for (let transition = this.advance(); transition; transition = this.advance())
      transitions.push(transition)
    return transitions
  }

  read(key: string, slot: string): Resolution {
    const binding = this.#visible(key)
    return binding ? binding.contributions.observe(slot) : { kind: 'absent' }
  }

  snapshot(): Snapshot {
    const fibers = [...this.#fibers.values()].map(fiberSnapshot)
    const services: Snapshot['services'][number][] = []
    for (const key of [...this.#bindings.keys()].sort()) {
      const binding = this.#visible(key)
      if (!binding) continue
      services.push({ key, owner: binding.owner, slots: binding.contributions.slots() })
    }
    return { fibers, services }
  }

  inspect(): Inspection {
    const fibers = [...this.#fibers.values()].map((fiber) => ({
      ...fiberSnapshot(fiber),
      view: [...fiber.view].map(([key, provision]) => ({ key, provision })),
      undo: fiber.undo.toReversed().map((item) => ({ ...item })),
      optional: [...fiber.optional],
      ...(fiber.failureView
        ? {
            failureView: [...fiber.failureView].map(([key, provision]) => ({ key, provision })),
          }
        : {}),
      ...(fiber.status === 'loading' ? { pc: fiber.pc } : {}),
    }))
    const bindings = [...this.#bindings.values()].map((binding) => ({
      key: binding.key,
      owner: binding.owner,
      provision: binding.provision,
      initial: binding.contributions.initial,
      entries: binding.contributions.contributions(),
    }))
    return { next: this.#next, fibers, bindings }
  }
}

export function createRuntime(plan: Plan, options: RuntimeOptions = {}): Runtime {
  return new LifecycleRuntime(plan, options)
}
