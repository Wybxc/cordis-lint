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
import type { ScopedPlan } from '../../model/scoped.js'
import {
  physicalKey,
  type ExportSelection,
  type ScopedInstance,
  type ScopePath,
  type ScopeSegment,
  ScopedServices,
} from '../scoped/keys.js'

export const resourceMode = Symbol('cordis resource driver mode')

type EngineOptions =
  | ({ readonly plan: Plan; readonly resources?: typeof resourceMode } & RuntimeOptions)
  | { readonly scopedPlan: ScopedPlan }

interface Placement {
  readonly scope?: ScopedInstance
  readonly keys: readonly string[]
}

interface Fiber {
  readonly id: FiberId
  readonly name: string
  readonly component: Component
  readonly placement: Placement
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
  readonly #scope?: ScopedServices
  readonly #components: ReadonlyMap<string, Component>
  readonly #variants = new Map<Component, ReadonlyMap<string, readonly Instruction[]>>()
  readonly #fibers = new Map<FiberId, Fiber>()
  readonly #reservations = new Map<string, FiberId>()
  readonly #bindings = new Map<string, Binding>()
  readonly #users = new Map<number, number>()
  readonly #bindingsByProvision = new Map<number, Binding>()
  #next = 0

  constructor(options: EngineOptions) {
    this.#scope = 'scopedPlan' in options ? new ScopedServices(options.scopedPlan) : undefined
    const profile = 'plan' in options ? (options.profile ?? 'core') : 'core'
    const components = 'plan' in options ? componentsOf(options.plan) : this.#scope!.components
    if ('plan' in options && options.resources !== resourceMode) {
      const sites = describePlan(options.plan).resourceAcquisitions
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
    if ('plan' in options && profile === 'confluent-failures') {
      const { blockers } = describePlan(options.plan).trackedFailure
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

  #placement(
    name: string,
    component: Component,
    parent: Fiber | null,
    site?: ScopeSegment,
    rootInstance = this.#next,
  ): Placement {
    if (!this.#scope) return { keys: component.provides }
    const scope = this.#scope.instance(
      name,
      rootInstance,
      parent ? { name: parent.name, scope: parent.placement.scope!, site: site! } : undefined,
    )
    return { scope, keys: component.provides.map((name) => physicalKey(scope.path, name)) }
  }

  #conflict(placement: Placement): string | undefined {
    return placement.keys.find((key) => this.#reservations.has(key))
  }

  #allocate(name: string, component: Component, parent: Fiber | null, placement: Placement): FiberId {
    const id = this.#fresh() as FiberId
    const fiber: Fiber = {
      id,
      name,
      component,
      placement,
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
    for (const key of placement.keys) this.#reservations.set(key, id)
    if (parent) {
      parent.children.add(id)
      parent.undo.push({ kind: 'child', child: id })
    }
    return id
  }

  #rootInstance(requested: number | undefined): number {
    const taken = new Set<number>()
    for (const fiber of this.#fibers.values()) {
      const segment = fiber.placement.scope?.path[0]
      if (segment?.[0] === 'root') taken.add(segment[1])
    }
    if (requested !== undefined) {
      if (!Number.isSafeInteger(requested) || requested < 0) {
        throw new TypeError('A scoped instance ID must be a nonnegative safe integer.')
      }
      if (taken.has(requested)) {
        throw new TransitionRejected('disabled-input', 'The scoped instance ID is already in use.')
      }
      return requested
    }
    let instance = this.#nextIdentity()
    while (taken.has(instance)) {
      if (instance === Number.MAX_SAFE_INTEGER) throw new RangeError('Scoped instance IDs exhausted.')
      instance++
    }
    return instance
  }

  #admit(name: string, parent: Fiber | null, site?: ScopeSegment, instance?: number): FiberId {
    const component = this.#component(name)
    if (!parent && this.#scope && !this.#scope.roots.has(name)) {
      throw new TransitionRejected('disabled-input', `Component ${name} is not declared as a root.`)
    }
    const rootInstance = this.#scope && !parent ? this.#rootInstance(instance) : undefined
    const placement = this.#placement(name, component, parent, site, rootInstance)
    const conflict = this.#conflict(placement)
    if (conflict !== undefined) {
      throw new TransitionRejected(
        'provision-conflict',
        `A present fiber already reserves service ${conflict}.`,
      )
    }
    return this.#allocate(name, component, parent, placement)
  }

  install(name: string, instance?: number): FiberId {
    return this.#admit(name, null, undefined, instance)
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
    const index = this.#scope ? Object.keys(fiber.component.reactions ?? {}).indexOf(event) : 0
    return this.#admit(child, fiber, ['reaction', index, this.#next])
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

  #key(fiber: Fiber, name: string, selection?: ReadonlyMap<string, string>): string | undefined {
    const scope = fiber.placement.scope
    return scope ? this.#scope!.key(fiber.name, scope, name, selection) : name
  }

  #target(
    fiber: Fiber,
    optional = fiber.optional,
    selection?: ReadonlyMap<string, string>,
  ): Map<string, number> | undefined {
    if (fiber.disposed) return
    const target = new Map<string, number>()
    for (const name of [...fiber.component.requires, ...optional]) {
      const key = this.#key(fiber, name, selection)
      if (key === undefined) return
      const binding = this.#visible(key)
      if (!binding) return
      target.set(key, binding.provision)
    }
    return target
  }

  #freshSelection(fiber: Fiber): boolean {
    const scope = fiber.placement.scope
    return scope === undefined || this.#scope!.fresh(fiber.name, scope)
  }

  #sameTarget(fiber: Fiber, view: ReadonlyMap<string, number> = fiber.view): boolean {
    const target = this.#target(fiber)
    if (!target || target.size !== view.size) return false
    return [...target].every(([key, provision]) => view.get(key) === provision)
  }

  *#enabledAt(fiber: Fiber): Generator<LifecycleKind> {
    switch (fiber.status) {
      case 'inactive':
        if (fiber.failure === undefined) {
          const scope = fiber.placement.scope
          let selection: ReadonlyMap<string, string> | undefined
          if (scope) {
            if (fiber.parent === null) selection = this.#scope!.choose(fiber.name)
            else if (this.#freshSelection(fiber)) selection = scope.selected
          }
          if ((!scope || selection) && this.#target(fiber, this.#present(fiber), selection))
            yield 'begin'
        }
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
        const fresh = this.#freshPresence(fiber) && this.#freshSelection(fiber)
        const same = fresh && this.#sameTarget(fiber)
        if (fresh && (fiber.program[fiber.pc] !== undefined || same)) yield 'step'
        if (!same) yield 'divert'
        break
      }
      case 'active':
        if (!this.#freshPresence(fiber) || !this.#freshSelection(fiber) || !this.#sameTarget(fiber))
          yield 'leave'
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
    if (fiber.status === 'active') this.#scope?.deactivate(fiber.id, fiber.name)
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
    const scope = fiber.placement.scope
    if (item === undefined) {
      fiber.status = 'active'
      if (scope) this.#scope!.activate(fiber.id, fiber.name, scope)
      return statusEvent('active')
    }
    switch (item.op) {
      case 'fail':
        return this.#fail(fiber, 'user')
      case 'spawn': {
        const target = this.#component(item.component)
        const placement = this.#placement(item.component, target, fiber, ['spawn', scope?.spawned ?? 0])
        if (this.#conflict(placement) !== undefined) return this.#fail(fiber, 'conflict')
        const child = this.#allocate(item.component, target, fiber, placement)
        if (scope) scope.spawned++
        fiber.pc++
        return { kind: 'spawn', child }
      }
      case 'provide': {
        const key = scope ? physicalKey(scope.path, item.key) : item.key
        if (this.#bindings.has(key)) return this.#fail(fiber, 'conflict')
        const provision = this.#fresh()
        const binding: Binding = {
          key,
          provision,
          owner: fiber.id,
          contributions: new ContributionBag(item.initial),
        }
        this.#bindings.set(key, binding)
        this.#bindingsByProvision.set(provision, binding)
        fiber.undo.push({ kind: 'provide', key, provision })
        fiber.pc++
        return { kind: 'provide', key }
      }
      case 'acquire':
      case 'put': {
        const key = this.#key(fiber, item.key)
        const binding = key === undefined ? undefined : this.#operationBinding(fiber, key)
        if (!binding) return this.#fail(fiber, 'unresolved')
        const token = this.#fresh()
        binding.contributions.put({
          token,
          slot: item.slot,
          value: item.value,
          priority: item.priority ?? 0,
        })
        fiber.undo.push({ kind: 'put', key: binding.key, provision: binding.provision, token })
        fiber.pc++
        return { kind: 'put', key: binding.key, slot: item.slot }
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
      case 'begin': {
        const scope = fiber.placement.scope
        if (scope) {
          if (fiber.parent === null) scope.selected = this.#scope!.choose(fiber.name)!
          scope.spawned = 0
        }
        fiber.optional = this.#present(fiber)
        fiber.program =
          this.#variants.get(fiber.component)?.get(presenceKey(fiber.optional)) ??
          fiber.component.program
        fiber.view = this.#target(fiber)!
        this.#trackView(fiber, 1)
        fiber.pc = 0
        fiber.status = 'loading'
        return statusEvent('loading')
      }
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
        for (const key of fiber.placement.keys) this.#reservations.delete(key)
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
    if (this.#scope) {
      const selection = this.#scope.locate(key)
      if (selection.kind !== 'selected') return { kind: selection.kind }
      key = selection.candidate.key
    }
    const binding = this.#visible(key)
    return binding ? binding.contributions.observe(slot) : { kind: 'absent' }
  }

  protected scopePath(fiber: FiberId): ScopePath {
    return this.#fiber(fiber).placement.scope!.path
  }

  protected scopedSelection(name: string): ExportSelection {
    return this.#scope!.observe(name)
  }

  snapshot(): Snapshot {
    const fibers = [...this.#fibers.values()].map(fiberSnapshot)
    const services: Snapshot['services'][number][] = []
    const keys = this.#scope?.candidateNames() ?? this.#bindings.keys()
    for (const key of [...keys].sort()) {
      const physical = this.#scope ? this.#scope.winner(key)?.key : key
      if (physical === undefined) continue
      const binding = this.#visible(physical)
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
  return new LifecycleRuntime({ plan, profile: options.profile })
}
