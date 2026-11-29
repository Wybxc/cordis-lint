import { Admission } from '../model/admission/validate.js'
import { componentMetadata, isComponent, serviceMetadata, type ComponentRef } from './definitions.js'
import { physicalService, type ServiceAccess } from './projection.js'
import {
  assertRealm,
  defaultRealm,
  exportLane,
  ownLane,
  resolveLane,
  type Lane,
  type Realm,
} from './realm.js'

type Component = ComponentRef<never>

export interface RealmPlacement {
  readonly realm: Realm
  readonly component: Component
}

export function initialPlacements(input: unknown): readonly RealmPlacement[] {
  const admission = new Admission()
  const rows = admission.array(input, ['roots']) ?? []
  const placements: RealmPlacement[] = []
  for (const [index, reference] of rows.entries()) {
    if (isComponent(reference)) {
      placements.push({ component: reference, realm: defaultRealm })
      continue
    }
    const path = ['roots', index] as const
    const entry = admission.record(reference, path, ['component', 'realm'])
    if (!entry) continue
    if (!isComponent(entry.component)) {
      admission.report(
        'shape',
        [...path, 'component'],
        'Expected a component identity from defineComponent.',
      )
      continue
    }
    placements.push({ component: entry.component, realm: entry.realm as Realm })
  }
  if (admission.diagnostics.length) throw new TypeError(admission.diagnostics[0].message)
  return placements
}

interface Placement extends RealmPlacement {
  readonly definition: ReturnType<typeof componentMetadata>
  readonly dependencies: readonly { lane: Lane; local: boolean; optional: boolean }[]
  readonly exports: readonly Lane[]
  readonly privateProvisions: readonly Lane[]
}

interface Catalog {
  readonly roots: ReadonlyMap<Realm, ReadonlyMap<Component, RealmPlacement>>
  readonly ranks: ReadonlyMap<RealmPlacement, number>
}

/** Builds and validates a complete candidate catalog without changing live state. */
export function admitRealms(roots: Iterable<RealmPlacement>): Catalog {
  const placements = new Map<Realm, Map<Component, Placement>>()
  const queue: Placement[] = []
  function place({ realm, component }: RealmPlacement): Placement {
    assertRealm(realm)
    let bindings = placements.get(realm)
    if (!bindings) placements.set(realm, (bindings = new Map()))
    const known = bindings.get(component)
    if (known) return known
    const definition = componentMetadata(component)
    const local = new Set(definition.dependencies.filter((d) => d.local).map((d) => d.service))
    const resolved = new Map(
      [...definition.grants].map((reference) => {
        const service = physicalService(reference)
        return [
          service,
          local.has(service) ? ownLane(realm, service) : resolveLane(realm, reference),
        ] as const
      }),
    )
    const dependencies = definition.dependencies.map((d) => ({
      lane: resolved.get(d.service)!,
      local: d.local,
      optional: d.optional,
    }))
    const exports: Lane[] = []
    const privateProvisions: Lane[] = []
    for (const [service, priority] of definition.provisions) {
      if (priority === undefined) {
        privateProvisions.push(ownLane(realm, service))
      } else {
        exports.push(exportLane(realm, service))
      }
    }
    const placement = { realm, component, definition, dependencies, exports, privateProvisions }
    bindings.set(component, placement)
    queue.push(placement)
    return placement
  }

  const permitted = new Map<Realm, Map<Component, RealmPlacement>>()
  const rootPlacements = new Set<Placement>()
  for (const root of roots) {
    const placement = place(root)
    let realmRoots = permitted.get(root.realm)
    if (!realmRoots) permitted.set(root.realm, (realmRoots = new Map()))
    realmRoots.set(root.component, placement)
    rootPlacements.add(placement)
  }
  const edges = new Map<
    Placement,
    readonly { child: Placement; subject?: { lane: Lane; access: ServiceAccess } }[]
  >()
  for (const parent of queue) {
    const { realm, definition } = parent
    edges.set(parent, [
      ...[...definition.children].map((component) => ({ child: place({ realm, component }) })),
      ...[...definition.reactions].map(([component, { subject }]) => ({
        child: place({ realm, component }),
        subject: { lane: resolveLane(realm, subject), access: subject },
      })),
    ])
  }
  const possibleProviders = new Map<Lane, Placement[]>()
  for (const placement of queue) {
    for (const lane of placement.exports) {
      let providers = possibleProviders.get(lane)
      if (!providers) possibleProviders.set(lane, (providers = []))
      providers.push(placement)
    }
  }

  const successors = new Map(queue.map((p) => [p, new Set(edges.get(p)!.map(({ child }) => child))]))
  for (const placement of queue) {
    const inherited = new Set<Lane>()
    for (const { lane, local } of placement.dependencies) {
      if (local) continue
      inherited.add(lane)
      for (const provider of possibleProviders.get(lane) ?? []) successors.get(provider)!.add(placement)
    }
    for (const { child, subject } of edges.get(placement)!) {
      for (const { lane, local } of child.dependencies) {
        if (!local && lane !== subject?.lane && !inherited.has(lane)) {
          throw new TypeError(
            `${child.definition.name} cannot inherit ${serviceMetadata(lane.service).name} from ${placement.definition.name}.`,
          )
        }
      }
    }
  }

  const incoming = new Map(queue.map((p) => [p, 0]))
  for (const targets of successors.values()) {
    for (const target of targets) incoming.set(target, incoming.get(target)! + 1)
  }
  const ordered = queue.filter((p) => incoming.get(p) === 0)
  const ranks = new Map<RealmPlacement, number>(ordered.map((p) => [p, 0]))
  for (const predecessor of ordered) {
    for (const target of successors.get(predecessor)!) {
      ranks.set(target, Math.max(ranks.get(target) ?? 0, ranks.get(predecessor)! + 1))
      const count = incoming.get(target)! - 1
      incoming.set(target, count)
      if (count === 0) ordered.push(target)
    }
  }
  if (ordered.length !== queue.length)
    throw new TypeError('Realm lifecycle dependency cycle prevents ranking.')

  const ancestry = new Map([...rootPlacements].map((p) => [p, new Set<Lane>()]))
  const subjectGrants = new Map<Placement, ReadonlyMap<Lane, ServiceAccess>>()
  for (const placement of ordered) {
    const available = ancestry.get(placement)!
    for (const { lane, local, optional } of placement.dependencies) {
      if (local && !optional && !available.has(lane)) {
        throw new TypeError(
          `${placement.definition.name} has an ancestry without a private ${serviceMetadata(lane.service).name}.`,
        )
      }
    }
    const outgoing = new Set([...available, ...placement.privateProvisions])
    const protectedLanes = subjectGrants.get(placement)
    for (const { child, subject } of edges.get(placement)!) {
      const existing = ancestry.get(child)
      if (!existing) ancestry.set(child, new Set(outgoing))
      else for (const lane of existing) if (!outgoing.has(lane)) existing.delete(lane)
      if (!subject && !protectedLanes?.size) continue
      const inherited = new Map(subjectGrants.get(child))
      for (const { lane, local } of child.dependencies) {
        if (local) continue
        // An independently attached subject starts a new bound lane. An ordinary
        // descendant may keep the existing capture only through the same access.
        const access = lane === subject?.lane ? subject.access : protectedLanes?.get(lane)
        if (!access) continue
        if (child.privateProvisions.includes(lane) || child.exports.includes(lane)) {
          throw new TypeError(
            `${child.definition.name} cannot provide its captured reaction subject lane for ${serviceMetadata(lane.service).name}.`,
          )
        }
        for (const grant of child.definition.grants) {
          if (physicalService(grant) === lane.service && grant !== access) {
            throw new TypeError(
              `${child.definition.name} must inherit the exact reaction subject grant for ${serviceMetadata(lane.service).name}.`,
            )
          }
        }
        inherited.set(lane, access)
      }
      if (inherited.size > 0) subjectGrants.set(child, inherited)
    }
  }
  return { roots: permitted, ranks }
}
