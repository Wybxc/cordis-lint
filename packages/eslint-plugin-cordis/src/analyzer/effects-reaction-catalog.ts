import type { DeclaredReaction, Reference, Row } from './effects-assembly.js'
import type { SourceOccurrence } from './report.js'

interface Edge {
  readonly child: Row
  readonly at: SourceOccurrence
  readonly reaction?: DeclaredReaction
}

type Requirement = Row['requirements'][number]

function exactGrant(requirement: Requirement, reaction: DeclaredReaction): boolean {
  const projections = requirement.projections ?? []
  return reaction.projection
    ? !requirement.directAccess &&
        projections.length === 1 &&
        projections[0].reference.id === reaction.projection.id
    : projections.length === 0
}

function add<Key, Value>(map: Map<Key, Set<Value>>, key: Key, value: Value): void {
  let contents = map.get(key)
  if (!contents) map.set(key, (contents = new Set()))
  contents.add(value)
}

/** Checks the runtime's physical placement graph, independently of activation words and receipts. */
export function rankReactionCatalog(
  roots: readonly Reference[],
  rows: readonly Row[],
  refuse: (at: SourceOccurrence, message: string) => void,
): readonly (readonly [string, number])[] | undefined {
  const byId = new Map(rows.map((row) => [row.component.id, row]))
  const edges = new Map<Row, readonly Edge[]>()
  const exports = new Map<string, Set<Row>>()
  const successors = new Map(rows.map((row) => [row, new Set<Row>()]))
  const incoming = new Map(rows.map((row) => [row, 0]))
  for (const row of rows) {
    for (const { service, priority } of row.provisions) {
      if (priority !== null) add(exports, service.id, row)
    }
    edges.set(row, [
      ...row.declaredChildren.map((component) => ({ child: byId.get(component.id)!, at: component })),
      ...(row.declaredReactions ?? []).map((reaction) => ({
        child: byId.get(reaction.component.id)!,
        at: reaction.at,
        reaction,
      })),
    ])
  }
  for (const row of rows) {
    const globals = new Set(
      row.requirements.filter(({ local }) => !local).map(({ service }) => service.id),
    )
    for (const lane of globals) {
      for (const provider of exports.get(lane) ?? []) successors.get(provider)!.add(row)
    }
    for (const { child, at, reaction } of edges.get(row)!) {
      successors.get(row)!.add(child)
      const inherited = child.requirements.filter(({ local }) => !local)
      if (reaction) {
        const capture = inherited.find(({ service }) => service.id === reaction.service.id)
        if (!capture || capture.optional || !exactGrant(capture, reaction)) {
          refuse(
            at,
            'A reaction target must require its exact global subject grant without alternatives.',
          )
        }
      }
      for (const { service } of inherited) {
        if (service.id !== reaction?.service.id && !globals.has(service.id)) {
          refuse(at, `${child.name} cannot inherit global service ${service.id} from ${row.name}.`)
        }
      }
    }
  }

  for (const targets of successors.values()) {
    for (const target of targets) incoming.set(target, incoming.get(target)! + 1)
  }
  const order = rows.filter((row) => incoming.get(row) === 0)
  const ranks = new Map(rows.map((row) => [row, 0]))
  for (const row of order) {
    for (const target of successors.get(row)!) {
      ranks.set(target, Math.max(ranks.get(target)!, ranks.get(row)! + 1))
      incoming.set(target, incoming.get(target)! - 1)
      if (incoming.get(target) === 0) order.push(target)
    }
  }
  if (order.length !== rows.length) {
    const blocked = rows.find((row) => incoming.get(row)! > 0)!
    refuse(
      blocked.component,
      'Declared child and reaction edges and export dependencies contain a cycle.',
    )
    return
  }

  const ancestry = new Map(roots.map(({ id }) => [byId.get(id)!, new Set<string>()]))
  const protectedLanes = new Map<Row, Map<string, DeclaredReaction>>()
  for (const row of order) {
    const visible = ancestry.get(row)!
    for (const { service, local, optional } of row.requirements) {
      if (local && !optional && !visible.has(service.id)) {
        refuse(row.component, 'Required local service is missing on a declared ancestry: ' + service.id)
      }
    }
    const outgoing = new Set(visible)
    for (const { service, priority } of row.provisions) {
      if (priority === null) outgoing.add(service.id)
    }
    for (const { child, at, reaction } of edges.get(row)!) {
      const previous = ancestry.get(child)
      if (!previous) ancestry.set(child, new Set(outgoing))
      else for (const lane of previous) if (!outgoing.has(lane)) previous.delete(lane)

      for (const requirement of child.requirements) {
        if (requirement.local) continue
        const lane = requirement.service.id
        const capture = lane === reaction?.service.id ? reaction : protectedLanes.get(row)?.get(lane)
        if (!capture) continue
        if (child.provisions.some(({ service }) => service.id === lane)) {
          refuse(at, `${child.name} cannot provide its captured reaction subject lane ${lane}.`)
        }
        if (capture !== reaction && !exactGrant(requirement, capture)) {
          refuse(at, `${child.name} must inherit the exact reaction subject grant for ${lane}.`)
        }
        let captures = protectedLanes.get(child)
        if (!captures) protectedLanes.set(child, (captures = new Map()))
        captures.set(lane, capture)
      }
    }
  }
  return rows.map((row) => [row.component.id, ranks.get(row)!] as const)
}
