import type { Reference, Row } from './effects-assembly.js'

export interface LexicalContext {
  readonly component: Reference
  readonly placement: Reference
  readonly privateProviders: readonly {
    readonly logical: string
    readonly owner: string
    readonly name: string
  }[]
}

interface ExpandedCatalog {
  readonly kind: 'expanded'
  readonly roots: readonly Reference[]
  readonly rows: readonly Row[]
  readonly contexts: readonly LexicalContext[]
}

type Expansion =
  | ExpandedCatalog
  | { readonly kind: 'refused' | 'unknown'; readonly message: string; readonly at?: Reference }

interface PrivateName {
  readonly owner: Reference
  readonly name: Reference
}

type Environment = ReadonlyMap<string, PrivateName>

interface PendingContext {
  readonly source: Row
  readonly reference: Reference
  readonly parentNames: Environment
}

const CONTEXT_LIMIT = 4096

function remainsAcyclic(rows: readonly Row[]): boolean {
  const incoming = new Map(rows.map(({ component }) => [component.id, 0]))
  for (const { declaredChildren } of rows) {
    for (const { id } of declaredChildren) {
      const count = incoming.get(id)
      if (count === undefined) return false
      incoming.set(id, count + 1)
    }
  }
  const byId = new Map(rows.map((row) => [row.component.id, row]))
  const pending = [...incoming].filter(([, count]) => count === 0).map(([id]) => id)
  for (const id of pending) {
    for (const child of byId.get(id)!.declaredChildren) {
      const remaining = incoming.get(child.id)! - 1
      incoming.set(child.id, remaining)
      if (remaining === 0) pending.push(child.id)
    }
  }
  return pending.length === rows.length
}

/** Builds proof-only contextual rows; logical public lanes and source occurrences remain intact. */
export function expandLexicalCatalog(
  roots: readonly Reference[],
  rows: readonly Row[],
  limit = CONTEXT_LIMIT,
): Expansion {
  const byId = new Map(rows.map((row) => [row.component.id, row]))
  if (byId.size !== rows.length || !remainsAcyclic(rows)) {
    return { kind: 'refused', message: 'The declared spawn catalog has a cycle or an absent row.' }
  }
  const pending: PendingContext[] = []
  const table = new Map<string, PendingContext>()
  let exceeded = false
  function find(source: Reference, parentNames: Environment): PendingContext | undefined {
    const row = byId.get(source.id)
    if (!row) return
    const providers = [...parentNames]
      .map(([logical, { owner }]) => [logical, owner.id] as const)
      .sort(([left], [right]) => (left < right ? -1 : left > right ? 1 : 0))
    const key = JSON.stringify([source.id, providers])
    const known = table.get(key)
    if (known) return known
    if (pending.length >= limit) {
      exceeded = true
      return
    }
    const reference = { ...source, id: `lexical:${key}` }
    const updated = { source: row, reference, parentNames }
    pending.push(updated)
    table.set(key, updated)
    return updated
  }

  function limitIssue(at: Reference): Expansion {
    return { kind: 'unknown', at, message: `The lexical catalog exceeds ${limit} ancestry contexts.` }
  }

  const declaredRoots: Reference[] = []
  for (const root of roots) {
    const context = find(root, new Map())
    if (!context)
      return exceeded
        ? limitIssue(root)
        : { kind: 'unknown', at: root, message: 'The root placement has no complete source row.' }
    declaredRoots.push(context.reference)
  }
  const expanded: Row[] = []
  const contexts: LexicalContext[] = []
  for (const { source, reference, parentNames } of pending) {
    const incoming: Row['requirements'][number][] = []
    for (const requirement of source.requirements) {
      if (!requirement.local) {
        incoming.push(requirement)
        continue
      }
      const provider = parentNames.get(requirement.service.id)
      if (!provider && !requirement.optional) {
        return {
          kind: 'refused',
          at: source.component,
          message: `No private ancestor provides ${requirement.service.id} in this context.`,
        }
      }
      const service = provider?.name ?? {
        ...requirement.service,
        id: `lexical-missing:${JSON.stringify([source.component.id, requirement.service.id])}`,
      }
      incoming.push({ ...requirement, service })
    }
    const childNames = new Map(parentNames)
    const privateNames = new Map<string, Reference>()
    const provisioned = source.provisions.map((entry) => {
      if (entry.priority !== null) return entry
      const logical = entry.service.id
      const name = {
        ...entry.service,
        id: `lexical-private:${JSON.stringify([source.component.id, logical])}`,
      }
      privateNames.set(logical, name)
      childNames.set(logical, { owner: source.component, name })
      return { ...entry, service: name }
    })
    const children = new Map<string, Reference>()
    for (const child of source.declaredChildren) {
      const row = find(child, childNames)
      if (!row)
        return exceeded
          ? limitIssue(child)
          : { kind: 'unknown', at: child, message: 'The declared child has no complete source row.' }
      children.set(child.id, row.reference)
    }
    const word: NonNullable<Row['word']>[number][] = []
    if (!source.word)
      return {
        kind: 'unknown',
        at: source.component,
        message: 'The source row has no exact structural word.',
      }
    for (const step of source.word) {
      if (step.op === 'spawn') {
        const component = children.get(step.component.id)
        if (!component)
          return {
            kind: 'refused',
            at: source.component,
            message: 'The exact spawn is outside the declared lexical catalog.',
          }
        word.push({ ...step, component })
      } else {
        word.push({ ...step, service: privateNames.get(step.service.id) ?? step.service })
      }
    }
    expanded.push({
      ...source,
      component: reference,
      requirements: incoming,
      provisions: provisioned,
      declaredChildren: [...children.values()],
      word,
    })
    contexts.push({
      component: reference,
      placement: source.component,
      privateProviders: [...parentNames].map(([logical, { name, owner }]) => ({
        logical,
        owner: owner.id,
        name: name.id,
      })),
    })
  }
  return { kind: 'expanded', roots: declaredRoots, rows: expanded, contexts }
}
