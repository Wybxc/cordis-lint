import {
  componentMetadata,
  serviceMetadata,
  type ComponentRef,
  type EffectService,
} from './definitions.js'

type Component = ComponentRef<never>

/** Checks a finite envelope of possible components, dependencies and children.
 * The accepted graph is metadata. Activation executes the source callback. */
export function admitRoots(roots: readonly Component[]): ReadonlySet<Component> {
  const permitted = new Set(roots)
  const definitions = new Map<Component, ReturnType<typeof componentMetadata>>()
  const queue = [...permitted]
  for (const component of queue) {
    if (definitions.has(component)) continue
    const definition = componentMetadata(component)
    definitions.set(component, definition)
    queue.push(...definition.children)
  }

  const providers = new Map<EffectService, Component[]>()
  const edges = new Map<Component, Set<Component>>()
  const incoming = new Map<Component, number>()
  for (const [component, definition] of definitions) {
    edges.set(component, new Set(definition.children))
    incoming.set(component, 0)
    for (const [service, priority] of definition.provisions) {
      if (priority === undefined) continue
      let entries = providers.get(service)
      if (!entries) providers.set(service, (entries = []))
      entries.push(component)
    }
  }
  for (const [component, definition] of definitions) {
    const globals = new Set<EffectService>()
    for (const { local, service } of definition.dependencies) {
      if (local) continue
      globals.add(service)
      for (const provider of providers.get(service) ?? []) edges.get(provider)!.add(component)
    }
    for (const child of definition.children) {
      const target = definitions.get(child)!
      for (const { local, service } of target.dependencies) {
        if (!local && !globals.has(service)) {
          throw new TypeError(
            `${target.name} requires ${serviceMetadata(service).name} from its parent ${definition.name}. ` +
              'Declare the service as a global dependency on the parent.',
          )
        }
      }
    }
  }
  for (const targets of edges.values()) {
    for (const target of targets) incoming.set(target, incoming.get(target)! + 1)
  }
  const ordered = [...incoming].filter(([, count]) => count === 0).map(([component]) => component)
  for (const component of ordered) {
    for (const target of edges.get(component)!) {
      const count = incoming.get(target)! - 1
      incoming.set(target, count)
      if (count === 0) ordered.push(target)
    }
  }
  if (ordered.length !== definitions.size) {
    const blocked = [...incoming]
      .filter(([, count]) => count !== 0)
      .map(([ref]) => definitions.get(ref)!.name)
    throw new TypeError(`Lifecycle dependency cycle prevents ranking: ${blocked.join(', ')}.`)
  }

  const ancestry = new Map([...permitted].map((component) => [component, new Set<EffectService>()]))
  for (const component of ordered) {
    const definition = definitions.get(component)!
    const available = ancestry.get(component)!
    for (const { local, service, optional } of definition.dependencies) {
      if (local && !optional && !available.has(service)) {
        throw new TypeError(
          `${definition.name} has an ancestry without a private ${serviceMetadata(service).name}.`,
        )
      }
    }
    const outgoing = new Set(available)
    for (const [service, priority] of definition.provisions) {
      if (priority === undefined) outgoing.add(service)
    }
    for (const child of definition.children) {
      const existing = ancestry.get(child)
      if (!existing) ancestry.set(child, new Set(outgoing))
      else for (const service of existing) if (!outgoing.has(service)) existing.delete(service)
    }
  }
  return permitted
}
