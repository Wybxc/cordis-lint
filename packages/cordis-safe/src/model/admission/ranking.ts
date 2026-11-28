import type { Instruction } from '../program.js'
import type { Component } from '../component.js'
import type { Diagnostic } from '../diagnostics.js'

type Path = Diagnostic['path']

export function rankPlan(
  components: ReadonlyMap<string, Component>,
  report: (code: string, path: Path, message: string) => void,
): { ranks: ReadonlyMap<string, number>; children: ReadonlySet<string> } {
  const ranks = new Map<string, number>()
  const children = new Set<string>()
  const providers = new Map<string, string[]>()
  const outbound = new Map<string, Map<string, Path>>()
  const incoming = new Map<string, number>()
  for (const [name, component] of components) {
    outbound.set(name, new Map())
    incoming.set(name, 0)
    for (const key of component.provides) {
      let owners = providers.get(key)
      if (!owners) providers.set(key, (owners = []))
      owners.push(name)
    }
  }
  const edge = (from: string, to: string, path: Path) => {
    if (!components.has(to)) {
      report('unknown-component', path, `Unknown component ${JSON.stringify(to)}.`)
      return
    }
    const neighbors = outbound.get(from)!
    if (neighbors.has(to)) return
    neighbors.set(to, path)
    incoming.set(to, incoming.get(to)! + 1)
  }
  for (const [name, component] of components) {
    const path = ['components', name]
    for (const field of ['requires', 'optional'] as const) {
      for (const [index, key] of (component[field] ?? []).entries()) {
        for (const owner of providers.get(key) ?? []) edge(owner, name, [...path, field, index])
      }
    }
    const childEdge = (target: string, site: Path) => {
      children.add(target)
      edge(name, target, site)
    }
    const spawnEdges = (program: readonly Instruction[], site: Path) => {
      for (const [index, item] of program.entries()) {
        if (item.op === 'spawn') childEdge(item.component, [...site, index, 'component'])
      }
    }
    spawnEdges(component.program, [...path, 'program'])
    component.variants?.forEach((variant, index) =>
      spawnEdges(variant.program, [...path, 'variants', index, 'program']),
    )
    for (const [event, target] of Object.entries(component.reactions ?? {})) {
      const site = [...path, 'reactions', event]
      if (typeof target === 'string') childEdge(target, site)
      else
        for (const [payload, child] of Object.entries(target.cases))
          childEdge(child, [...site, 'cases', payload])
    }
  }
  const ready = [...incoming].filter(([, degree]) => degree === 0).map(([name]) => name)
  for (const name of ready) {
    const rank = ranks.get(name) ?? 0
    ranks.set(name, rank)
    for (const target of outbound.get(name)!.keys()) {
      ranks.set(target, Math.max(ranks.get(target) ?? 0, rank + 1))
      const degree = incoming.get(target)! - 1
      incoming.set(target, degree)
      if (degree === 0) ready.push(target)
    }
  }
  const remaining = new Set([...incoming].filter(([, degree]) => degree > 0).map(([name]) => name))
  // Follow predecessor edges in the residual graph to obtain one actual cycle.
  if (remaining.size !== 0) {
    const predecessor = new Map<string, { name: string; path: Path }>()
    for (const from of remaining) {
      for (const [to, path] of outbound.get(from)!) {
        if (remaining.has(to)) predecessor.set(to, { name: from, path })
      }
    }
    const visited = new Map<string, number>()
    const chain: string[] = []
    let name = remaining.values().next().value!
    while (!visited.has(name)) {
      visited.set(name, chain.length)
      chain.push(name)
      name = predecessor.get(name)!.name
    }
    const cycle = [...chain.slice(visited.get(name)), name].reverse()
    report(
      'rank-cycle',
      predecessor.get(name)!.path,
      `Lifecycle dependency cycle: ${cycle.join(' → ')}.`,
    )
  }
  return { ranks, children }
}
