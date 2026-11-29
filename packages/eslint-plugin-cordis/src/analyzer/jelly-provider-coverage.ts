import { createHash } from 'node:crypto'
import { realpathSync } from 'node:fs'
import ts from 'typescript'
import { inspectAsyncProviderSourcePaths } from './effects-async-lowering.js'
import { asyncOwnershipSites, type AsyncOwnership } from './effects-async.js'
import type { JellyCoverageDemand } from './jelly-coverage.js'
import type { JellySourceSpan } from './jelly-engine.js'
import { joinsCallback } from './joined-callback.js'
import { NativeProvenance } from './native-provenance.js'
import type { SourceOccurrence } from './report.js'

type ProviderSelector = {
  readonly component: string
  readonly provision: number
  readonly member: string
}
type OwnedFork = Extract<AsyncOwnership, { readonly ownership: 'framework-child' }>

function sameOccurrence(node: ts.Node, expected: SourceOccurrence): boolean {
  const file = node.getSourceFile()
  return file.fileName === expected.file && node.getStart(file) === expected.offset
}

function arrowAt(node: ts.Node, expected: SourceOccurrence): ts.ArrowFunction | undefined {
  if (ts.isArrowFunction(node) && sameOccurrence(node, expected)) return node
  return ts.forEachChild(node, (child) => arrowAt(child, expected))
}

function enclosingArrow(node: ts.Node): ts.ArrowFunction | undefined {
  for (let parent = node.parent; parent; parent = parent.parent) {
    if (ts.isArrowFunction(parent)) return parent
    if (ts.isFunctionLike(parent)) return
  }
}

/** Demand exactly the ordinary helpers and child delivery of an admitted provider body. */
export function providerCoverageEnvelope(
  program: ts.Program,
  source: ts.SourceFile,
  selector: ProviderSelector,
): readonly JellyCoverageDemand[] {
  const sourceIdentities = new Map<ts.SourceFile, Pick<JellySourceSpan, 'file' | 'sha256'>>()
  const span = (node: ts.Node): JellySourceSpan => {
    const file = node.getSourceFile()
    let identity = sourceIdentities.get(file)
    if (!identity) {
      identity = {
        file: realpathSync(file.fileName),
        sha256: createHash('sha256').update(file.text).digest('hex'),
      }
      sourceIdentities.set(file, identity)
    }
    return { ...identity, start: node.getStart(file), end: node.getEnd() }
  }
  const open = (
    node: ts.Node,
    reason: string,
    relation: 'javascript' | 'with-scope' = 'with-scope',
    context: readonly ts.CallExpression[] = [],
  ): readonly JellyCoverageDemand[] => {
    if (node.getStart() === node.getEnd()) return []
    return [
      { relation, site: span(node), callers: context.map(span), evidence: { kind: 'open', reason } },
    ]
  }
  const sourcePaths = inspectAsyncProviderSourcePaths(program, source, selector)
  if (sourcePaths.status === 'unknown') return open(source, sourcePaths.reason)
  const [first] = sourcePaths.paths
  const root = first && arrowAt(source, first.provider.callback)
  const scope = root?.parameters[0]
  if (!root || !scope) return open(source, 'The exact provider entry could not be recovered.')

  // Use the same ownership analysis to retain the exact child definition of each
  // checked path. Source path evidence intentionally stores only site occurrences.
  const provenance = new NativeProvenance(program.getTypeChecker())
  const forks = asyncOwnershipSites(root, scope, {
    program,
    provenance,
    typedFrameworkWork: () => false,
    providerScope: true,
  }).filter(
    (fact): fact is OwnedFork =>
      fact.verdict === 'verified' &&
      'ownership' in fact &&
      fact.ownership === 'framework-child' &&
      fact.authority.root === scope,
  )

  const demands = new Map<string, JellyCoverageDemand>()
  const add = (
    kind: 'javascript' | 'with-scope',
    site: ts.CallExpression,
    context: readonly ts.CallExpression[],
    target: ts.Node,
  ) => {
    const demand: JellyCoverageDemand = {
      relation: kind,
      site: span(site),
      callers: context.map(span),
      evidence: { kind: 'known', target: span(target) },
    }
    demands.set(JSON.stringify(demand), demand)
  }
  for (const path of sourcePaths.paths) {
    const matching = forks.filter(
      (fact) =>
        sameOccurrence(fact.node, path.site) &&
        fact.helpers.length === path.helpers.length &&
        fact.helpers.every((node, index) => sameOccurrence(node, path.helpers[index])),
    )
    const [fact] = matching
    if (matching.length !== 1 || !fact.child) {
      return open(root, 'A checked provider path has no unique child definition.')
    }
    const sites = [...fact.helpers, fact.node]
    for (const [index, helper] of fact.helpers.entries()) {
      const context = fact.helpers.slice(0, index)
      if (joinsCallback(helper.expression, program, provenance)) {
        return open(
          helper,
          'A joined callback needs a separate wrapper delivery edge.',
          'javascript',
          context,
        )
      }
      // The closed-prefix checker verifies each entered body in call order.
      const target = enclosingArrow(sites[index + 1])
      if (!target)
        return open(
          helper,
          'A checked provider helper has no exact arrow target.',
          'javascript',
          context,
        )
      add('javascript', helper, context, target)
    }
    add('with-scope', fact.node, fact.helpers, fact.child)
  }
  return [...demands.values()]
}
