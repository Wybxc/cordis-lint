import { realpathSync } from 'node:fs'
import ts from 'typescript'
import { analyzeOrderedContinuation } from './effects-continuation.js'
import type { Callback } from './effects-fragment.js'
import { bindingsAreStable, immediateNodes, unwrap } from './effects-reachability.js'
import { effectDeclarations } from './effects-source.js'
import {
  jellySlotKey,
  jellySourceSpan,
  jellySpanKey,
  type JellyCoverageAudit,
  type JellyCoverageDemand,
  type JellyCoverageEvidence,
} from './jelly-coverage.js'
import type { JellySourceSpan } from './jelly-engine.js'
import type { JellyMiddlewareFlow, JellyMiddlewareRegistration } from './jelly-middleware-engine.js'
import { FixedSourceFunctions, staticMember, valueSymbol } from './lifecycle-value-flow.js'
import { ordinaryParameters } from './native-file-release.js'
import { NativeProvenance } from './native-provenance.js'
import {
  childDispatchPaths,
  dataFields,
  declaresService,
  directCall,
  moduleClosure,
  plainCall,
  visitTree,
} from './jelly-source-structure.js'

type MiddlewareRelation = 'middleware-registration' | 'middleware-dispatch' | 'middleware-next'
type MiddlewareDemand = JellyCoverageDemand & { readonly relation: MiddlewareRelation }

export type MiddlewareSource = {
  readonly site: JellySourceSpan
  readonly demands: readonly MiddlewareDemand[]
} & ({ readonly flow: JellyMiddlewareFlow } | { readonly reason: string })

const assumptions = Object.freeze(['exact-cordis-api', 'runtime-admits-exact-dispatch'] as const)

export type MiddlewareRefinement = {
  readonly source: MiddlewareSource
  readonly slots: readonly {
    readonly kind: MiddlewareRelation
    readonly status: 'covered' | 'unknown'
    readonly demand: MiddlewareDemand
  }[]
} & (
  | {
      readonly verdict: 'verified'
      readonly conditionalOn: 'runtime-selects-exact-middleware-plan'
      readonly assumptions: typeof assumptions
    }
  | { readonly verdict: 'unknown'; readonly missing: 'source' | MiddlewareRelation }
)

type Syntax = ReturnType<typeof effectDeclarations>
type Component = {
  readonly declaration: ts.CallExpression
  readonly activation: Callback
  readonly scope: ts.ParameterDeclaration
  readonly body: ts.ConciseBody
}
type Access = {
  readonly use: ts.CallExpression
  readonly service: ts.CallExpression
  readonly projection: ts.CallExpression | undefined
  readonly reference: ts.CallExpression
  readonly member: string
}

function literalText(input: ts.Expression | undefined): string | undefined {
  const value = input && unwrap(input)
  if (value && ts.isStringLiteralLike(value)) return value.text
}

function memberAccess(
  call: ts.CallExpression,
  scope: ts.ParameterDeclaration,
  phase: 'ActivationScope' | 'CallScope',
  syntax: Syntax,
): Access | undefined {
  const callee = staticMember(unwrap(call.expression))
  // Resolve immutable aliases for detection. The supported route itself requires a direct use.
  const use = callee && syntax.valueCall(callee.base)
  const argument = use?.arguments[0]
  if (!callee || !use || !argument || syntax.fromScope(use, scope, phase) !== 'use') return
  const reference = syntax.singleton(argument)
  const policy = reference && syntax.projection(reference)
  const service = policy?.base ?? reference
  const kind = service && syntax.kind(service)
  if (
    !reference ||
    !service ||
    typeof kind !== 'object' ||
    kind.registrations.get(callee.key) !== 'executable'
  )
    return
  const granted = phase === 'ActivationScope' ? policy?.activate : policy?.invoke
  return {
    use,
    service,
    reference,
    member: callee.key,
    projection: granted?.includes(callee.key) ? reference : undefined,
  }
}

function orderCoordinate(
  expression: ts.Expression | undefined,
): { readonly orderKey: string; readonly priority: number } | undefined {
  const record = dataFields(expression)
  const orderKey = literalText(record?.get('key'))
  const field = record?.get('priority')
  const value = field && unwrap(field)
  if (record?.size !== 2 || !orderKey || !value || !ts.isNumericLiteral(value)) return
  const priority = Number(value.text)
  if (Number.isSafeInteger(priority) && priority >= 0) return { orderKey, priority }
}

function directNext(
  handler: Callback,
  provenance: NativeProvenance,
): JellyMiddlewareRegistration['next'] | false {
  const analysis = analyzeOrderedContinuation(handler, provenance, unwrap)
  if (analysis.verdict !== 'verified') return false
  const parameter = handler.parameters[1]
  const body = handler.body
  if (!body || !parameter || !ts.isIdentifier(parameter.name)) return false
  const binding = valueSymbol(parameter.name, provenance)
  if (!binding || binding.valueDeclaration !== parameter || binding.declarations?.length !== 1)
    return false
  const immediate = new Set<ts.Node>()
  immediateNodes(body, (node) => immediate.add(node))
  let next: JellyMiddlewareRegistration['next']
  let unsupported = false
  visitTree(body, (node) => {
    if (unsupported || !ts.isIdentifier(node) || valueSymbol(node, provenance) !== binding) return
    let operand: ts.Expression = node
    while (ts.isExpression(operand.parent) && unwrap(operand.parent) === node) operand = operand.parent
    const call = operand.parent
    if (
      !ts.isCallExpression(call) ||
      call.expression !== operand ||
      !plainCall(call) ||
      call.arguments.length > 1
    ) {
      unsupported = true
      return
    }
    if (analysis.upperBound === 0) return
    if (!immediate.has(call) || next) unsupported = true
    else next = { site: jellySourceSpan(call), explicitInput: call.arguments.length === 1 }
  })
  return unsupported || analysis.upperBound !== Number(!!next) ? false : next
}

function registrationAt(
  site: ts.CallExpression,
  access: Access,
  owner: Component,
  syntax: Syntax,
  provenance: NativeProvenance,
): JellyMiddlewareRegistration | undefined {
  const property = staticMember(unwrap(site.expression))
  const [selector, order, callback] = site.arguments
  const registration = syntax.handlerEntry(site, owner.scope)
  const handler = registration?.callback
  const coordinate = orderCoordinate(order)
  if (
    !property ||
    directCall(property.base) !== access.use ||
    !access.projection ||
    !declaresService(owner.declaration, access.reference, syntax) ||
    syntax.protocolRegistration(site) !== 'executable' ||
    !plainCall(site) ||
    site.arguments.length !== 3 ||
    literalText(selector) === undefined ||
    !coordinate ||
    !callback ||
    registration?.scopeIndex !== 2 ||
    !handler?.body ||
    handler !== unwrap(callback) ||
    ('asteriskToken' in handler && handler.asteriskToken) ||
    handler.parameters.length < 2 ||
    handler.parameters.length > 3 ||
    !ordinaryParameters(handler.parameters)
  )
    return
  const next = directNext(handler, provenance)
  if (next === false) return
  return {
    site: jellySourceSpan(site),
    use: jellySourceSpan(access.use),
    component: jellySourceSpan(owner.declaration),
    activation: jellySourceSpan(owner.activation),
    entry: jellySourceSpan(handler),
    projection: jellySourceSpan(access.projection),
    selector: jellySourceSpan(selector),
    order: jellySourceSpan(order),
    ...coordinate,
    ...(next && { next }),
  }
}

function demandsFor(flow: JellyMiddlewareFlow): readonly MiddlewareDemand[] {
  const demands: MiddlewareDemand[] = flow.registrations.map((row) => ({
    site: row.site,
    callers: [row.component, row.activation, row.use, row.projection, row.selector, row.order],
    relation: 'middleware-registration',
    evidence: {
      kind: 'known',
      target: row.entry,
      member: flow.member,
      middleware: { orderKey: row.orderKey, priority: row.priority },
    },
  }))
  const [head] = flow.registrations
  if (!head) return []
  demands.push({
    site: flow.site,
    callers: [flow.scopeSite, flow.scopeEntry, flow.use, flow.service, flow.projection, flow.selector],
    relation: 'middleware-dispatch',
    evidence: {
      kind: 'known',
      target: head.entry,
      member: flow.member,
      middleware: { orderKey: head.orderKey, priority: head.priority },
    },
  })
  for (const [index, current] of flow.registrations.entries()) {
    const following = flow.registrations[index + 1]
    if (!current.next || !following) break
    demands.push({
      site: current.next.site,
      callers: [flow.site, current.site, current.entry, following.site],
      relation: 'middleware-next',
      evidence: {
        kind: 'known',
        target: following.entry,
        member: flow.member,
        middleware: {
          orderKey: following.orderKey,
          priority: following.priority,
          explicitInput: current.next.explicitInput,
        },
      },
    })
  }
  return demands
}

/** Discover the exact authored vector and its possible successor prefix without solver output. */
export function inspectMiddlewareCoverage(
  program: ts.Program,
  entry?: string,
): {
  readonly demands: readonly MiddlewareDemand[]
  readonly middleware: readonly MiddlewareSource[]
  readonly flows: readonly JellyMiddlewareFlow[]
} {
  const syntax = effectDeclarations(program)
  const provenance = new NativeProvenance(program.getTypeChecker())
  const budgetExhausted = Symbol()
  let fuel = 32768
  const functions = new FixedSourceFunctions(provenance, unwrap, () => {
    if (--fuel < 0) throw budgetExhausted
  })
  const authored = new Set(
    program
      .getSourceFiles()
      .filter(
        (source) => !source.isDeclarationFile && !program.isSourceFileFromExternalLibrary(source),
      ),
  )
  const entryFile = entry && [...authored].find((source) => realpathSync(source.fileName) === entry)
  const selectedEntry =
    entry === undefined
      ? undefined
      : entryFile
        ? moduleClosure(entryFile, provenance.checker, authored)
        : new Set<ts.SourceFile>()
  const closureCache = new Map<ts.SourceFile, ReadonlySet<ts.SourceFile>>()
  const selectedFrom = (source: ts.SourceFile): ReadonlySet<ts.SourceFile> => {
    if (selectedEntry) return selectedEntry
    const existing = closureCache.get(source)
    if (existing) return existing
    const closure = moduleClosure(source, provenance.checker, authored)
    closureCache.set(source, closure)
    return closure
  }
  const components: Component[] = []
  for (const source of authored) {
    visitTree(source, (node) => {
      if (!ts.isCallExpression(node)) return
      const activation = syntax.componentBody(node)
      const scope = activation?.parameters[0]
      if (activation?.body && scope)
        components.push({ declaration: node, activation, scope, body: activation.body })
    })
  }
  const catalog = new Map<
    ts.CallExpression,
    {
      readonly member: string
      readonly key: string | undefined
      readonly row: JellyMiddlewareRegistration | undefined
      readonly source: ts.SourceFile
    }[]
  >()
  for (const owner of components) {
    immediateNodes(owner.body, (node) => {
      if (!ts.isCallExpression(node)) return
      const access = memberAccess(node, owner.scope, 'ActivationScope', syntax)
      if (!access) return
      const row = {
        member: access.member,
        source: node.getSourceFile(),
        key: literalText(node.arguments[0]),
        row: registrationAt(node, access, owner, syntax, provenance),
      }
      const earlier = catalog.get(access.service)
      if (earlier) earlier.push(row)
      else catalog.set(access.service, [row])
    })
  }
  const flows: JellyMiddlewareFlow[] = []
  const middleware: MiddlewareSource[] = []
  const inspected = new Set<ts.CallExpression>()
  function add(site: ts.CallExpression, route: JellyMiddlewareFlow | string): void {
    if (inspected.has(site)) return
    inspected.add(site)
    if (typeof route !== 'string') {
      flows.push(route)
      middleware.push({ site: route.site, flow: route, demands: demandsFor(route) })
      return
    }
    const location = jellySourceSpan(site)
    middleware.push({
      site: location,
      reason: route,
      demands: [
        {
          site: location,
          callers: [],
          relation: 'middleware-dispatch',
          evidence: { kind: 'open', reason: route },
        },
      ],
    })
  }
  function inspectChild(owner: Component, scopeSite: ts.CallExpression): void {
    const scopeEntry = syntax.callback(scopeSite.arguments[0])
    const scope = scopeEntry?.parameters[0]
    if (!scopeEntry?.body || !scope || !scopeSite.arguments[0]) return
    let supported: Pick<ReadonlyMap<ts.Node, unknown>, 'has'> = new Map()
    if (
      scopeEntry === unwrap(scopeSite.arguments[0]) &&
      scopeSite.arguments.length === 1 &&
      scopeEntry.parameters.length === 1 &&
      ordinaryParameters([scope]) &&
      !('asteriskToken' in scopeEntry && scopeEntry.asteriskToken)
    ) {
      try {
        supported = childDispatchPaths(scopeEntry.body, functions)
      } catch (error) {
        if (error !== budgetExhausted) throw error
      }
    }
    visitTree(scopeEntry.body, (node) => {
      if (!ts.isCallExpression(node)) return
      const access = memberAccess(node, scope, 'CallScope', syntax)
      if (!access) return
      const callee = staticMember(unwrap(node.expression))
      const [selector] = node.arguments
      const key = literalText(selector)
      if (
        !supported.has(node) ||
        !callee ||
        directCall(callee.base) !== access.use ||
        !access.projection ||
        !declaresService(owner.declaration, access.reference, syntax) ||
        !plainCall(node) ||
        node.arguments.length !== 2 ||
        key === undefined
      ) {
        add(
          node,
          'Expected an exact ordered invocation through the authored child scope and an invocation projection.',
        )
        return
      }
      const source = node.getSourceFile()
      const reachable = selectedFrom(source)
      if (!reachable.has(source)) {
        add(node, 'The ordered invocation is outside the selected authored entry closure.')
        return
      }
      const candidates = catalog
        .get(access.service)
        ?.filter(
          (entry) =>
            reachable.has(entry.source) &&
            entry.member === access.member &&
            (entry.key === undefined || entry.key === key),
        )
      if (!candidates?.length || candidates.some(({ row }) => row === undefined)) {
        add(
          node,
          'Expected a supported literal registration and affine continuation for each selected middleware.',
        )
        return
      }
      const registrations = candidates
        .flatMap(({ row }) => (row ? [row] : []))
        .sort(
          (a, b) =>
            b.priority - a.priority || (a.orderKey < b.orderKey ? -1 : a.orderKey > b.orderKey ? 1 : 0),
        )
      if (
        new Set(registrations.map(({ orderKey, priority }) => JSON.stringify([orderKey, priority])))
          .size !== registrations.length
      ) {
        add(node, 'The authored middleware can contain duplicate ordering coordinates.')
        return
      }
      if (registrations.at(-1)?.next) {
        add(node, 'The last authored middleware may request a successor outside the supported vector.')
        return
      }
      add(node, {
        site: jellySourceSpan(node),
        use: jellySourceSpan(access.use),
        scopeSite: jellySourceSpan(scopeSite),
        scopeEntry: jellySourceSpan(scopeEntry),
        service: jellySourceSpan(access.service),
        projection: jellySourceSpan(access.projection),
        selector: jellySourceSpan(selector),
        member: access.member,
        key,
        registrations,
      })
    })
  }
  for (const owner of components) {
    immediateNodes(owner.body, (node) => {
      if (!ts.isCallExpression(node)) return
      const handler = syntax.handlerEntry(node, owner.scope)
      const callback = handler?.callback
      const scope = handler && callback?.parameters[handler.scopeIndex]
      if (!callback?.body || !scope) return
      immediateNodes(callback.body, (site) => {
        if (!ts.isCallExpression(site)) return
        if (syntax.fromScope(site, scope, 'CallScope') === 'withScope') inspectChild(owner, site)
        else if (memberAccess(site, scope, 'CallScope', syntax))
          add(site, 'Ordered invocation is outside the supported child scope profile.')
      })
    })
  }
  return { demands: middleware.flatMap(({ demands }) => demands), middleware, flows }
}

function exact(actual: JellyCoverageEvidence | undefined, expected: JellyCoverageEvidence): boolean {
  return (
    actual?.kind === 'known' &&
    expected.kind === 'known' &&
    jellySpanKey(actual.target) === jellySpanKey(expected.target) &&
    actual.member === expected.member &&
    !actual.lease &&
    !actual.timer &&
    actual.middleware?.orderKey === expected.middleware?.orderKey &&
    actual.middleware?.priority === expected.middleware?.priority &&
    actual.middleware?.explicitInput === expected.middleware?.explicitInput
  )
}

/** Bind every independent role to exact typed candidates for one admitted ordered plan. */
export function refineMiddleware(
  middleware: readonly MiddlewareSource[],
  audit: JellyCoverageAudit,
): readonly MiddlewareRefinement[] {
  const audited = new Map(audit.slots.map((slot) => [jellySlotKey(slot), slot]))
  return middleware.map((source) => {
    const slots = source.demands.map((demand) => {
      const row = audited.get(jellySlotKey(demand))
      const covered =
        !audit.engineIncomplete &&
        row?.status === 'covered' &&
        row.required.length === 1 &&
        row.retained.length === 1 &&
        exact(row.required[0], demand.evidence) &&
        exact(row.retained[0], demand.evidence)
      return { kind: demand.relation, status: covered ? 'covered' : 'unknown', demand } as const
    })
    const facts = 'flow' in source ? demandsFor(source.flow) : []
    if (
      !('flow' in source) ||
      !facts.length ||
      source.demands.length !== facts.length ||
      new Set(source.demands.map(jellySlotKey)).size !== source.demands.length ||
      jellySpanKey(source.site) !== jellySpanKey(source.flow.site) ||
      !facts.every(
        (fact, index) =>
          jellySlotKey(fact) === jellySlotKey(source.demands[index]) &&
          exact(source.demands[index].evidence, fact.evidence),
      )
    )
      return { source, slots, verdict: 'unknown', missing: 'source' }
    const missing = slots.find(({ status }) => status === 'unknown')
    if (missing) return { source, slots, verdict: 'unknown', missing: missing.kind }
    return {
      source,
      slots,
      verdict: 'verified',
      conditionalOn: 'runtime-selects-exact-middleware-plan',
      assumptions,
    }
  })
}
