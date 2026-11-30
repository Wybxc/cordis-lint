import ts from 'typescript'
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
import type { JellySourceSpan, JellyTimerFlow } from './jelly-engine.js'
import { staticMember, valueSymbol } from './lifecycle-value-flow.js'
import { inInstalledPackage } from './model-origin.js'
import { ordinaryParameters } from './native-file-release.js'
import { NativeProvenance } from './native-provenance.js'

type TimerRelation = 'timer-task' | 'timer-operation'
type TimerDemand = JellyCoverageDemand & { readonly relation: TimerRelation }

export type TimerSource = {
  readonly site: JellySourceSpan
  readonly demands: readonly TimerDemand[]
} & ({ readonly flow: JellyTimerFlow } | { readonly reason: string })

const timerAssumptions = Object.freeze([
  'exact-cordis-api',
  'runtime-validated-timer-delay',
  'runtime-selects-authored-provider',
] as const)

export type TimerRefinement = {
  readonly source: TimerSource
  readonly slots: readonly {
    readonly kind: TimerRelation
    readonly status: 'covered' | 'unknown'
    readonly demand: TimerDemand
  }[]
} & (
  | {
      readonly verdict: 'verified'
      readonly conditionalOn: 'runtime-admits-exact-timer'
      readonly assumptions: typeof timerAssumptions
    }
  | { readonly verdict: 'unknown'; readonly missing: 'source' | TimerRelation }
)

type Syntax = ReturnType<typeof effectDeclarations>
type TimerKind = JellyTimerFlow['kind']
type Component = {
  readonly declaration: ts.CallExpression
  readonly activation: Callback
  readonly body: ts.ConciseBody
  readonly scope: ts.ParameterDeclaration
}
type Provision = {
  readonly call: ts.CallExpression
  readonly scope: ts.ParameterDeclaration
  readonly eligible: boolean
}

function fields(input: ts.Expression | undefined): ReadonlyMap<string, ts.Expression> | undefined {
  const record = input && unwrap(input)
  if (!record || !ts.isObjectLiteralExpression(record)) return
  const result = new Map<string, ts.Expression>()
  for (const property of record.properties) {
    if (!ts.isPropertyAssignment(property)) return
    const { name } = property
    if (!ts.isIdentifier(name) && !ts.isStringLiteralLike(name)) return
    if (name.text === '__proto__' || result.has(name.text)) return
    result.set(name.text, property.initializer)
  }
  return result
}

function references(
  component: Component,
  names: readonly string[],
  syntax: Syntax,
): ReadonlySet<ts.CallExpression> {
  const fieldsByName = fields(component.declaration.arguments[0])
  const result = new Set<ts.CallExpression>()
  for (const name of names) {
    const value = fieldsByName?.get(name)
    const list = value && unwrap(value)
    if (!list || !ts.isArrayLiteralExpression(list)) continue
    for (const item of list.elements) {
      const entry = unwrap(item)
      const reference = fields(entry)?.get('service') ?? entry
      const service = syntax.singleton(
        ts.isCallExpression(reference) && syntax.local(reference)
          ? (reference.arguments[0] ?? reference)
          : reference,
      )
      if (service) result.add(service)
    }
  }
  return result
}

function immediateCalls(body: ts.ConciseBody, visit: (call: ts.CallExpression) => void): void {
  immediateNodes(body, (node) => {
    if (ts.isCallExpression(node)) visit(node)
  })
}

function providerCatalog(components: readonly Component[], syntax: Syntax) {
  const catalog = new Map<ts.CallExpression, Provision[]>()
  for (const component of components) {
    const { body, scope } = component
    const exported = references(component, ['exports', 'provides'], syntax)
    function record(call: ts.CallExpression, scope: ts.ParameterDeclaration, method: string): void {
      const reference = call.arguments[method === 'derive' ? 1 : 0]
      const service = reference && syntax.singleton(reference)
      if (!service) return
      const eligible = method === 'provide' && call.arguments.length === 2 && exported.has(service)
      const provision = { call, scope, eligible }
      const prior = catalog.get(service)
      if (prior) prior.push(provision)
      else catalog.set(service, [provision])
    }
    immediateCalls(body, (call) => {
      const method = syntax.fromScope(call, scope, 'ActivationScope')
      if (method === 'provide' || method === 'provideAsync' || method === 'derive') {
        record(call, scope, method)
      }
      if (method !== 'start' || call.arguments.length !== 1) return
      const startup = syntax.callback(call.arguments[0])
      const startupScope = startup?.parameters[0]
      if (!startup?.body || !startupScope) return
      immediateCalls(startup.body, (call) => {
        const method =
          syntax.fromScope(call, startupScope, 'StartupScope') ??
          syntax.fromScope(call, startupScope, 'ActivationScope')
        if (method === 'provide' || method === 'provideAsync' || method === 'derive') {
          record(call, startupScope, method)
        }
      })
    })
  }
  return catalog
}

function literalDelay(input: ts.Expression, kind: TimerKind): boolean {
  const value = unwrap(input)
  if (!ts.isNumericLiteral(value)) return false
  const delay = Number(value.text)
  return Number.isInteger(delay) && delay >= (kind === 'interval' ? 1 : 0) && delay <= 2_147_483_647
}

/** The config operand is a premise checked by timer admission when the authored activation runs. */
function timerDelay(
  input: ts.Expression,
  kind: TimerKind,
  config: ts.ParameterDeclaration | undefined,
  provenance: NativeProvenance,
): boolean {
  if (literalDelay(input, kind)) return true
  const selection = unwrap(input)
  if (
    !config ||
    !ts.isIdentifier(config.name) ||
    !ordinaryParameters([config]) ||
    !ts.isBinaryExpression(selection) ||
    selection.operatorToken.kind !== ts.SyntaxKind.QuestionQuestionToken ||
    !literalDelay(selection.right, kind)
  )
    return false
  const candidate = unwrap(selection.left)
  if (!ts.isPropertyAccessExpression(candidate) || ts.isOptionalChain(candidate)) return false
  const base = unwrap(candidate.expression)
  const binding = ts.isIdentifier(base) && valueSymbol(base, provenance)
  if (
    !binding ||
    binding.valueDeclaration !== config ||
    binding.declarations?.length !== 1 ||
    !bindingsAreStable(config.parent, new Set([binding]), provenance)
  )
    return false
  const declaration = provenance.checker.getSymbolAtLocation(candidate.name)?.valueDeclaration
  return (
    !!declaration &&
    ts.isPropertySignature(declaration) &&
    !!declaration.modifiers?.some(({ kind }) => kind === ts.SyntaxKind.ReadonlyKeyword)
  )
}

function timerRef(input: ts.Expression | undefined): boolean | undefined {
  if (!input) return true
  const options = fields(input)
  if (!options) return
  if (!options.size) return true
  const ref = options.get('ref')
  if (options.size !== 1 || !ref) return
  const value = unwrap(ref)
  if (value.kind === ts.SyntaxKind.TrueKeyword) return true
  if (value.kind === ts.SyntaxKind.FalseKeyword) return false
}

function authenticSignal(base: ts.Identifier, provenance: NativeProvenance): boolean {
  const type = provenance.checker.getTypeAtLocation(base)
  const field = provenance.checker.getPropertyOfType(type, 'signal')?.valueDeclaration
  if (
    !field ||
    !ts.isPropertySignature(field) ||
    !ts.isInterfaceDeclaration(field.parent) ||
    field.parent.name.text !== 'CallScope'
  )
    return false
  const file = field.getSourceFile().fileName
  return /(?:^|[/\\])effects[/\\]definitions\.(?:d\.)?ts$/.test(file) && inInstalledPackage(file)
}

function providerOperation(
  use: ts.CallExpression,
  scope: ts.ParameterDeclaration,
  declared: ReadonlySet<ts.CallExpression>,
  catalog: ReadonlyMap<ts.CallExpression, readonly Provision[]>,
  syntax: Syntax,
): JellyTimerFlow['operations'][number] | undefined {
  const [reference] = use.arguments
  const access = use.parent
  const member = ts.isExpression(access) && staticMember(access)
  const call = access.parent
  if (
    !reference ||
    use.arguments.length !== 1 ||
    syntax.fromScope(use, scope, 'CallScope') !== 'use' ||
    !member ||
    member.base !== use ||
    !ts.isCallExpression(call) ||
    call.expression !== access ||
    ts.isOptionalChain(call) ||
    call.arguments.some(ts.isSpreadElement)
  )
    return
  const grant = syntax.singleton(reference)
  if (!grant || !declared.has(grant)) return
  const projection = syntax.projection(grant)
  if (projection && !projection.invoke.includes(member.key)) return
  const service = projection ? projection.base : grant
  const protocol = service && syntax.kind(service)
  if (!service || typeof protocol !== 'object' || !protocol.operations.has(member.key)) return
  const provisions = catalog.get(service)
  if (provisions?.length !== 1) return
  const [provision] = provisions
  if (!provision.eligible) return
  const implementation = syntax
    .providerMethods(provision.call.arguments[1], provision.scope)
    .find(({ name }) => name === member.key)
  if (!implementation) return
  return {
    site: jellySourceSpan(call),
    use: jellySourceSpan(use),
    service: jellySourceSpan(service),
    provision: jellySourceSpan(provision.call),
    member: member.key,
    entry: jellySourceSpan(implementation.callback),
  }
}

function timerRoute(
  owner: Component,
  site: ts.CallExpression,
  kind: TimerKind,
  catalog: ReadonlyMap<ts.CallExpression, readonly Provision[]>,
  syntax: Syntax,
  provenance: NativeProvenance,
): JellyTimerFlow | string {
  const [delay, handler, options] = site.arguments
  if (
    !delay ||
    !handler ||
    site.arguments.length > 3 ||
    site.arguments.some(ts.isSpreadElement) ||
    !timerDelay(delay, kind, owner.activation.parameters[1], provenance)
  )
    return 'Expected a numeric delay or a readonly activation config field with a valid fallback.'
  const ref = timerRef(options)
  if (ref === undefined) return 'Expected omitted or plain literal managed timer options.'
  const callback = syntax.callback(handler)
  const scope = callback?.parameters[0]
  const body = callback?.body
  if (
    !callback ||
    callback !== unwrap(handler) ||
    ('asteriskToken' in callback && callback.asteriskToken) ||
    !body ||
    callback.parameters.length > 1 ||
    !ordinaryParameters(callback.parameters)
  )
    return 'Expected an inline timer callback with at most one ordinary CallScope formal.'
  const binding = scope && ts.isIdentifier(scope.name) && valueSymbol(scope.name, provenance)
  if (
    scope &&
    (!binding ||
      binding.valueDeclaration !== scope ||
      binding.declarations?.length !== 1 ||
      !bindingsAreStable(
        body,
        new Set([binding]),
        provenance,
        ts.isFunctionExpression(callback) ? callback : undefined,
      ))
  )
    return 'Could not authenticate the unchanged timer CallScope.'
  const timerScope = scope
  const declared = references(owner, ['requires', 'optional'], syntax)
  const immediate = new Set<ts.Node>()
  immediateNodes(body, (node) => immediate.add(node))
  const operations: JellyTimerFlow['operations'][number][] = []
  const signals: JellySourceSpan[] = []
  let gap: string | undefined
  function visit(node: ts.Node): void {
    if (gap || ts.isTypeNode(node)) return
    if (timerScope && binding && ts.isIdentifier(node) && valueSymbol(node, provenance) === binding) {
      const access = node.parent
      const member = ts.isExpression(access) && staticMember(access)
      if (!member || member.base !== node || !immediate.has(access)) {
        gap = 'The timer CallScope escapes the direct callback route.'
        return
      }
      if (member.key === 'signal' && authenticSignal(node, provenance)) {
        signals.push(jellySourceSpan(access))
        return
      }
      const use = access.parent
      const operation =
        ts.isCallExpression(use) &&
        use.expression === access &&
        providerOperation(use, timerScope, declared, catalog, syntax)
      if (!operation) {
        gap = 'Expected an exact declared protocol operation backed by one authored provision.'
        return
      }
      operations.push(operation)
      return
    }
    ts.forEachChild(node, visit)
  }
  visit(body)
  if (gap) return gap
  return {
    site: jellySourceSpan(site),
    entry: jellySourceSpan(callback),
    component: jellySourceSpan(owner.declaration),
    activation: jellySourceSpan(owner.activation),
    kind,
    delay: jellySourceSpan(delay),
    ...(options && { options: jellySourceSpan(options) }),
    ref,
    operations,
    signals,
  }
}

function demandsFor(flow: JellyTimerFlow): readonly TimerDemand[] {
  const { site, entry, component, activation, delay, options, kind, ref } = flow
  return [
    {
      site,
      callers: [component, activation, delay, ...(options ? [options] : [])],
      relation: 'timer-task',
      evidence: { kind: 'known', target: entry, timer: { kind, ref } },
    },
    ...flow.operations.map((operation): TimerDemand => ({
      site: operation.site,
      callers: [site, entry, operation.use, operation.service, operation.provision],
      relation: 'timer-operation',
      evidence: { kind: 'known', target: operation.entry, member: operation.member },
    })),
  ]
}

/** Derive timer demand addresses from authored source independently of Jelly's candidates. */
export function inspectTimerCoverage(program: ts.Program): {
  readonly demands: readonly TimerDemand[]
  readonly timers: readonly TimerSource[]
  readonly flows: readonly JellyTimerFlow[]
} {
  const syntax = effectDeclarations(program)
  const provenance = new NativeProvenance(program.getTypeChecker())
  const components: Component[] = []
  function visit(node: ts.Node): void {
    if (ts.isCallExpression(node)) {
      const activation = syntax.componentBody(node)
      const scope = activation?.parameters[0]
      if (activation?.body && scope)
        components.push({ declaration: node, activation, body: activation.body, scope })
    }
    ts.forEachChild(node, visit)
  }
  for (const source of program.getSourceFiles()) {
    if (!source.isDeclarationFile && !program.isSourceFileFromExternalLibrary(source)) visit(source)
  }
  const catalog = providerCatalog(components, syntax)
  const timers: TimerSource[] = []
  const flows: JellyTimerFlow[] = []
  for (const component of components) {
    immediateCalls(component.body, (call) => {
      const kind = syntax.fromScope(call, component.scope, 'ActivationScope')
      if (kind !== 'interval' && kind !== 'timeout') return
      const flow = timerRoute(component, call, kind, catalog, syntax, provenance)
      if (typeof flow === 'string') {
        const site = jellySourceSpan(call)
        timers.push({
          site,
          reason: flow,
          demands: [
            { site, callers: [], relation: 'timer-task', evidence: { kind: 'open', reason: flow } },
          ],
        })
      } else {
        timers.push({ site: flow.site, flow, demands: demandsFor(flow) })
        flows.push(flow)
      }
    })
  }
  return { demands: timers.flatMap(({ demands }) => demands), timers, flows }
}

function exactEvidence(
  retained: JellyCoverageEvidence | undefined,
  expected: JellyCoverageEvidence,
): boolean {
  return (
    retained?.kind === 'known' &&
    expected.kind === 'known' &&
    jellySpanKey(retained.target) === jellySpanKey(expected.target) &&
    !retained.lease &&
    retained.member === expected.member &&
    retained.timer?.kind === expected.timer?.kind &&
    retained.timer?.ref === expected.timer?.ref
  )
}

/** Verify the exact possible source route under admission and binding premises. */
export function refineTimers(
  timers: readonly TimerSource[],
  coverage: JellyCoverageAudit,
): readonly TimerRefinement[] {
  const audited = new Map(coverage.slots.map((slot) => [jellySlotKey(slot), slot]))
  return timers.map((source) => {
    const slots = source.demands.map((demand) => {
      const row = audited.get(jellySlotKey(demand))
      const covered =
        !coverage.engineIncomplete &&
        row?.status === 'covered' &&
        row.required.length === 1 &&
        row.retained.length === 1 &&
        exactEvidence(row.required[0], demand.evidence) &&
        exactEvidence(row.retained[0], demand.evidence)
      return { kind: demand.relation, status: covered ? 'covered' : 'unknown', demand } as const
    })
    const facts = 'flow' in source ? demandsFor(source.flow) : []
    if (
      !('flow' in source) ||
      source.demands.length !== facts.length ||
      new Set(source.demands.map(jellySlotKey)).size !== source.demands.length ||
      jellySpanKey(source.site) !== jellySpanKey(source.flow.site) ||
      !facts.every(
        (fact, index) =>
          jellySlotKey(fact) === jellySlotKey(source.demands[index]) &&
          exactEvidence(source.demands[index].evidence, fact.evidence),
      )
    ) {
      return { source, slots, verdict: 'unknown', missing: 'source' }
    }
    const gap = slots.find(({ status }) => status === 'unknown')
    if (gap) return { source, slots, verdict: 'unknown', missing: gap.kind }
    return {
      source,
      slots,
      verdict: 'verified',
      conditionalOn: 'runtime-admits-exact-timer',
      assumptions: timerAssumptions,
    }
  })
}
