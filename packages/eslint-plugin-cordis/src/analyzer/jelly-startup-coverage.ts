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
import type { JellySourceSpan, JellyStartupFlow } from './jelly-engine.js'
import { immutableDeclaration, staticMember, valueSymbol } from './lifecycle-value-flow.js'
import { ordinaryParameters } from './native-file-release.js'
import { NativeProvenance, precedingConst } from './native-provenance.js'

type StartupRelation = 'startup-task' | 'startup-acquire' | 'startup-release' | 'startup-provision'
type StartupDemand = JellyCoverageDemand & { readonly relation: StartupRelation }

export type StartupSource = {
  readonly site: JellySourceSpan
  readonly demands: readonly StartupDemand[]
} & ({ readonly flow: JellyStartupFlow } | { readonly reason: string })

const startupAssumptions = Object.freeze([
  'exact-cordis-api',
  'non-thenable-fresh-startup-lease',
  'standard-promise-semantics',
] as const)

export type StartupRefinement = {
  readonly source: StartupSource
  readonly slots: readonly {
    readonly kind: StartupRelation
    readonly status: 'covered' | 'unknown'
    readonly demand: StartupDemand
  }[]
} & (
  | {
      readonly verdict: 'verified'
      readonly conditionalOn: 'runtime-admits-exact-startup'
      readonly assumptions: typeof startupAssumptions
    }
  | { readonly verdict: 'unknown'; readonly missing: 'source' | StartupRelation }
)

type Syntax = ReturnType<typeof effectDeclarations>

function propertyName(name: ts.PropertyName | undefined): string | undefined {
  if (name && (ts.isIdentifier(name) || ts.isStringLiteralLike(name))) return name.text
}

/** Own data descriptors make both the driver and the lease shape independent of prototype lookup. */
function dataRecord(input: ts.Expression | undefined): ReadonlyMap<string, ts.Expression> | undefined {
  const record = input && unwrap(input)
  if (!record || !ts.isObjectLiteralExpression(record)) return
  const fields = new Map<string, ts.Expression>()
  for (const property of record.properties) {
    const name = propertyName(property.name)
    if (name === undefined || name === '__proto__' || name === 'then' || fields.has(name)) return
    if (ts.isPropertyAssignment(property)) fields.set(name, property.initializer)
    else if (ts.isShorthandPropertyAssignment(property) && !property.objectAssignmentInitializer) {
      fields.set(name, property.name)
    } else return
  }
  return fields
}

function blockIn(node: ts.Node, body: ts.Block): boolean {
  for (let current: ts.Node | undefined = node; current; current = current.parent) {
    if (current === body) return true
    if (ts.isFunctionLike(current) || ts.isClassLike(current)) return false
  }
  return false
}

function ownedCallable(
  input: ts.Expression,
  region: ts.Block,
  provenance: NativeProvenance,
): Callback | undefined {
  const value = unwrap(input)
  if (ts.isArrowFunction(value) || ts.isFunctionExpression(value)) return value
  if (!ts.isIdentifier(value)) return
  const binding = valueSymbol(value, provenance)
  const declaration = binding?.valueDeclaration
  if (
    !binding ||
    binding.declarations?.length !== 1 ||
    !declaration ||
    !bindingsAreStable(region, new Set([binding]), provenance)
  )
    return
  if (ts.isFunctionDeclaration(declaration) && declaration.parent === region && declaration.body) {
    return declaration
  }
  if (!immutableDeclaration(declaration) || !blockIn(declaration, region)) return
  const defined = precedingConst(declaration, value)?.initializer
  const callable = defined && unwrap(defined)
  if (callable && (ts.isArrowFunction(callable) || ts.isFunctionExpression(callable))) return callable
}

function ownDriver(
  input: ts.Expression,
  activation: ts.Block,
  startup: ts.Block,
  provenance: NativeProvenance,
): { readonly acquire: Callback; readonly release: Callback } | undefined {
  const object = unwrap(input)
  if (!ts.isObjectLiteralExpression(object) || object.properties.length !== 2) return
  const pair = new Map<string, Callback>()
  for (const member of object.properties) {
    const name = propertyName(member.name)
    if ((name !== 'acquire' && name !== 'release') || pair.has(name)) return
    const expression = ts.isPropertyAssignment(member)
      ? member.initializer
      : ts.isShorthandPropertyAssignment(member) && !member.objectAssignmentInitializer
        ? member.name
        : undefined
    const callback = ts.isMethodDeclaration(member)
      ? member
      : expression &&
        (ownedCallable(expression, startup, provenance) ??
          ownedCallable(expression, activation, provenance))
    if (
      !callback?.body ||
      ('asteriskToken' in callback && callback.asteriskToken) ||
      (name === 'acquire' &&
        (callback.parameters.length > 1 || !ordinaryParameters(callback.parameters))) ||
      (name === 'release' &&
        (callback.parameters.length !== 1 ||
          callback.parameters[0].dotDotDotToken ||
          callback.parameters[0].initializer ||
          callback.parameters[0].name.getText() === 'this'))
    )
      return
    pair.set(name, callback)
  }
  const acquire = pair.get('acquire')
  const release = pair.get('release')
  if (acquire && release && acquire !== release) return { acquire, release }
}

function sameRelease(
  candidate: ts.Expression,
  release: Callback,
  provenance: NativeProvenance,
): boolean {
  const value = unwrap(candidate)
  if (!ts.isIdentifier(value)) return false
  const binding = valueSymbol(value, provenance)
  const declaration = binding?.valueDeclaration
  return (
    declaration === release ||
    (immutableDeclaration(declaration) &&
      !!declaration.initializer &&
      unwrap(declaration.initializer) === release)
  )
}

function cannotFallThrough(statement: ts.Statement | undefined): boolean {
  if (!statement) return false
  if (ts.isReturnStatement(statement) || ts.isThrowStatement(statement)) return true
  if (ts.isBlock(statement)) return cannotFallThrough(statement.statements.at(-1))
  if (ts.isIfStatement(statement)) {
    return cannotFallThrough(statement.thenStatement) && cannotFallThrough(statement.elseStatement)
  }
  if (ts.isTryStatement(statement) && statement.catchClause && !statement.finallyBlock) {
    return cannotFallThrough(statement.tryBlock) && cannotFallThrough(statement.catchClause.block)
  }
  return false
}

/** The finite driver may return one fresh data record and give that record to its inverse on failure. */
function returnedLease(
  acquire: Callback,
  release: Callback,
  provenance: NativeProvenance,
): ts.ObjectLiteralExpression | undefined {
  const body = acquire.body
  if (!body) return
  let result: ts.Expression | undefined
  if (ts.isBlock(body)) {
    const returns: ts.ReturnStatement[] = []
    immediateNodes(body, (node) => {
      if (ts.isReturnStatement(node)) returns.push(node)
    })
    if (returns.length !== 1 || !cannotFallThrough(body.statements.at(-1))) return
    result = returns[0].expression
  } else result = body
  const value = result && unwrap(result)
  if (!value) return
  if (ts.isObjectLiteralExpression(value) && dataRecord(value)) return value
  if (!ts.isIdentifier(value) || !ts.isBlock(body)) return
  const binding = valueSymbol(value, provenance)
  const declaration = binding?.valueDeclaration
  if (!immutableDeclaration(declaration)) return
  const initial = precedingConst(declaration, value)?.initializer
  const record = initial && unwrap(initial)
  if (
    !binding ||
    binding.declarations?.length !== 1 ||
    !record ||
    !ts.isObjectLiteralExpression(record) ||
    !dataRecord(record) ||
    !blockIn(declaration, body) ||
    !bindingsAreStable(body, new Set([binding]), provenance)
  )
    return
  const acquireBody = body
  const leaseName = declaration.name
  // The lease itself may be named only in the return or in the catch's paired compensation.
  function visit(node: ts.Node): true | undefined {
    if (ts.isTypeNode(node)) return
    if (
      node !== leaseName &&
      node !== value &&
      ts.isIdentifier(node) &&
      valueSymbol(node, provenance) === binding
    ) {
      const call = node.parent
      if (
        !ts.isCallExpression(call) ||
        ts.isOptionalChain(call) ||
        call.arguments.length !== 1 ||
        call.arguments[0] !== node ||
        !sameRelease(call.expression, release, provenance)
      )
        return true
      const expression = ts.isAwaitExpression(call.parent) ? call.parent : call
      const statement = expression.parent
      if (
        !ts.isExpressionStatement(statement) ||
        !ts.isBlock(statement.parent) ||
        !ts.isCatchClause(statement.parent.parent) ||
        statement.parent.statements.length !== 2 ||
        statement.parent.statements[0] !== statement ||
        !ts.isThrowStatement(statement.parent.statements[1])
      )
        return true
      if (!blockIn(statement, acquireBody)) return true
    }
    return ts.forEachChild(node, visit)
  }
  if (!visit(body)) return record
}

function directStatement(
  expression: ts.Expression,
  body: ts.Block,
  mode: 'call' | 'await',
): ts.Statement | undefined {
  let value = expression
  while (ts.isExpression(value.parent) && unwrap(value.parent) === expression) value = value.parent
  if (mode === 'await') {
    if (!ts.isAwaitExpression(value.parent)) return
    const awaited = value.parent
    value = awaited
    while (ts.isExpression(value.parent) && unwrap(value.parent) === awaited) value = value.parent
    if (ts.isVariableDeclaration(value.parent) && immutableDeclaration(value.parent)) {
      const declarations = value.parent.parent
      const statement = declarations.parent
      if (
        ts.isVariableDeclarationList(declarations) &&
        declarations.declarations.length === 1 &&
        value.parent.initializer === value &&
        ts.isVariableStatement(statement) &&
        statement.parent === body
      )
        return statement
    }
  }
  if (ts.isExpressionStatement(value.parent) && value.parent.parent === body) return value.parent
}

function declaredServices(
  component: ts.CallExpression,
  syntax: Syntax,
): ReadonlySet<ts.CallExpression> {
  const declared = dataRecord(component.arguments[0])
  const allowed = new Set<ts.CallExpression>()
  for (const field of ['exports', 'provides']) {
    const expression = declared?.get(field)
    const list = expression && unwrap(expression)
    if (!list || !ts.isArrayLiteralExpression(list)) continue
    for (const item of list.elements) {
      const value = unwrap(item)
      const service = syntax.singleton(dataRecord(value)?.get('service') ?? value)
      if (service) allowed.add(service)
    }
  }
  return allowed
}

function startupRoutes(
  component: ts.CallExpression,
  activation: Callback,
  site: ts.CallExpression,
  syntax: Syntax,
  provenance: NativeProvenance,
): JellyStartupFlow | string {
  const active = activation.body
  const callback = site.arguments.length === 1 ? syntax.callback(site.arguments[0]) : undefined
  const body = callback?.body
  const scope = callback?.parameters[0]
  if (
    !active ||
    !ts.isBlock(active) ||
    !directStatement(site, active, 'call') ||
    !callback ||
    ('asteriskToken' in callback && callback.asteriskToken) ||
    !body ||
    !ts.isBlock(body) ||
    !scope ||
    callback.parameters.length !== 1 ||
    !ordinaryParameters(callback.parameters) ||
    !ts.isIdentifier(scope.name)
  )
    return 'Expected a direct authored startup callback with one exact scope formal.'
  const binding = valueSymbol(scope.name, provenance)
  if (
    binding?.valueDeclaration !== scope ||
    binding.declarations?.length !== 1 ||
    !bindingsAreStable(body, new Set([binding]), provenance)
  )
    return 'Could not authenticate the unchanged startup scope.'
  const startupBody = body
  const activationBody = active
  const startupScope = scope
  const immediate = new Set<ts.Node>()
  immediateNodes(body, (node) => immediate.add(node))
  const drivers: JellyStartupFlow['drivers'][number][] = []
  const provisions: NonNullable<JellyStartupFlow['provisions']>[number][] = []
  const allowed = declaredServices(component, syntax)
  const provided = new Set<ts.CallExpression>()
  let provisionSeen = false
  let gap: string | undefined
  function visit(node: ts.Node): void {
    if (gap || ts.isTypeNode(node)) return
    if (immediate.has(node) && ts.isReturnStatement(node)) {
      gap = 'The startup callback can return before traversing its entire source route.'
      return
    }
    if (ts.isIdentifier(node) && valueSymbol(node, provenance) === binding) {
      const access = node.parent
      const member = ts.isExpression(access) && staticMember(access)
      if (!member || member.base !== node || !immediate.has(access)) {
        gap = 'The startup scope escapes the direct callback route.'
        return
      }
      if (member.key === 'signal') return
      const call = access.parent
      if (
        !ts.isCallExpression(call) ||
        call.expression !== access ||
        !immediate.has(call) ||
        ts.isOptionalChain(call) ||
        call.arguments.some(ts.isSpreadElement)
      ) {
        gap = 'Expected a direct authentic call on the startup scope.'
        return
      }
      const method =
        syntax.fromScope(call, startupScope, 'StartupScope') ??
        syntax.fromScope(call, startupScope, 'ActivationScope')
      if (method === 'acquire') {
        const pair =
          call.arguments.length === 1 &&
          ownDriver(call.arguments[0], activationBody, startupBody, provenance)
        const lease = pair && returnedLease(pair.acquire, pair.release, provenance)
        if (provisionSeen || !directStatement(call, startupBody, 'await') || !pair || !lease) {
          gap = 'Expected an awaited startup acquisition with an exact own driver and fresh lease.'
          return
        }
        drivers.push({
          site: jellySourceSpan(call),
          acquire: jellySourceSpan(pair.acquire),
          release: jellySourceSpan(pair.release),
          lease: jellySourceSpan(lease),
        })
      } else if (method === 'provide') {
        const service = call.arguments[0] && syntax.singleton(call.arguments[0])
        if (
          !drivers.length ||
          !service ||
          !allowed.has(service) ||
          provided.has(service) ||
          !directStatement(call, startupBody, 'call')
        ) {
          gap =
            'Expected a direct provision of one exact declared service after its awaited acquisitions.'
          return
        }
        provisionSeen = true
        provided.add(service)
        provisions.push({ site: jellySourceSpan(call), service: jellySourceSpan(service) })
      } else if (method !== 'read' && method !== 'implement') {
        gap = 'The startup scope member is outside the authenticated source profile.'
      }
      return
    }
    ts.forEachChild(node, visit)
  }
  visit(body)
  if (gap) return gap
  if (!drivers.length) return 'No authenticated startup acquisition was found in this callback.'
  return {
    component: jellySourceSpan(component),
    activation: jellySourceSpan(activation),
    site: jellySourceSpan(site),
    entry: jellySourceSpan(callback),
    drivers,
    provisions,
  }
}

function demandsFor(flow: JellyStartupFlow): readonly StartupDemand[] {
  const { site, component, activation, entry, drivers, provisions } = flow
  const callers = [site, entry]
  return [
    {
      site,
      callers: [component, activation],
      relation: 'startup-task',
      evidence: { kind: 'known', target: entry },
    },
    ...drivers.flatMap(({ site, acquire, release, lease }): StartupDemand[] => [
      { site, callers, relation: 'startup-acquire', evidence: { kind: 'known', target: acquire } },
      {
        site,
        callers: [...callers, acquire],
        relation: 'startup-release',
        evidence: { kind: 'known', target: release, lease },
      },
    ]),
    ...(provisions ?? []).map(({ site, service }): StartupDemand => ({
      site,
      callers,
      relation: 'startup-provision',
      evidence: { kind: 'known', target: service },
    })),
  ]
}

/** Extract independent finite demands from the actual ActivationScope and StartupScope origins. */
export function inspectStartupCoverage(program: ts.Program): {
  readonly demands: readonly StartupDemand[]
  readonly startups: readonly StartupSource[]
  readonly flows: readonly JellyStartupFlow[]
} {
  const syntax = effectDeclarations(program)
  const provenance = new NativeProvenance(program.getTypeChecker())
  const startups: StartupSource[] = []
  const flows: JellyStartupFlow[] = []
  function visit(node: ts.Node): void {
    if (ts.isCallExpression(node)) {
      const activation = syntax.componentBody(node)
      const scope = activation?.parameters[0]
      if (activation?.body && scope) {
        immediateNodes(activation.body, (call) => {
          if (
            !ts.isCallExpression(call) ||
            syntax.fromScope(call, scope, 'ActivationScope') !== 'start'
          )
            return
          const source = startupRoutes(node, activation, call, syntax, provenance)
          if (typeof source === 'string') {
            const site = jellySourceSpan(call)
            startups.push({
              site,
              reason: source,
              demands: [
                {
                  site,
                  callers: [],
                  relation: 'startup-task',
                  evidence: { kind: 'open', reason: source },
                },
              ],
            })
          } else {
            startups.push({ site: source.site, flow: source, demands: demandsFor(source) })
            flows.push(source)
          }
        })
      }
    }
    ts.forEachChild(node, visit)
  }
  for (const source of program.getSourceFiles()) {
    if (!source.isDeclarationFile && !program.isSourceFileFromExternalLibrary(source)) visit(source)
  }
  return { demands: startups.flatMap(({ demands }) => demands), startups, flows }
}

function exactEvidence(
  retained: JellyCoverageEvidence | undefined,
  expected: JellyCoverageEvidence,
): boolean {
  return (
    retained?.kind === 'known' &&
    expected.kind === 'known' &&
    jellySpanKey(retained.target) === jellySpanKey(expected.target) &&
    (retained.lease && jellySpanKey(retained.lease)) ===
      (expected.lease && jellySpanKey(expected.lease)) &&
    retained.member === expected.member
  )
}

/** Certify the selected source route under explicit runtime and promise premises. */
export function refineStartups(
  startups: readonly StartupSource[],
  coverage: JellyCoverageAudit,
): readonly StartupRefinement[] {
  const audited = new Map(coverage.slots.map((slot) => [jellySlotKey(slot), slot]))
  return startups.map((source) => {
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
      !source.flow.drivers.length ||
      !facts.length ||
      source.demands.length !== facts.length ||
      new Set(source.demands.map(jellySlotKey)).size !== source.demands.length ||
      jellySpanKey(source.site) !== jellySpanKey(source.flow.site) ||
      !facts.every(
        (fact, index) =>
          jellySlotKey(fact) === jellySlotKey(source.demands[index]) &&
          exactEvidence(source.demands[index].evidence, fact.evidence),
      )
    )
      return { source, slots, verdict: 'unknown', missing: 'source' }
    const gap = slots.find(({ status }) => status === 'unknown')
    if (gap) return { source, slots, verdict: 'unknown', missing: gap.kind }
    return {
      source,
      slots,
      verdict: 'verified',
      conditionalOn: 'runtime-admits-exact-startup',
      assumptions: startupAssumptions,
    }
  })
}
