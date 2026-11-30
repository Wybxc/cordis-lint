import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { bindingsAreStable, immediateNodes, unwrap } from './effects-reachability.js'
import { analyzeEffectsSource, effectDeclarations } from './effects-source.js'
import {
  jellySlotKey,
  jellySourceSpan,
  jellySpanKey,
  type JellyCoverageAudit,
  type JellyCoverageDemand,
  type JellyCoverageEvidence,
} from './jelly-coverage.js'
import type { JellySourceSpan } from './jelly-engine.js'
import { NativeProvenance } from './native-provenance.js'
import type { AnalysisLocation, DirectEffectObligation } from './report.js'

type PublicationRelation = 'derivation-build' | 'publication-scope' | 'publication-operation'

type PublicationDemand = JellyCoverageDemand & { readonly relation: PublicationRelation }

export interface PublicationSource {
  readonly site: JellySourceSpan
  readonly demands: readonly PublicationDemand[]
  readonly ownership?: DirectEffectObligation
  readonly derivation?: DirectEffectObligation
  readonly reason?: string
}

const publicationAssumptions = Object.freeze([
  'non-thenable-fresh-operation-record',
  'standard-promise-and-descriptor-semantics',
] as const)

/**
 * An exact admitted publication includes the runtime snapshot of the authored
 * own method descriptors. Standard promise and prototype behavior must preserve
 * those descriptors, including non-thenability through the prototype chain.
 */
export type PublicationRefinement = {
  readonly source: PublicationSource
  readonly slots: readonly {
    readonly kind: PublicationRelation
    readonly status: 'covered' | 'unknown'
    readonly demand: PublicationDemand
  }[]
} & (
  | {
      readonly verdict: 'verified'
      readonly conditionalOn: 'admitted-exact-publication'
      readonly assumptions: typeof publicationAssumptions
    }
  | { readonly verdict: 'unknown'; readonly missing: 'source' | PublicationRelation }
)

type Derivation = { readonly site: ts.CallExpression; readonly builder?: Callback }
type Lease = {
  readonly site: ts.CallExpression
  readonly callback?: Callback
  readonly service?: ts.CallExpression
  readonly projection?: ReadonlySet<string>
}

function at(node: ts.Node, location: AnalysisLocation): boolean {
  const source = node.getSourceFile()
  const begin = source.getLineAndCharacterOfPosition(node.getStart(source))
  const end = source.getLineAndCharacterOfPosition(node.getEnd())
  return (
    location.file === source.fileName &&
    location.line === begin.line + 1 &&
    location.column === begin.character + 1 &&
    location.endLine === end.line + 1 &&
    location.endColumn === end.character + 1
  )
}

function openSource(site: JellySourceSpan, reason: string): PublicationSource {
  return {
    site,
    reason,
    demands: [{ site, callers: [], relation: 'publication-scope', evidence: { kind: 'open', reason } }],
  }
}

function fromLocation(program: ts.Program, location: AnalysisLocation): JellySourceSpan | undefined {
  const { file, line, column, endLine, endColumn } = location
  const source = file && program.getSourceFile(file)
  if (!source || !line || !column || !endLine || !endColumn) return
  return {
    ...jellySourceSpan(source),
    start: source.getPositionOfLineAndCharacter(line - 1, column - 1),
    end: source.getPositionOfLineAndCharacter(endLine - 1, endColumn - 1),
  }
}

/** Check a single own operation record on every normal return of the supported builder. */
function operationRecord(builder: Callback) {
  if (!builder.body) return
  let result: ts.Expression | undefined
  if (ts.isBlock(builder.body)) {
    const statements = builder.body.statements
    const last = statements.at(-1)
    if (!last || !ts.isReturnStatement(last)) return
    if (
      statements
        .slice(0, -1)
        .some(
          (statement) =>
            !(
              (ts.isVariableStatement(statement) &&
                statement.declarationList.flags & ts.NodeFlags.Const) ||
              (ts.isIfStatement(statement) &&
                !statement.elseStatement &&
                ts.isThrowStatement(statement.thenStatement))
            ),
        )
    )
      return
    result = last.expression
  } else {
    result = builder.body
  }
  const record = result && unwrap(result)
  if (!record || !ts.isObjectLiteralExpression(record)) return
  const methods = new Map<string, Callback>()
  for (const property of record.properties) {
    const name = property.name
    if (!name || !(ts.isIdentifier(name) || ts.isStringLiteral(name))) return
    const member = name.text
    if (member === '__proto__' || member === 'then' || methods.has(member)) return
    const value = ts.isPropertyAssignment(property) ? unwrap(property.initializer) : property
    if (!ts.isMethodDeclaration(value) && !ts.isArrowFunction(value) && !ts.isFunctionExpression(value))
      return
    if (!value.body || ('asteriskToken' in value && value.asteriskToken)) return
    methods.set(member, value)
  }
  return { record, methods }
}

/** Each use of the selected operations is a direct owned member call in this callback. */
function memberUses(callback: Callback, provenance: NativeProvenance) {
  const [parameter] = callback.parameters
  if (!callback.body || !parameter || !ts.isIdentifier(parameter.name)) return
  const binding = provenance.symbol(parameter.name)
  if (!binding || !bindingsAreStable(callback.body, new Set([binding]), provenance)) return
  const immediate = new Set<ts.CallExpression>()
  immediateNodes(callback.body, (node) => {
    if (ts.isCallExpression(node)) immediate.add(node)
  })
  const uses: { site: ts.CallExpression; member: string }[] = []
  function walk(node: ts.Node): boolean {
    if (ts.isTypeNode(node)) return true
    if (
      ts.isShorthandPropertyAssignment(node) &&
      provenance.checker.getShorthandAssignmentValueSymbol(node) === binding
    )
      return false
    if (ts.isIdentifier(node) && provenance.symbol(node) === binding) {
      const access = node.parent
      const call = access.parent
      if (
        !ts.isPropertyAccessExpression(access) ||
        access.expression !== node ||
        access.questionDotToken ||
        !ts.isCallExpression(call) ||
        call.expression !== access ||
        !immediate.has(call) ||
        ts.isOptionalChain(call) ||
        call.arguments.some(ts.isSpreadElement)
      )
        return false
      uses.push({ site: call, member: access.name.text })
    }
    return ts.forEachChild(node, (child) => (!walk(child) ? true : undefined)) === undefined
  }
  return walk(callback.body) && uses.length ? uses : undefined
}

/** Recover source obligations without consuming the framework model or Jelly's candidate graph. */
export function inspectPublicationCoverage(program: ts.Program): {
  readonly demands: readonly PublicationDemand[]
  readonly publications: readonly PublicationSource[]
} {
  const syntax = effectDeclarations(program)
  const provenance = new NativeProvenance(program.getTypeChecker())
  const producers = new Map<ts.CallExpression, Set<Derivation>>()
  const leases = new Map<ts.CallExpression, Lease>()
  const components = new Set<Callback>()
  const handlers = new Set<Callback>()
  function visit(node: ts.Node): void {
    if (ts.isCallExpression(node)) {
      const body = syntax.componentBody(node)
      const activation = body?.parameters[0]
      if (body?.body && activation && !components.has(body)) {
        components.add(body)
        immediateNodes(body.body, (candidate) => {
          if (!ts.isCallExpression(candidate)) return
          if (syntax.fromScope(candidate, activation, 'ActivationScope') === 'derive') {
            const output = candidate.arguments[1] && syntax.singleton(candidate.arguments[1])
            if (!output) return
            let entries = producers.get(output)
            if (!entries) producers.set(output, (entries = new Set()))
            entries.add({ site: candidate, builder: syntax.callback(candidate.arguments[2]) })
            return
          }
          const registration = syntax.handlerEntry(candidate, activation)
          const handler = registration?.callback
          const scope = registration && handler?.parameters[registration.scopeIndex]
          if (!handler?.body || !scope || handlers.has(handler)) return
          handlers.add(handler)
          immediateNodes(handler.body, (site) => {
            if (
              !ts.isCallExpression(site) ||
              syntax.fromScope(site, scope, 'CallScope') !== 'withPublication'
            )
              return
            const reference = site.arguments[0] && syntax.singleton(site.arguments[0])
            const projection = reference && syntax.projection(reference)
            leases.set(site, {
              site,
              callback: site.arguments.length === 2 ? syntax.callback(site.arguments[1]) : undefined,
              service: projection ? projection.base : reference,
              projection: projection && new Set(projection.invoke),
            })
          })
        })
      }
    }
    ts.forEachChild(node, visit)
  }
  const sources = program
    .getSourceFiles()
    .filter((source) => !source.isDeclarationFile && !program.isSourceFileFromExternalLibrary(source))
  for (const source of sources) visit(source)

  const facts = (site: ts.CallExpression) =>
    analyzeEffectsSource(program, site.getSourceFile()).obligations.filter(
      (fact): fact is DirectEffectObligation =>
        fact.kind === 'direct-effects' && fact.verdict === 'verified',
    )
  const publications = [...leases.values()].map(
    ({ site, callback, service, projection }): PublicationSource => {
      const publication = jellySourceSpan(site)
      const open = (reason: string) => openSource(publication, reason)
      const ownerships = facts(site).filter(
        ({ check, conditionalOn, evidence }) =>
          check === 'async-work-ownership' &&
          conditionalOn === 'admitted-invocation' &&
          evidence.kind === 'async-work-ownership' &&
          evidence.ownership === 'framework-publication' &&
          evidence.helpers.length === 0 &&
          at(site, evidence.site),
      )
      const [ownership] = ownerships
      if (ownerships.length !== 1 || !callback || !service)
        return open('The publication callback has no exact authored ownership and service binding.')
      const entries = producers.get(service)
      const [producer] = entries ?? []
      if (entries?.size !== 1 || !producer?.builder)
        return open('The publication has no unique supported derivation builder.')
      const derived = facts(producer.site).filter(
        (fact) => fact.check === 'derivation-authority' && at(producer.site, fact),
      )
      const [derivation] = derived
      const output = operationRecord(producer.builder)
      const calls = memberUses(callback, provenance)
      const shape = syntax.kind(service)
      if (derived.length !== 1 || !output || !calls || typeof shape !== 'object')
        return open('The derived operation record or the selected operations cannot be verified.')
      const producerSpan = jellySourceSpan(producer.site)
      const lease = jellySourceSpan(output.record)
      const operations: PublicationDemand[] = []
      for (const { site: operation, member } of calls) {
        const target = output.methods.get(member)
        if (!target || !shape.operations.has(member) || (projection && !projection.has(member)))
          return open('An operation is not bound to an own method of the permitted publication.')
        operations.push({
          site: jellySourceSpan(operation),
          callers: [publication, producerSpan],
          relation: 'publication-operation',
          evidence: { kind: 'known', target: jellySourceSpan(target), lease, member },
        })
      }
      return {
        site: publication,
        ownership,
        derivation,
        demands: [
          {
            site: producerSpan,
            callers: [],
            relation: 'derivation-build',
            evidence: { kind: 'known', target: jellySourceSpan(producer.builder) },
          },
          {
            site: publication,
            callers: [],
            relation: 'publication-scope',
            evidence: { kind: 'known', target: jellySourceSpan(callback) },
          },
          ...operations,
        ],
      }
    },
  )
  // Keep source-established publication work visible when this envelope cannot
  // authenticate its delivery path, such as an invocation through a helper.
  const origins = new Set(publications.map(({ site }) => jellySpanKey(site)))
  for (const source of sources) {
    for (const fact of analyzeEffectsSource(program, source).obligations) {
      if (
        fact.kind !== 'direct-effects' ||
        fact.evidence.kind !== 'async-work-ownership' ||
        fact.evidence.ownership !== 'framework-publication'
      )
        continue
      const site = fromLocation(program, fact.evidence.site) ?? jellySourceSpan(source)
      const key = jellySpanKey(site)
      if (origins.has(key)) continue
      origins.add(key)
      publications.push(
        openSource(site, 'The source publication is outside the exact direct-handler envelope.'),
      )
    }
  }
  return { publications, demands: publications.flatMap(({ demands }) => demands) }
}

function completeSource(source: PublicationSource): boolean {
  const { ownership, derivation, demands } = source
  const [produce, open, ...operations] = demands
  if (
    source.reason ||
    ownership?.verdict !== 'verified' ||
    ownership.conditionalOn !== 'admitted-invocation' ||
    ownership.evidence.kind !== 'async-work-ownership' ||
    ownership.evidence.ownership !== 'framework-publication' ||
    derivation?.verdict !== 'verified' ||
    derivation.evidence.kind !== 'static-effect-proof' ||
    derivation.evidence.fragment !== 'declared-derivation-observation' ||
    produce?.relation !== 'derivation-build' ||
    open?.relation !== 'publication-scope' ||
    produce.callers.length !== 0 ||
    open.callers.length !== 0 ||
    jellySpanKey(open.site) !== jellySpanKey(source.site) ||
    operations.length === 0
  )
    return false
  const first = operations[0].evidence
  if (first.kind !== 'known' || !first.lease) return false
  const publication = jellySpanKey(open.site)
  const producer = jellySpanKey(produce.site)
  const record = jellySpanKey(first.lease)
  return (
    new Set(demands.map(jellySlotKey)).size === demands.length &&
    operations.every(
      ({ relation, callers, evidence }) =>
        relation === 'publication-operation' &&
        callers.length === 2 &&
        jellySpanKey(callers[0]) === publication &&
        jellySpanKey(callers[1]) === producer &&
        evidence.kind === 'known' &&
        evidence.lease !== undefined &&
        typeof evidence.member === 'string' &&
        jellySpanKey(evidence.lease) === record,
    )
  )
}

function matchesEvidence(
  retained: JellyCoverageEvidence | undefined,
  demand: JellyCoverageEvidence,
): boolean {
  return (
    retained?.kind === 'known' &&
    demand.kind === 'known' &&
    jellySpanKey(retained.target) === jellySpanKey(demand.target) &&
    retained.member === demand.member &&
    (retained.lease && jellySpanKey(retained.lease)) === (demand.lease && jellySpanKey(demand.lease))
  )
}

/** Join source obligations and candidate coverage. Runtime binding is a separate premise. */
export function refinePublications(
  publications: readonly PublicationSource[],
  coverage: JellyCoverageAudit,
): readonly PublicationRefinement[] {
  const audited = new Map(coverage.slots.map((slot) => [jellySlotKey(slot), slot]))
  return publications.map((source) => {
    const slots = source.demands.map((demand) => {
      const row = audited.get(jellySlotKey(demand))
      const covered =
        !coverage.engineIncomplete &&
        row?.status === 'covered' &&
        row.required.length === 1 &&
        matchesEvidence(row.required[0], demand.evidence) &&
        row.retained.length === 1 &&
        matchesEvidence(row.retained[0], demand.evidence)
      return { kind: demand.relation, status: covered ? 'covered' : 'unknown', demand } as const
    })
    if (!completeSource(source)) return { source, slots, verdict: 'unknown', missing: 'source' }
    const first = slots.find(({ status }) => status === 'unknown')
    return first
      ? { source, slots, verdict: 'unknown', missing: first.kind }
      : {
          source,
          slots,
          verdict: 'verified',
          conditionalOn: 'admitted-exact-publication',
          assumptions: publicationAssumptions,
        }
  })
}
