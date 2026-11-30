import { realpathSync } from 'node:fs'
import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { immediateNodes, unwrap } from './effects-reachability.js'
import { effectDeclarations } from './effects-source.js'
import {
  jellySlotKey,
  jellySourceSpan,
  jellySpanKey,
  multicastCallerPath,
  type JellyCoverageAudit,
  type JellyCoverageDemand,
  type JellyCoverageEvidence,
} from './jelly-coverage.js'
import type { JellySourceSpan } from './jelly-engine.js'
import type { JellyMulticastFlow } from './jelly-multicast-engine.js'
import {
  childDispatchPaths,
  dataFields,
  declaresService,
  directCall,
  moduleClosure,
  plainCall,
  visitTree,
} from './jelly-source-structure.js'
import { FixedSourceFunctions, staticMember } from './lifecycle-value-flow.js'
import { ordinaryParameters } from './native-file-release.js'
import { NativeProvenance } from './native-provenance.js'

type Syntax = ReturnType<typeof effectDeclarations>
type Role = 'multicast-registration' | 'multicast-dispatch'
type Demand = JellyCoverageDemand & { readonly relation: Role }
type Registration = JellyMulticastFlow['registrations'][number]
type Source = {
  readonly site: JellySourceSpan
  readonly demands: readonly Demand[]
} & ({ readonly flow: JellyMulticastFlow } | { readonly reason: string })

export type MulticastRefinement = {
  readonly source: Source
  readonly slots: readonly {
    readonly kind: Role
    readonly status: 'covered' | 'unknown'
    readonly demand: Demand
  }[]
} & (
  | {
      readonly verdict: 'verified'
      readonly conditionalOn: 'runtime-admits-exact-multicast-listeners'
      readonly assumptions: readonly ['exact-cordis-api', 'runtime-admits-exact-multicast-listeners']
    }
  | { readonly verdict: 'unknown'; readonly missing: 'source' | Role }
)

function calls(root: ts.Node): readonly ts.CallExpression[] {
  const result: ts.CallExpression[] = []
  immediateNodes(root, (node) => {
    if (
      ts.isCallExpression(node) &&
      !ts.isOptionalChain(node) &&
      !node.arguments.some(ts.isSpreadElement)
    ) {
      result.push(node)
    }
  })
  return result
}

function memberAccess(
  call: ts.CallExpression,
  scope: ts.ParameterDeclaration,
  phase: 'ActivationScope' | 'CallScope' | 'ProviderScope',
  syntax: Syntax,
) {
  const head = staticMember(unwrap(call.expression))
  const use = head && directCall(head.base)
  const input = use?.arguments[0]
  if (
    !head ||
    !use ||
    !input ||
    use.arguments.length !== 1 ||
    syntax.fromScope(use, scope, phase) !== (phase === 'ProviderScope' ? 'self' : 'use')
  )
    return
  const reference = syntax.singleton(input)
  const projection = reference && syntax.projection(reference)
  const definition = projection?.base ?? reference
  const serviceInput = projection && reference ? reference.arguments[0] : input
  const service = serviceInput && syntax.valueCall(serviceInput)
  const descriptor = definition && syntax.kind(definition)
  if (!reference || !definition || !service || typeof descriptor !== 'object' || descriptor.projection)
    return
  const member = head.key
  const kind = descriptor.registrations.get(member)
  const allowed = phase === 'ActivationScope' ? projection?.activate : projection?.invoke
  return {
    member,
    kind,
    use,
    reference,
    definition,
    service,
    projection: projection && reference,
    granted: !projection || !!allowed?.includes(member),
  }
}

function arrow(input: ts.Expression | undefined): ts.ArrowFunction | undefined {
  const value = input && unwrap(input)
  if (value && ts.isArrowFunction(value)) return value
}

type Draft = {
  readonly definition: ts.CallExpression
  readonly source: ts.SourceFile
  readonly flow: JellyMulticastFlow
}
type ProjectedFlow = Extract<JellyMulticastFlow, { publisher: object }>
type Publisher = ProjectedFlow['publisher']

/** Match authored listeners to an exact invocation route. Coverage of these
 * candidates is conditional on physical admission of those listeners. */
export function inspectMulticastCoverage(program: ts.Program, entry?: string) {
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
  const selectedEntry = entryFile ? moduleClosure(entryFile, provenance.checker, authored) : undefined
  const closureCache = new Map<ts.SourceFile, ReadonlySet<ts.SourceFile>>()
  const selectedFrom = (source: ts.SourceFile): ReadonlySet<ts.SourceFile> => {
    if (selectedEntry) return selectedEntry
    const existing = closureCache.get(source)
    if (existing) return existing
    const closure = moduleClosure(source, provenance.checker, authored)
    closureCache.set(source, closure)
    return closure
  }
  const listeners = new Map<ts.CallExpression, Map<string, Registration[]>>()
  const routes: Draft[] = []
  const unsupported = new Map<ts.CallExpression, string>()

  function inspectPublisher(
    root: Publisher['root'],
    owner: ts.CallExpression,
    frame: Callback,
    scope: ts.ParameterDeclaration,
    scopes: Publisher['scopes'],
  ): void {
    if (!frame.body) return
    let paths: ReturnType<typeof childDispatchPaths> = new Map()
    try {
      paths = childDispatchPaths(frame.body, functions)
    } catch (error) {
      if (error !== budgetExhausted) throw error
    }

    visitTree(frame.body, (node) => {
      if (!ts.isCallExpression(node)) return
      const access = memberAccess(node, scope, 'CallScope', syntax)
      if (access?.kind !== 'multicast') return
      const path = paths.get(node)
      if (
        !path ||
        path.length > 1 ||
        !access.projection ||
        !access.granted ||
        !declaresService(owner, access.reference, syntax) ||
        !plainCall(node) ||
        node.arguments.length !== 1
      ) {
        unsupported.set(
          node,
          'Expected an exact invocation projection and a supported publisher scope or helper port.',
        )
        return
      }
      const [port] = path
      routes.push({
        definition: access.definition,
        source: node.getSourceFile(),
        flow: {
          site: jellySourceSpan(node),
          service: jellySourceSpan(access.service),
          definition: jellySourceSpan(access.definition),
          member: access.member,
          publisher: {
            root,
            scopes,
            context: jellySourceSpan(port?.callback ?? frame),
            use: jellySourceSpan(access.use),
            projection: jellySourceSpan(access.projection),
            ...(port && {
              port: {
                call: jellySourceSpan(port.call),
                helper: jellySourceSpan(port.helper),
                methodCall: jellySourceSpan(port.methodCall),
              },
            }),
          },
          registrations: [],
        },
      })
    })
    for (const call of calls(frame.body)) {
      if (call.arguments.length !== 1 || syntax.fromScope(call, scope, 'CallScope') !== 'withScope')
        continue
      const child = arrow(call.arguments[0])
      const [parameter] = child?.parameters ?? []
      if (!child || !parameter || child.parameters.length !== 1 || !ordinaryParameters([parameter]))
        continue
      inspectPublisher(root, owner, child, parameter, [
        ...scopes,
        { site: jellySourceSpan(call), entry: jellySourceSpan(child) },
      ])
    }
  }

  function inspect(component: ts.CallExpression): void {
    const activation = arrow(component.arguments[1])
    const scope = activation?.parameters[0]
    if (!activation || !scope || syntax.componentBody(component) !== activation) return

    for (const call of calls(activation.body)) {
      const member = memberAccess(call, scope, 'ActivationScope', syntax)
      const entry = arrow(call.arguments[0])
      if (
        member?.kind === 'multicast' &&
        member.granted &&
        call.arguments.length === 1 &&
        entry &&
        syntax.protocolRegistration(call) === 'multicast' &&
        declaresService(component, member.reference, syntax, [
          'requires',
          'optional',
          'provides',
          'exports',
        ])
      ) {
        let members = listeners.get(member.definition)
        if (!members) listeners.set(member.definition, (members = new Map()))
        let registrations = members.get(member.member)
        if (!registrations) members.set(member.member, (registrations = []))
        registrations.push({
          component: jellySourceSpan(component),
          activation: jellySourceSpan(activation),
          site: jellySourceSpan(call),
          entry: jellySourceSpan(entry),
          use: jellySourceSpan(member.use),
          ...(member.projection && { projection: jellySourceSpan(member.projection) }),
        })
      }
      if (
        (member?.kind === 'callback' || member?.kind === 'projected') &&
        !member.projection &&
        syntax.handlerEntry(call, scope)?.callback === entry &&
        syntax.protocolRegistration(call) === 'callback' &&
        entry &&
        entry.parameters.length === 2 &&
        ordinaryParameters(entry.parameters) &&
        declaresService(component, member.reference, syntax, [
          'requires',
          'optional',
          'provides',
          'exports',
        ])
      ) {
        inspectPublisher(
          {
            component: jellySourceSpan(component),
            activation: jellySourceSpan(activation),
            site: jellySourceSpan(call),
            entry: jellySourceSpan(entry),
            use: jellySourceSpan(member.use),
            service: jellySourceSpan(member.service),
            definition: jellySourceSpan(member.definition),
            member: member.member,
          },
          component,
          entry,
          entry.parameters[1],
          [],
        )
      }
      if (call.arguments.length !== 1 || syntax.fromScope(call, scope, 'ActivationScope') !== 'start')
        continue
      const startupEntry = arrow(call.arguments[0])
      const startup = startupEntry?.parameters[0]
      if (!startupEntry || !startup) continue
      const startupMethod = (node: ts.CallExpression) =>
        syntax.fromScope(node, startup, 'StartupScope') ??
        syntax.fromScope(node, startup, 'ActivationScope')
      for (const provision of calls(startupEntry.body)) {
        if (provision.arguments.length !== 2 || startupMethod(provision) !== 'provide') continue
        const reference = syntax.singleton(provision.arguments[0])
        if (!reference || !declaresService(component, reference, syntax, ['provides', 'exports']))
          continue
        const implementations = dataFields(provision.arguments[1])
        if (!implementations) continue
        const definition = syntax.kind(reference)
        if (typeof definition !== 'object' || definition.projection) continue
        for (const [name, value] of implementations) {
          const implementation = unwrap(value)
          if (
            !definition.operations.has(name) ||
            !ts.isCallExpression(implementation) ||
            implementation.arguments.length !== 1 ||
            startupMethod(implementation) !== 'implement'
          )
            continue
          const entry = arrow(implementation.arguments[0])
          const providerScope = entry?.parameters[0]
          if (!entry || !providerScope) continue
          for (const delivery of calls(entry.body)) {
            const access = memberAccess(delivery, providerScope, 'ProviderScope', syntax)
            if (
              access?.kind !== 'multicast' ||
              access.projection ||
              access.definition !== reference ||
              delivery.arguments.length !== 1
            )
              continue
            routes.push({
              definition: reference,
              source: delivery.getSourceFile(),
              flow: {
                site: jellySourceSpan(delivery),
                self: jellySourceSpan(access.use),
                service: jellySourceSpan(access.service),
                definition: jellySourceSpan(access.definition),
                member: access.member,
                provider: {
                  component: jellySourceSpan(component),
                  activation: jellySourceSpan(activation),
                  startup: jellySourceSpan(call),
                  startupEntry: jellySourceSpan(startupEntry),
                  provision: jellySourceSpan(provision),
                  implementation: jellySourceSpan(implementation),
                  entry: jellySourceSpan(entry),
                  member: name,
                },
                registrations: [],
              },
            })
          }
        }
      }
    }
  }

  for (const source of authored) {
    if (selectedEntry && !selectedEntry.has(source)) continue
    visitTree(source, (node) => {
      if (ts.isCallExpression(node)) inspect(node)
    })
  }

  function unresolved(site: JellySourceSpan, reason: string): Source {
    return {
      site,
      reason,
      demands: [
        { site, callers: [], relation: 'multicast-dispatch', evidence: { kind: 'open', reason } },
      ],
    }
  }

  const multicasts = routes.map(({ definition, source, flow: route }): Source => {
    const reachable = selectedFrom(source)
    const files = new Set([...reachable].map((file) => realpathSync(file.fileName)))
    const registrations = listeners
      .get(definition)
      ?.get(route.member)
      ?.filter(({ site }) => files.has(site.file))
    if (!registrations?.length)
      return unresolved(route.site, 'No exact authored listener for this multicast route is available.')
    const flow = { ...route, registrations }
    return { site: flow.site, flow, demands: demandsFor(flow) }
  })
  const resolvedSites = new Set(multicasts.map(({ site }) => jellySpanKey(site)))
  for (const [node, reason] of unsupported) {
    const site = jellySourceSpan(node)
    if (!resolvedSites.has(jellySpanKey(site))) multicasts.push(unresolved(site, reason))
  }
  return {
    multicasts,
    flows: multicasts.flatMap((source) => ('flow' in source ? [source.flow] : [])),
    demands: multicasts.flatMap(({ demands }) => demands),
  }
}

function demandsFor(flow: JellyMulticastFlow): readonly Demand[] {
  return flow.registrations.flatMap((registration): Demand[] => {
    const callers = multicastCallerPath(flow, registration)
    const evidence = { kind: 'known', target: registration.entry, member: flow.member } as const
    return [
      {
        relation: 'multicast-registration',
        site: registration.site,
        callers,
        evidence,
      },
      {
        relation: 'multicast-dispatch',
        site: flow.site,
        callers,
        evidence,
      },
    ]
  })
}

function exact(left: JellyCoverageEvidence, right: JellyCoverageEvidence): boolean {
  return (
    left.kind === 'known' &&
    right.kind === 'known' &&
    left.member === right.member &&
    !left.lease &&
    !left.timer &&
    !left.middleware &&
    jellySpanKey(left.target) === jellySpanKey(right.target)
  )
}

export function refineMulticasts(
  sources: readonly Source[],
  audit: JellyCoverageAudit,
): readonly MulticastRefinement[] {
  const coverage = new Map(audit.slots.map((slot) => [jellySlotKey(slot), slot]))
  return sources.map((source) => {
    const slots = source.demands.map((demand) => {
      const row = coverage.get(jellySlotKey(demand))
      const covered =
        !audit.engineIncomplete &&
        row?.status === 'covered' &&
        row.required.length === 1 &&
        row.retained.length === 1 &&
        exact(row.required[0], demand.evidence) &&
        exact(row.retained[0], demand.evidence)
      return { kind: demand.relation, demand, status: covered ? 'covered' : 'unknown' } as const
    })
    const expected = 'flow' in source ? demandsFor(source.flow) : []
    if (
      !('flow' in source) ||
      !expected.length ||
      jellySpanKey(source.site) !== jellySpanKey(source.flow.site) ||
      expected.length !== source.demands.length ||
      new Set(source.demands.map(jellySlotKey)).size !== expected.length ||
      !expected.every(
        (demand, index) =>
          jellySlotKey(demand) === jellySlotKey(source.demands[index]) &&
          exact(source.demands[index].evidence, demand.evidence),
      )
    )
      return { source, slots, verdict: 'unknown', missing: 'source' }
    const missing = slots.find(({ status }) => status === 'unknown')
    if (missing) return { source, slots, verdict: 'unknown', missing: missing.kind }
    return {
      source,
      slots,
      verdict: 'verified',
      conditionalOn: 'runtime-admits-exact-multicast-listeners',
      assumptions: ['exact-cordis-api', 'runtime-admits-exact-multicast-listeners'],
    }
  })
}
