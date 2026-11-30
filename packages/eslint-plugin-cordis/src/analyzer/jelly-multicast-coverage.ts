import ts from 'typescript'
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
import { runtimeClassBase, staticMember } from './lifecycle-value-flow.js'
import { propertyName } from './resource-driver-source.js'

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

function fields(input: ts.Expression | undefined): ReadonlyMap<string, ts.Expression> | undefined {
  const value = input && unwrap(input)
  if (!value || !ts.isObjectLiteralExpression(value)) return
  const result = new Map<string, ts.Expression>()
  for (const field of value.properties) {
    const name = propertyName(field.name)
    if (
      !ts.isPropertyAssignment(field) ||
      name === undefined ||
      name === '__proto__' ||
      result.has(name)
    ) {
      return
    }
    result.set(name, field.initializer)
  }
  return result
}

function declared(
  component: ts.CallExpression,
  root: ts.CallExpression,
  syntax: Syntax,
  names: readonly string[],
): boolean {
  const metadata = fields(component.arguments[0])
  return names.some((name) => {
    const initializer = metadata?.get(name)
    const list = initializer && unwrap(initializer)
    return (
      !!list &&
      ts.isArrayLiteralExpression(list) &&
      list.elements.some((expression) => syntax.singleton(expression) === root)
    )
  })
}

function exactMember(
  call: ts.CallExpression,
  expected: 'self' | 'use',
  scope: ts.ParameterDeclaration,
  syntax: Syntax,
) {
  const head = staticMember(unwrap(call.expression))
  const receiver = head && unwrap(head.base)
  if (!head || !receiver || !ts.isCallExpression(receiver) || receiver.arguments.length !== 1) return
  const phase = expected === 'self' ? 'ProviderScope' : 'ActivationScope'
  if (syntax.fromScope(receiver, scope, phase) !== expected) return
  const reference = receiver.arguments[0]
  const definition = syntax.singleton(reference)
  const service = syntax.valueCall(reference)
  const descriptor = definition && syntax.kind(definition)
  if (
    !definition ||
    !service ||
    typeof descriptor !== 'object' ||
    descriptor.projection ||
    descriptor.registrations.get(head.key) !== 'multicast'
  )
    return
  return { member: head.key, use: receiver, definition, service }
}

function arrow(input: ts.Expression | undefined): ts.ArrowFunction | undefined {
  const value = input && unwrap(input)
  if (value && ts.isArrowFunction(value)) return value
}

/** Match the authored provider and independently owned registration sites.
 * A route says what flows if its listeners are admitted. It says nothing about
 * the complete audience or termination of any listener. */
export function inspectMulticastCoverage(program: ts.Program) {
  const syntax = effectDeclarations(program)
  const listeners = new Map<ts.CallExpression, Map<string, Registration[]>>()
  const routes: { definition: ts.CallExpression; flow: JellyMulticastFlow }[] = []

  function inspect(component: ts.CallExpression): void {
    const activation = arrow(component.arguments[1])
    const scope = activation?.parameters[0]
    if (!activation || !scope || syntax.componentBody(component) !== activation) return

    for (const call of calls(activation.body)) {
      const member = exactMember(call, 'use', scope, syntax)
      const entry = arrow(call.arguments[0])
      if (
        member &&
        call.arguments.length === 1 &&
        entry &&
        syntax.protocolRegistration(call) &&
        declared(component, member.definition, syntax, ['requires', 'optional'])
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
        })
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
        if (!reference || !declared(component, reference, syntax, ['provides', 'exports'])) continue
        const implementations = fields(provision.arguments[1])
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
            const access = exactMember(delivery, 'self', providerScope, syntax)
            if (!access || access.definition !== reference || delivery.arguments.length !== 1) continue
            routes.push({
              definition: reference,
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

  function visit(node: ts.Node): void {
    if (ts.isTypeNode(node)) {
      const base = runtimeClassBase(node)
      if (base) visit(base)
      return
    }
    if (ts.isCallExpression(node)) inspect(node)
    ts.forEachChild(node, visit)
  }

  for (const source of program.getSourceFiles()) {
    if (!source.isDeclarationFile && !program.isSourceFileFromExternalLibrary(source)) visit(source)
  }

  const multicasts = routes.map(({ definition, flow: route }): Source => {
    const registrations = listeners.get(definition)?.get(route.member)
    if (!registrations?.length) {
      const reason = 'No exact authored listener for this multicast route is available.'
      return {
        site: route.site,
        reason,
        demands: [
          {
            site: route.site,
            callers: [],
            relation: 'multicast-dispatch',
            evidence: { kind: 'open', reason },
          },
        ],
      }
    }
    const flow = { ...route, registrations }
    return { site: flow.site, flow, demands: demandsFor(flow) }
  })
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
