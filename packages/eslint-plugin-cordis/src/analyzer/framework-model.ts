import { createHash } from 'node:crypto'
import { realpathSync } from 'node:fs'
import { resolve } from 'node:path'
import ts from 'typescript'
import type { Callback, ProtocolShape } from './effects-fragment.js'
import { immediateNodes, unwrap } from './effects-reachability.js'
import { effectDeclarations } from './effects-source.js'
import { joinsCallback } from './joined-callback.js'
import { inlineResourceDriver } from './native-file-release.js'
import { NativeProvenance } from './native-provenance.js'
import { parseProject } from './project.js'

/** Canonical module identity and UTF-16 half-open offsets in the authored source. */
export interface FrameworkSourceSpan {
  readonly file: string
  readonly start: number
  readonly end: number
}

type Phase = 'ActivationScope' | 'StartupScope' | 'DerivationScope' | 'CallScope' | 'ProviderScope'

type BoundaryKind =
  | 'activation'
  | 'provider'
  | 'registered-callback'
  | 'multicast-listener'
  | 'middleware'
  | 'startup'
  | 'derivation'
  | 'child-scope'
  | 'publication'
  | 'publication-member'
  | 'resource-acquire'
  | 'resource-release'
  | 'reaction'
  | 'timer'

export interface FrameworkBoundary {
  readonly kind: BoundaryKind
  readonly site: FrameworkSourceSpan
  readonly entry?: FrameworkSourceSpan
  readonly component?: FrameworkSourceSpan
  readonly service?: FrameworkSourceSpan
  readonly scopeIndex?: number
  readonly member?: string
  readonly argumentOffset?: number
}

interface FrameworkCall {
  readonly site: FrameworkSourceSpan
  readonly entry: FrameworkSourceSpan
  readonly component?: FrameworkSourceSpan
  readonly service: FrameworkSourceSpan
  readonly member: string
  /** Excludes dispatch keys from the callee's ordinary parameters. */
  readonly argumentOffset: number
  /** A synthetic framework authority occupies this formal, when present. */
  readonly scopeIndex?: number
}

export type FrameworkCallCandidate = FrameworkCall &
  (
    | {
        readonly kind:
          | 'provider-operation'
          | 'callback-dispatch'
          | 'resource-acquire'
          | 'publication-scope'
          | 'derivation-build'
        readonly publicationSite?: never
        readonly producerSite?: never
        readonly operationRecord?: never
      }
    | {
        readonly kind: 'publication-operation'
        readonly publicationSite: FrameworkSourceSpan
        readonly producerSite: FrameworkSourceSpan
        readonly operationRecord: FrameworkSourceSpan
      }
  )

export interface FrameworkResourcePair {
  readonly site: FrameworkSourceSpan
  readonly acquire: FrameworkSourceSpan
  readonly release: FrameworkSourceSpan
}

export interface FrameworkCallbackRegistration {
  readonly site: FrameworkSourceSpan
  readonly component: FrameworkSourceSpan
  readonly activation: FrameworkSourceSpan
  readonly entry: FrameworkSourceSpan
  readonly service: FrameworkSourceSpan
  readonly member: string
  readonly key: string
  readonly handlerIndex: number
  readonly scopeIndex?: 1
}

export interface FrameworkModel {
  readonly kind: 'framework-candidates'
  readonly sources: Readonly<Record<string, string>>
  readonly boundaries: readonly FrameworkBoundary[]
  readonly calls: readonly FrameworkCallCandidate[]
  readonly resourcePairs: readonly FrameworkResourcePair[]
  readonly callbackRegistrations: readonly FrameworkCallbackRegistration[]
  readonly unresolved: readonly {
    readonly site: FrameworkSourceSpan
    readonly reason: 'open-member' | 'open-binding' | 'open-entry' | 'open-namespace' | 'open-authority'
  }[]
}

type Syntax = ReturnType<typeof effectDeclarations>
type InvocationReferences = ReturnType<Syntax['invocationReferences']>
type InvocationAuthority = {
  readonly component: FrameworkSourceSpan
  readonly phase: 'CallScope' | 'ProviderScope'
  readonly method: 'use' | 'self'
}

interface PublicationTable {
  readonly record: FrameworkSourceSpan
  readonly methods: ReadonlyMap<string, FrameworkSourceSpan>
}

interface PublicationProducer {
  readonly site: FrameworkSourceSpan
  readonly table?: PublicationTable
}

function hasPublicationShape(shape: ProtocolShape): boolean {
  return (
    shape.operations.size > 0 &&
    !shape.registrations.size &&
    !shape.observations.size &&
    !shape.published.size
  )
}

function sourceKey({ file, start, end }: FrameworkSourceSpan): string {
  return JSON.stringify([file, start, end])
}

type LiteralKey = string | number | boolean | null | readonly LiteralKey[]

function literalKey(input: ts.Expression, depth: number): LiteralKey | undefined {
  if (depth > 16) return
  const node = unwrap(input)
  if (ts.isStringLiteralLike(node)) return node.text
  if (node.kind === ts.SyntaxKind.TrueKeyword) return true
  if (node.kind === ts.SyntaxKind.FalseKeyword) return false
  if (node.kind === ts.SyntaxKind.NullKeyword) return null
  const number = ts.isNumericLiteral(node)
    ? Number(node.text)
    : ts.isPrefixUnaryExpression(node) &&
        node.operator === ts.SyntaxKind.MinusToken &&
        ts.isNumericLiteral(node.operand)
      ? -Number(node.operand.text)
      : undefined
  if (number !== undefined && Number.isFinite(number)) return number
  if (ts.isArrayLiteralExpression(node)) return literalTuple(node.elements, depth + 1)
}

function literalTuple(
  expressions: readonly ts.Expression[],
  depth = 0,
): readonly LiteralKey[] | undefined {
  const values: LiteralKey[] = []
  for (const expression of expressions) {
    const value = literalKey(expression, depth)
    if (value === undefined) return
    values.push(value)
  }
  return values
}

/** Narrow capture side to independently identifiable default callback coordinates. */
export function capturedCallbackRegistrations(
  syntax: Syntax,
  capture: ts.CallExpression,
  registrations: readonly FrameworkCallbackRegistration[],
): readonly FrameworkCallbackRegistration[] {
  if (capture.arguments.length !== 3) return []
  const [reference, operation, argumentsList] = capture.arguments.map(unwrap)
  if (!ts.isStringLiteralLike(operation) || !ts.isArrayLiteralExpression(argumentsList)) return []
  const allocation = syntax.singleton(reference)
  const shape = allocation && syntax.kind(allocation)
  if (
    !allocation ||
    typeof shape !== 'object' ||
    shape.projection ||
    shape.registrations.get(operation.text) !== 'callback'
  )
    return []
  const tuple = literalTuple(argumentsList.elements)
  if (!tuple) return []
  const key = JSON.stringify(tuple)
  const source = allocation.getSourceFile()
  const service = sourceKey({
    file: realpathSync(source.fileName),
    start: allocation.getStart(source),
    end: allocation.getEnd(),
  })
  return registrations.filter(
    (entry) =>
      entry.member === operation.text && entry.key === key && sourceKey(entry.service) === service,
  )
}

class FrameworkDiscovery {
  readonly #sources = new Map<ts.SourceFile, string>()
  readonly #hashes: Record<string, string> = Object.create(null)
  readonly #boundaries: FrameworkBoundary[] = []
  readonly #direct: FrameworkCallCandidate[] = []
  readonly #resourcePairs: FrameworkResourcePair[] = []
  readonly #callbackRegistrations: FrameworkCallbackRegistration[] = []
  readonly #producers = new Map<string, Map<string, PublicationProducer>>()
  readonly #publicationInvocations: {
    site: FrameworkSourceSpan
    publicationSite: FrameworkSourceSpan
    component: FrameworkSourceSpan
    service: FrameworkSourceSpan
    member: string
  }[] = []
  readonly #invocations: {
    site: FrameworkSourceSpan
    service: FrameworkSourceSpan
    member: string
  }[] = []
  readonly #unresolved: FrameworkModel['unresolved'][number][] = []
  readonly #componentReferences = new Map<FrameworkSourceSpan, InvocationReferences>()
  readonly #entries = new Set<ts.CallExpression>()
  readonly #active = new Set<Callback>()

  readonly #syntax: Syntax
  readonly #provenance: NativeProvenance

  constructor(readonly program: ts.Program) {
    this.#syntax = effectDeclarations(program)
    this.#provenance = new NativeProvenance(program.getTypeChecker())
  }

  #span(node: ts.Node): FrameworkSourceSpan {
    const source = node.getSourceFile()
    let file = this.#sources.get(source)
    if (file === undefined) {
      file = realpathSync(source.fileName)
      this.#sources.set(source, file)
      this.#hashes[file] = createHash('sha256').update(source.text).digest('hex')
    }
    return { file, start: node.getStart(source), end: node.getEnd() }
  }

  // Projections grant selected members of the same service allocation.
  #protocol(input: ts.Expression | undefined):
    | {
        access: ts.CallExpression
        service: FrameworkSourceSpan
        shape: ProtocolShape
        invocation?: ReadonlySet<string>
        host?: ReadonlySet<string>
      }
    | undefined {
    if (!input) return
    const allocation = this.#syntax.singleton(input)
    if (!allocation) return
    const shape = this.#syntax.kind(allocation)
    if (typeof shape !== 'object') return
    const projection = this.#syntax.projection(allocation)
    if (!projection) return { access: allocation, service: this.#span(allocation), shape }
    if (!projection.base) return
    const baseShape = this.#syntax.kind(projection.base)
    if (typeof baseShape !== 'object' || baseShape.projection) return
    return {
      access: allocation,
      service: this.#span(projection.base),
      shape: baseShape,
      invocation: new Set(projection.invoke),
      host: shape.projection?.hostMembers ?? new Set(),
    }
  }

  #boundary(
    kind: BoundaryKind,
    site: ts.CallExpression,
    component: FrameworkSourceSpan | undefined,
    entry?: Callback,
    extra: Pick<FrameworkBoundary, 'scopeIndex' | 'service' | 'member' | 'argumentOffset'> = {},
  ): void {
    this.#boundaries.push({
      kind,
      site: this.#span(site),
      ...(entry && { entry: this.#span(entry) }),
      ...(component && { component }),
      ...extra,
    })
  }

  #scan(callback: Callback, index: number, phase: Phase, component: FrameworkSourceSpan): void {
    const scope = callback.parameters[index]
    if (scope) this.#scanBody(callback, scope, phase, component)
  }

  #scanBody(
    callback: Callback,
    scope: ts.ParameterDeclaration,
    phase: Phase,
    component: FrameworkSourceSpan,
  ): void {
    if (!callback.body || this.#active.has(callback)) return
    this.#active.add(callback)
    try {
      immediateNodes(callback.body, (node) => {
        if (ts.isCallExpression(node) && !ts.isOptionalChain(node)) {
          this.#inBody(node, scope, phase, component)
        }
      })
    } finally {
      this.#active.delete(callback)
    }
  }

  #inBody(
    call: ts.CallExpression,
    scope: ts.ParameterDeclaration,
    phase: Phase,
    component: FrameworkSourceSpan,
  ): void {
    const method = this.#syntax.fromScope(call, scope, phase)
    const activation = phase === 'ActivationScope'
    const invoking = phase === 'CallScope' || phase === 'ProviderScope'
    if ((activation || phase === 'StartupScope') && method === 'provide') {
      const protocol = this.#protocol(call.arguments[0])
      if (!protocol) return
      for (const operation of this.#syntax.providerMethods(call.arguments[1], scope)) {
        if (!protocol.shape.operations.has(operation.name)) continue
        const implementation = operation.reference && this.#syntax.valueCall(operation.reference)
        const scoped =
          !!implementation &&
          this.#syntax.fromScope(implementation, scope, 'ActivationScope') === 'implement'
        this.#boundary('provider', call, component, operation.callback, {
          service: protocol.service,
          member: operation.name,
          ...(scoped && { scopeIndex: 0 }),
        })
        if (scoped) this.#scan(operation.callback, 0, 'ProviderScope', component)
      }
      return
    }
    if (activation && method === 'derive') {
      this.#derivation(call, component)
      return
    }
    if (activation && (method === 'start' || method === 'timeout' || method === 'interval')) {
      const kind = method === 'start' ? 'startup' : 'timer'
      const body = this.#syntax.callback(call.arguments[method === 'start' ? 0 : 1])
      if (body) {
        this.#boundary(kind, call, component, body, { scopeIndex: 0 })
        this.#scan(body, 0, kind === 'startup' ? 'StartupScope' : 'CallScope', component)
      } else if (method === 'start') {
        this.#driver(call, call.arguments[0], component)
      }
      return
    }
    if (activation && method === 'provideAsync') {
      this.#driver(call, call.arguments[1], component)
      return
    }
    if (method === 'acquire') {
      const acquired =
        invoking && call.arguments.length === 2 ? this.#protocol(call.arguments[0])?.service : undefined
      this.#driver(call, call.arguments[invoking ? 1 : 0], component, acquired)
      return
    }
    if (invoking && method === 'withScope') {
      const entry = this.#syntax.callback(call.arguments[0])
      if (entry) {
        this.#boundary('child-scope', call, component, entry, { scopeIndex: 0 })
        this.#scan(entry, 0, phase, component)
      }
      return
    }
    if (invoking && method === 'withPublication') {
      this.#publication(call, component)
      return
    }
    if (activation) {
      const registration = this.#syntax.handlerEntry(call, scope)
      if (!registration?.callback) return
      const callee = this.#syntax.member(call.expression)
      const factory = callee && this.#syntax.valueCall(callee.base)
      const protocol = factory && this.#protocol(factory.arguments[0])
      const signature = this.#syntax.protocolRegistration(call)
      const kind =
        signature === 'multicast'
          ? 'multicast-listener'
          : signature === 'executable'
            ? 'middleware'
            : 'registered-callback'
      this.#boundary(kind, call, component, registration.callback, {
        scopeIndex: registration.scopeIndex,
        ...(protocol && { service: protocol.service }),
        ...(callee && { member: callee.name }),
        ...(kind !== 'middleware' && {
          argumentOffset: kind === 'multicast-listener' ? 0 : call.arguments.length - 1,
        }),
      })
      if (
        signature === 'callback' &&
        callee &&
        factory &&
        protocol &&
        !protocol.invocation &&
        protocol.shape.registrations.get(callee.name) === 'callback' &&
        this.#syntax.fromScope(factory, scope, 'ActivationScope') === 'use'
      ) {
        const tuple = literalTuple(call.arguments.slice(0, -1))
        const parameters = registration.callback.parameters
        if (
          tuple &&
          parameters.length <= 2 &&
          parameters.every(
            (parameter) =>
              !parameter.dotDotDotToken &&
              !parameter.initializer &&
              (!ts.isIdentifier(parameter.name) || parameter.name.text !== 'this'),
          )
        ) {
          this.#callbackRegistrations.push({
            site: this.#span(call),
            component,
            activation: this.#span(scope.parent),
            entry: this.#span(registration.callback),
            service: protocol.service,
            member: callee.name,
            key: JSON.stringify(tuple),
            handlerIndex: call.arguments.length - 1,
            ...(parameters.length === 2 && { scopeIndex: 1 as const }),
          })
        }
      }
      this.#scan(registration.callback, registration.scopeIndex, 'CallScope', component)
      return
    }
    if (!invoking) return
    if (call.arguments.length === 1) {
      const child = this.#syntax.callback(call.arguments[0])
      if (child && joinsCallback(call.expression, this.program, this.#provenance)) {
        this.#scanBody(child, scope, phase, component)
        return
      }
    }
    this.#invocation(call, (factory) => {
      const method = this.#syntax.fromScope(factory, scope, phase)
      if (method === 'use' || (phase === 'ProviderScope' && method === 'self'))
        return { component, phase, method }
    })
  }

  #derivation(call: ts.CallExpression, component: FrameworkSourceSpan): void {
    if (call.arguments.length !== 3 || call.arguments.some(ts.isSpreadElement)) return
    const output = this.#protocol(call.arguments[1])
    const entry = this.#syntax.callback(call.arguments[2])
    const service = output && !output.invocation && hasPublicationShape(output.shape) && output.service
    if (entry) {
      this.#boundary('derivation', call, component, entry, {
        ...(service && { service }),
        scopeIndex: 1,
      })
      this.#scan(entry, 1, 'DerivationScope', component)
    }
    const site = this.#span(call)
    if (!service || !output) {
      this.#unresolved.push({ site, reason: 'open-binding' })
      return
    }
    const table = entry && this.#publicationTable(entry, output.shape)
    const key = sourceKey(service)
    let producers = this.#producers.get(key)
    if (!producers) this.#producers.set(key, (producers = new Map()))
    producers.set(sourceKey(site), { site, ...(table && { table }) })
    if (!entry?.body || ('asteriskToken' in entry && entry.asteriskToken)) {
      this.#unresolved.push({ site, reason: 'open-entry' })
      return
    }
    this.#direct.push({
      kind: 'derivation-build',
      site,
      entry: this.#span(entry),
      component,
      service,
      member: 'derive',
      argumentOffset: 3,
    })
    for (const [member, memberEntry] of table?.methods ?? []) {
      this.#boundaries.push({
        kind: 'publication-member',
        site,
        entry: memberEntry,
        component,
        service,
        member,
      })
    }
  }

  #publicationTable(entry: Callback, shape: ProtocolShape): PublicationTable | undefined {
    if (!entry.body || ('asteriskToken' in entry && entry.asteriskToken)) return
    const returns: (ts.Expression | undefined)[] = []
    if (ts.isBlock(entry.body)) {
      immediateNodes(entry.body, (node) => {
        if (ts.isReturnStatement(node)) returns.push(node.expression)
      })
    } else returns.push(entry.body)
    const record = returns.length === 1 && returns[0] && unwrap(returns[0])
    if (!record || !ts.isObjectLiteralExpression(record)) return
    const methods = this.#syntax.methods(record)
    if (
      methods.length !== shape.operations.size ||
      methods.length !== record.properties.length ||
      methods.some(
        ({ name, callback }) =>
          name === '__proto__' ||
          name === 'then' ||
          !shape.operations.has(name) ||
          ('asteriskToken' in callback && callback.asteriskToken),
      )
    )
      return
    return {
      record: this.#span(record),
      methods: new Map(methods.map(({ name, callback }) => [name, this.#span(callback)])),
    }
  }

  #publication(call: ts.CallExpression, component: FrameworkSourceSpan): void {
    if (call.arguments.length !== 2 || call.arguments.some(ts.isSpreadElement)) return
    const protocol = this.#protocol(call.arguments[0])
    const entry = this.#syntax.callback(call.arguments[1])
    const site = this.#span(call)
    if (!protocol || !hasPublicationShape(protocol.shape) || protocol.invocation?.size === 0) {
      this.#unresolved.push({ site, reason: 'open-binding' })
      return
    }
    if (!entry?.body || ('asteriskToken' in entry && entry.asteriskToken)) {
      this.#unresolved.push({ site, reason: 'open-entry' })
      return
    }
    const { service, shape, invocation } = protocol
    this.#boundary('publication', call, component, entry, { service })
    this.#direct.push({
      kind: 'publication-scope',
      site,
      entry: this.#span(entry),
      component,
      service,
      member: 'withPublication',
      argumentOffset: 2,
    })
    const parameter = entry.parameters[0]
    if (!parameter || parameter.dotDotDotToken || parameter.initializer) return
    immediateNodes(entry.body, (node) => {
      if (
        !ts.isCallExpression(node) ||
        ts.isOptionalChain(node) ||
        node.arguments.some(ts.isSpreadElement)
      ) {
        return
      }
      const member = this.#syntax.parameterMember(node.expression, parameter)
      if (!member) return
      const operationSite = this.#span(node)
      if (!shape.operations.has(member) || (invocation && !invocation.has(member))) {
        this.#unresolved.push({ site: operationSite, reason: 'open-member' })
        return
      }
      this.#publicationInvocations.push({
        site: operationSite,
        publicationSite: site,
        component,
        service,
        member,
      })
    })
  }

  #invocation(
    call: ts.CallExpression,
    authorityOf: (factory: ts.CallExpression) => InvocationAuthority | 'host' | undefined,
  ): void {
    const access = this.#syntax.member(call.expression)
    const facade = access && this.#syntax.valueCall(access.base)
    if (!access || !facade) return
    const authority = authorityOf(facade)
    if (!authority) return
    const site = this.#span(call)
    const protocol = this.#protocol(facade.arguments[0])
    if (!protocol) {
      this.#unresolved.push({ site, reason: 'open-binding' })
      return
    }
    const { shape, service } = protocol
    const grant = authority === 'host' ? protocol.host : protocol.invocation
    if (
      (grant && !grant.has(access.name)) ||
      (authority === 'host' && shape.operations.has(access.name))
    ) {
      this.#unresolved.push({ site, reason: 'open-member' })
      return
    }
    if (authority !== 'host') {
      const allowed = this.#isDeclaredInvocation(authority, protocol.access, !!protocol.invocation)
      if (allowed !== true) this.#unresolved.push({ site, reason: 'open-authority' })
      if (allowed === false) return
    }
    const registration = shape.registrations.get(access.name)
    if (registration === 'projected') {
      // Callback options can share a namespace across differently named members.
      this.#unresolved.push({ site, reason: 'open-namespace' })
      return
    }
    if (
      shape.operations.has(access.name) ||
      registration === 'callback' ||
      registration === 'cataloged' ||
      registration === 'multicast'
    ) {
      this.#invocations.push({ site, service, member: access.name })
    }
  }

  #isDeclaredInvocation(
    { component, phase, method }: InvocationAuthority,
    access: ts.CallExpression,
    projected: boolean,
  ): boolean | undefined {
    const declarations = this.#componentReferences.get(component)
    const dependency = declarations?.dependencies?.has(access)
    // A projection can be declared as a dependency. Provisions use the service itself.
    const provision = projected ? false : declarations?.provisions?.has(access)
    if (method === 'self') return provision
    if (phase === 'ProviderScope') {
      if (provision || dependency === false) return false
      if (provision === false) return dependency
      return undefined
    }
    if (dependency || provision) return true
    if (dependency === false && provision === false) return false
  }

  #driver(
    site: ts.CallExpression,
    table: ts.Expression | undefined,
    component: FrameworkSourceSpan,
    service?: FrameworkSourceSpan,
  ): void {
    const driver = service && table && inlineResourceDriver(table)
    if (driver) {
      this.#resourcePairs.push({
        site: this.#span(site),
        acquire: this.#span(driver.acquireEntry),
        release: this.#span(driver.releaseEntry),
      })
    }
    for (const method of this.#syntax.methods(table)) {
      if (method.name !== 'acquire' && method.name !== 'release') continue
      this.#boundary(
        method.name === 'acquire' ? 'resource-acquire' : 'resource-release',
        site,
        component,
        method.callback,
        service ? { service } : {},
      )
      if (service && method.name === 'acquire') {
        this.#direct.push({
          kind: 'resource-acquire',
          site: this.#span(site),
          entry: this.#span(method.callback),
          component,
          service,
          member: 'acquire',
          argumentOffset: 2,
        })
      }
    }
  }

  discover(source: ts.SourceFile): void {
    const visit = (node: ts.Node): void => {
      if (ts.isCallExpression(node)) {
        const body = this.#syntax.componentBody(node)
        if (body && !this.#entries.has(node)) {
          this.#entries.add(node)
          const component = this.#span(node)
          this.#componentReferences.set(component, this.#syntax.invocationReferences(node))
          this.#boundary('activation', node, component, body, { scopeIndex: 0 })
          this.#scan(body, 0, 'ActivationScope', component)
        }
        if (this.#syntax.runtimeMethod(node, 'react')) this.#boundary('reaction', node, undefined)
        if (!ts.isOptionalChain(node)) {
          this.#invocation(node, (factory) => {
            if (this.#syntax.runtimeMethod(factory, 'bind')) return 'host'
          })
        }
      }
      ts.forEachChild(node, visit)
    }
    visit(source)
  }

  result(): FrameworkModel {
    const candidates = new Map<string, (FrameworkBoundary & { entry: FrameworkSourceSpan })[]>()
    const key = (service: FrameworkSourceSpan, member: string) =>
      JSON.stringify([service.file, service.start, member])
    for (const boundary of this.#boundaries) {
      const { kind, service, member, entry } = boundary
      if (
        !entry ||
        !service ||
        !member ||
        !['provider', 'registered-callback', 'multicast-listener'].includes(kind)
      )
        continue
      const at = key(service, member)
      const list = candidates.get(at)
      const binding = { ...boundary, entry }
      if (list) list.push(binding)
      else candidates.set(at, [binding])
    }
    const calls = this.#invocations.flatMap(({ site, service, member }): FrameworkCallCandidate[] => {
      const list = candidates.get(key(service, member))
      if (!list) {
        this.#unresolved.push({ site, reason: 'open-entry' })
        return []
      }
      return list.map(({ kind, component, entry, scopeIndex, argumentOffset }) => ({
        kind: kind === 'provider' ? 'provider-operation' : 'callback-dispatch',
        site,
        entry,
        service,
        member,
        ...(component && { component }),
        ...(scopeIndex !== undefined && { scopeIndex }),
        argumentOffset: argumentOffset ?? 0,
      }))
    })
    const publicationCalls = this.#publicationInvocations.flatMap((call): FrameworkCallCandidate[] => {
      const producers = this.#producers.get(sourceKey(call.service))
      const producer = producers?.size === 1 && producers.values().next().value
      const table = producer && producer.table
      const entry = table && table.methods.get(call.member)
      if (!producer || !table || !entry) {
        this.#unresolved.push({ site: call.site, reason: 'open-entry' })
        return []
      }
      return [
        {
          ...call,
          kind: 'publication-operation',
          entry,
          producerSite: producer.site,
          operationRecord: table.record,
          argumentOffset: 0,
        },
      ]
    })
    return {
      kind: 'framework-candidates',
      sources: this.#hashes,
      boundaries: this.#boundaries,
      calls: [...calls, ...this.#direct, ...publicationCalls],
      resourcePairs: this.#resourcePairs,
      callbackRegistrations: this.#callbackRegistrations,
      unresolved: this.#unresolved,
    }
  }
}

/** Collect authenticated source boundaries. Every edge is conditional on framework admission. */
export function inspectFrameworkModel(program: ts.Program): FrameworkModel {
  const discovery = new FrameworkDiscovery(program)
  for (const source of program.getSourceFiles()) {
    if (!source.isDeclarationFile && !program.isSourceFileFromExternalLibrary(source))
      discovery.discover(source)
  }
  return discovery.result()
}

export function inspectFrameworkProject(tsconfig: string): FrameworkModel {
  const parsed = parseProject(resolve(tsconfig))
  return inspectFrameworkModel(
    ts.createProgram({
      rootNames: parsed.fileNames,
      options: parsed.options,
      projectReferences: parsed.projectReferences,
    }),
  )
}
