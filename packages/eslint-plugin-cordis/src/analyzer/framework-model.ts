import { createHash } from 'node:crypto'
import { realpathSync } from 'node:fs'
import { resolve } from 'node:path'
import ts from 'typescript'
import type { Callback, ProtocolShape } from './effects-fragment.js'
import { immediateNodes } from './effects-reachability.js'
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

export interface FrameworkCallCandidate {
  readonly kind: 'provider-operation' | 'callback-dispatch' | 'resource-acquire'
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

export interface FrameworkResourcePair {
  readonly site: FrameworkSourceSpan
  readonly acquire: FrameworkSourceSpan
  readonly release: FrameworkSourceSpan
}

export interface FrameworkModel {
  readonly kind: 'framework-candidates'
  readonly sources: Readonly<Record<string, string>>
  readonly boundaries: readonly FrameworkBoundary[]
  readonly calls: readonly FrameworkCallCandidate[]
  readonly resourcePairs: readonly FrameworkResourcePair[]
  readonly unresolved: readonly {
    readonly site: FrameworkSourceSpan
    readonly reason: 'open-member' | 'open-binding' | 'open-entry' | 'open-namespace'
  }[]
}

type Syntax = ReturnType<typeof effectDeclarations>

class FrameworkDiscovery {
  readonly #sources = new Map<ts.SourceFile, string>()
  readonly #hashes: Record<string, string> = Object.create(null)
  readonly #boundaries: FrameworkBoundary[] = []
  readonly #direct: FrameworkCallCandidate[] = []
  readonly #resourcePairs: FrameworkResourcePair[] = []
  readonly #invocations: {
    site: FrameworkSourceSpan
    service: FrameworkSourceSpan
    member: string
  }[] = []
  readonly #unresolved: FrameworkModel['unresolved'][number][] = []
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
    if (!projection) return { service: this.#span(allocation), shape }
    if (!projection.base) return
    const baseShape = this.#syntax.kind(projection.base)
    if (typeof baseShape !== 'object' || baseShape.projection) return
    return {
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
    if (
      activation &&
      (method === 'start' || method === 'derive' || method === 'timeout' || method === 'interval')
    ) {
      const kind = method === 'start' ? 'startup' : method === 'derive' ? 'derivation' : 'timer'
      const body = this.#syntax.callback(
        call.arguments[method === 'start' ? 0 : method === 'derive' ? 2 : 1],
      )
      if (body) {
        const scopeIndex = kind === 'derivation' ? 1 : 0
        this.#boundary(kind, call, component, body, { scopeIndex })
        this.#scan(
          body,
          scopeIndex,
          kind === 'startup' ? 'StartupScope' : kind === 'derivation' ? 'DerivationScope' : 'CallScope',
          component,
        )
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
      const entry = this.#syntax.callback(call.arguments[1])
      if (entry) this.#boundary('publication', call, component, entry)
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
    this.#invocation(
      call,
      'scope',
      (factory) => this.#syntax.fromScope(factory, scope, phase) === 'use',
    )
  }

  #invocation(
    call: ts.CallExpression,
    family: 'scope' | 'host',
    recognizes: (factory: ts.CallExpression) => boolean,
  ): void {
    const access = this.#syntax.member(call.expression)
    const facade = access && this.#syntax.valueCall(access.base)
    if (!access || !facade || !recognizes(facade)) return
    const site = this.#span(call)
    const protocol = this.#protocol(facade.arguments[0])
    if (!protocol) {
      this.#unresolved.push({ site, reason: 'open-binding' })
      return
    }
    const { shape, service } = protocol
    const grant = family === 'host' ? protocol.host : protocol.invocation
    if (
      (grant && !grant.has(access.name)) ||
      (family === 'host' && shape.operations.has(access.name))
    ) {
      this.#unresolved.push({ site, reason: 'open-member' })
      return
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
          this.#boundary('activation', node, component, body, { scopeIndex: 0 })
          this.#scan(body, 0, 'ActivationScope', component)
        }
        if (this.#syntax.runtimeMethod(node, 'react')) this.#boundary('reaction', node, undefined)
        if (!ts.isOptionalChain(node)) {
          this.#invocation(node, 'host', (factory) => this.#syntax.runtimeMethod(factory, 'bind'))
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
    return {
      kind: 'framework-candidates',
      sources: this.#hashes,
      boundaries: this.#boundaries,
      calls: [...calls, ...this.#direct],
      resourcePairs: this.#resourcePairs,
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
