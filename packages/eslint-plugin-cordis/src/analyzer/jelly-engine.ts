import { fork } from 'node:child_process'
import { createHash, type Hash } from 'node:crypto'
import { closeSync, openSync, readFileSync, readSync, readdirSync, realpathSync } from 'node:fs'
import { createRequire, isBuiltin } from 'node:module'
import { dirname, isAbsolute, join, relative, resolve, sep } from 'node:path'
import { fileURLToPath } from 'node:url'
import {
  prepareJellyMiddleware,
  type JellyMiddlewareDelivery,
  type JellyMiddlewareFlow,
} from './jelly-middleware-engine.js'
import {
  prepareJellyMulticast,
  type JellyMulticastDelivery,
  type JellyMulticastFlow,
} from './jelly-multicast-engine.js'
import {
  prepareJellyReactions,
  type JellyReactionDelivery,
  type JellyReactionEndpoint,
  type JellyReactionFlow,
} from './jelly-reaction-engine.js'

import { observeJellyResolver, type JellyResolverInput } from './jelly-resolver-inputs.js'

import {
  prepareJellyStartups,
  type JellyStartupDelivery,
  type JellyStartupFlow,
} from './jelly-startup-engine.js'

import {
  prepareJellyTimers,
  type JellyTimerDelivery,
  type JellyTimerFlow,
} from './jelly-timer-engine.js'

import { prepareJellyHostIngress, type JellyHostIngressFlow } from './jelly-host-ingress-engine.js'

export type { JellyHostIngressFlow }
export type { JellyMiddlewareDelivery, JellyMiddlewareFlow }
export type { JellyMulticastDelivery, JellyMulticastFlow }
export type { JellyReactionDelivery, JellyReactionEndpoint, JellyReactionFlow }
export type { JellyTimerDelivery, JellyTimerFlow }
export type { JellyStartupDelivery, JellyStartupFlow }

export const jellyEnginePin = Object.freeze({
  revision: '62e60eb4fd5b991c5bf4cfc992f018984f560ea4',
  version: '0.13.0',
  packageLockSha256: '838af135ad811d64e4c12cbe3753e1227d97eb21ba38e827333c07d25d41c441',
  compiledJavaScriptSha256: '8543699d8b9f121c7248e0f39d45f692da9e3bae96eba9a2aff9b2c38cbe14f0',
})

export interface JellySourceSpan {
  readonly file: string
  readonly start: number
  readonly end: number
  readonly sha256?: string
}

interface PublicationLink {
  readonly publicationSite: JellySourceSpan
  readonly producerSite: JellySourceSpan
  readonly operationRecord: JellySourceSpan
  readonly member: string
}

export interface FrameworkCallCandidate extends Partial<PublicationLink> {
  readonly kind:
    | 'provider-operation'
    | 'callback-dispatch'
    | 'resource-acquire'
    | 'publication-scope'
    | 'publication-operation'
    | 'derivation-build'
  readonly site: JellySourceSpan
  readonly entry: JellySourceSpan
  readonly argumentOffset: number
  readonly scopeIndex?: number
  readonly service?: JellySourceSpan
}

export interface JellyResourcePair {
  readonly site: JellySourceSpan
  readonly acquire: JellySourceSpan
  readonly release: JellySourceSpan
  /** The fresh record independently identified by a supported source handoff. */
  readonly lease?: JellySourceSpan
  readonly factory?: {
    readonly site: JellySourceSpan
    readonly entry: JellySourceSpan
    readonly record: JellySourceSpan
    readonly freeze: JellySourceSpan
    readonly leaseFreeze: JellySourceSpan
    readonly argument: number
  }
}

export interface JellyResourceTransfer extends JellyResourcePair {
  readonly status: 'fulfilled-candidate' | 'open' | 'no-fulfillment'
  readonly values: readonly JellySourceSpan[]
  readonly reason?: string
}

export interface JellyEngineRequest {
  readonly engineDir: string
  readonly baseDir: string
  readonly projectConfig?: string
  readonly entries: readonly string[]
  readonly queries?: readonly JellySourceSpan[]
  readonly frameworkCalls?: readonly FrameworkCallCandidate[]
  readonly resourcePairs?: readonly JellyResourcePair[]
  readonly reactionFlows?: readonly JellyReactionFlow[]
  readonly startupFlows?: readonly JellyStartupFlow[]
  readonly timerFlows?: readonly JellyTimerFlow[]
  readonly middlewareFlows?: readonly JellyMiddlewareFlow[]
  readonly multicastFlows?: readonly JellyMulticastFlow[]
  readonly hostIngressFlows?: readonly JellyHostIngressFlow[]
  readonly ignoreDependencies?: boolean
  /** Explicit opaque package boundaries for exploratory candidate analysis. */
  readonly opaquePackages?: readonly string[]
  readonly spread?: boolean
  /** Wall-clock deadline for the isolated analyzer process. */
  readonly timeoutSeconds?: number
  /** V8 old-space budget for the isolated analyzer process. */
  readonly memoryLimitMiB?: number
  readonly observeInputs?: boolean
  readonly observeModuleLoads?: boolean
}

export interface JellyCallObservation {
  readonly site: JellySourceSpan
  readonly status: 'mapped' | 'unmapped'
  readonly targets: readonly JellySourceSpan[]
  readonly native: boolean
  readonly external: boolean
}

export interface JellyModeledCall extends Partial<PublicationLink> {
  readonly kind:
    | FrameworkCallCandidate['kind']
    | 'with-scope'
    | 'reaction-activation'
    | 'startup-task'
    | 'startup-acquire'
    | 'timer-task'
    | 'timer-operation'
    | 'middleware-dispatch'
    | 'middleware-next'
    | 'multicast-dispatch'
    | 'host-ingress-callback'
  readonly site: JellySourceSpan
  readonly entry: JellySourceSpan
  /** The authored registration operand that supplies a host delivery candidate. */
  readonly registration?: JellySourceSpan
}

export type JellyModuleLoad = {
  readonly site: JellySourceSpan
  readonly specifier: string
  readonly mode: 'commonjs' | 'module'
} & (
  | { readonly kind: 'builtin' | 'opaque' | 'unresolved' }
  | { readonly kind: 'resolved'; readonly file: string }
)

export interface JellyParsedInput {
  readonly file: string
  readonly canonical: string
  readonly sha256: string
}

export type JellyWorkerStop = 'timeout' | 'memory-limit' | 'worker-exit'

export interface JellyEngineResult {
  readonly engine: typeof jellyEnginePin
  readonly inputs?: readonly JellyParsedInput[]
  readonly resolverInputs?: readonly JellyResolverInput[]
  readonly moduleLoads?: readonly JellyModuleLoad[]
  readonly diagnostics: {
    readonly modules: number
    readonly functions: number
    readonly errors: number
    readonly warnings: number
    readonly incomplete: boolean
    readonly stopped?: JellyWorkerStop
    readonly opaquePackages?: readonly string[]
    readonly issues: readonly { readonly message: string; readonly site?: JellySourceSpan }[]
  }
  readonly raw: readonly JellyCallObservation[]
  readonly augmented: readonly JellyCallObservation[]
  readonly modeledCalls: readonly JellyModeledCall[]
  readonly resourceTransfers: readonly JellyResourceTransfer[]
  readonly reactionDeliveries: readonly JellyReactionDelivery[]
  readonly startupDeliveries: readonly JellyStartupDelivery[]
  readonly timerDeliveries: readonly JellyTimerDelivery[]
  readonly middlewareDeliveries: readonly JellyMiddlewareDelivery[]
  readonly multicastDeliveries: readonly JellyMulticastDelivery[]
  readonly unresolved: readonly { readonly site: JellySourceSpan; readonly reason: string }[]
}

export type EngineVariable = object
export type EngineToken = object
type EngineFunctionInfo = object

export interface EngineNode {
  readonly type: string
  readonly start?: number | null
  readonly end?: number | null
  readonly loc?: { readonly module?: { getPath(): string } } | null
  readonly arguments?: EngineNode[]
  readonly callee?: EngineNode
  readonly object?: EngineNode
  readonly property?: EngineNode
  readonly params?: EngineNode[]
  readonly body?: EngineNode | EngineNode[]
  readonly argument?: EngineNode
  readonly properties?: EngineNode[]
  readonly elements?: (EngineNode | null)[]
  readonly key?: EngineNode
  readonly name?: string
  readonly value?: unknown
  readonly kind?: string
  readonly computed?: boolean
  readonly generator?: boolean
}

export interface EnginePath {
  readonly node: EngineNode
}

export interface EngineFunctionToken extends EngineToken {
  readonly fun: EngineNode
}

export interface EngineAllocationToken extends EngineToken {
  readonly kind: string
  readonly allocSite: EngineNode
}

export interface EngineOperations {
  callFunction(path: EnginePath): void
  loadModule(
    mode: JellyModuleLoad['mode'],
    specifier: string,
    result: EngineVariable | undefined,
    path: EnginePath,
  ): { readonly isIncluded?: boolean; getPath?(): string } | undefined
  newPromiseToken(node: EngineNode): EngineAllocationToken
  expVar(node: EngineNode, path: EnginePath): EngineVariable | undefined
  callFunctionTokenBound(
    token: EngineFunctionToken,
    base: EngineVariable | undefined,
    caller: object,
    args: (EngineToken | EngineVariable | undefined)[],
    result: EngineVariable | undefined,
    construct: false,
    path: EnginePath,
    kind: { native: true },
  ): void
}

export interface EngineNativeCall {
  readonly path: EnginePath
  readonly callArgs: EngineNode[]
  readonly op: EngineOperations
}

export interface EngineSolver {
  readonly globalState: {
    readonly functionInfos: Map<EngineNode, EngineFunctionInfo>
    readonly filesWithParseErrors: string[]
    readonly tsModuleResolver: { getConfigPath(file: string): string | null }
    getEnclosingFunctionOrModule(path: EnginePath): object
    canonicalizeToken<T extends EngineToken>(token: T): T
  }
  readonly fragmentState: {
    readonly callLocations: Set<EngineNode>
    readonly callToFunction: Map<EngineNode, ReadonlySet<EngineFunctionInfo>>
    readonly nativeCallLocations: Set<EngineNode>
    readonly externalCallLocations: Set<EngineNode>
    readonly errors: Map<EngineNode | undefined, string | Set<string>>
  }
  readonly varProducer: {
    objPropVar(token: EngineToken, member: string): EngineVariable
    returnVar(node: EngineNode): EngineVariable
    thisVar(node: EngineNode): EngineVariable
    nodeVar(node: EngineNode): EngineVariable
    intermediateVar(node: EngineNode, label: string): EngineVariable
  }
  readonly diagnostics: {
    modules: number
    functions: number
    errors: number
    warnings: number
    timeout: boolean
    aborted: boolean
    waveLimitReached: number
    indirectionsLimitReached: number
  }
  addTokenConstraint(token: EngineToken, variable: EngineVariable): void
  addSubsetConstraint(from: EngineVariable | undefined, to: EngineVariable): void
  addForAllTokensConstraint(
    variable: EngineVariable | undefined,
    key: number,
    context: { n: EngineNode; t?: EngineToken },
    listener: (token: EngineToken) => void,
  ): void
  propagate(phase: 'Analyzing'): Promise<void>
  updateDiagnostics(): void
}

const sha256 = (bytes: Buffer) => createHash('sha256').update(bytes).digest('hex')
const spanKey = ({ file, start, end }: JellySourceSpan) => JSON.stringify([file, start, end])

function hashFile(hash: Hash, file: string, buffer: Buffer): void {
  const fd = openSync(file, 'r')
  try {
    for (let size = readSync(fd, buffer); size; size = readSync(fd, buffer)) {
      hash.update(buffer.subarray(0, size))
    }
  } finally {
    closeSync(fd)
  }
}

function verifiedEngineDir(engineDir: string): string {
  const root = realpathSync(engineDir)
  const metadata = JSON.parse(readFileSync(join(root, 'package.json'), 'utf8'))
  const rejectPin = () =>
    new Error('Expected the offline build of pinned Jelly revision ' + jellyEnginePin.revision)
  if (metadata.name !== '@cs-au-dk/jelly' || metadata.version !== jellyEnginePin.version) {
    throw rejectPin()
  }
  const buffer = Buffer.allocUnsafe(64 * 1024)
  const lock = createHash('sha256')
  hashFile(lock, join(root, 'package-lock.json'), buffer)
  if (lock.digest('hex') !== jellyEnginePin.packageLockSha256) throw rejectPin()
  const library = join(root, 'lib')
  const hash = createHash('sha256')
  const names = readdirSync(library, { recursive: true, encoding: 'utf8' })
    .filter((file) => file.endsWith('.js'))
    .sort()
  for (const name of names) {
    hash.update(name.split(sep).join('/') + '\0')
    hashFile(hash, join(library, name), buffer)
    hash.update('\0')
  }
  if (hash.digest('hex') !== jellyEnginePin.compiledJavaScriptSha256) throw rejectPin()
  return root
}

function ownDataProperties(node: EngineNode | undefined): Map<string, EngineNode> | undefined {
  if (node?.type !== 'ObjectExpression' || !node.properties) return
  const properties = new Map<string, EngineNode>()
  for (const property of node.properties) {
    if (
      property.computed ||
      (property.type !== 'ObjectProperty' &&
        (property.type !== 'ObjectMethod' || property.kind !== 'method'))
    )
      return
    const key = property.key
    const name =
      key?.type === 'Identifier'
        ? key.name
        : key?.type === 'StringLiteral' && typeof key.value === 'string'
          ? key.value
          : undefined
    if (!name || name === '__proto__' || properties.has(name)) return
    properties.set(name, property)
  }
  return properties
}

function driverFunction(property: EngineNode | undefined): EngineNode | undefined {
  if (!property) return
  const method = property.type === 'ObjectMethod' ? property : (property.value as EngineNode)
  if (
    method &&
    (method.type === 'ObjectMethod' ||
      method.type === 'ArrowFunctionExpression' ||
      method.type === 'FunctionExpression') &&
    !method.generator &&
    method.params?.every((param) => param.type === 'Identifier' && param.name !== 'this')
  )
    return method
}

function inlineDriver(node: EngineNode) {
  if (node.type !== 'CallExpression' || node.arguments?.length !== 2) return
  const literal = node.arguments[1]
  const fields = ownDataProperties(literal)
  if (fields?.size !== 2) return
  const acquire = driverFunction(fields.get('acquire'))
  const release = driverFunction(fields.get('release'))
  if (acquire?.params && acquire.params.length <= 1 && release?.params?.length === 1) {
    return { literal, acquire, release, leaseParam: release.params[0] }
  }
}

function directOwnRecordReturns(functionNode: EngineNode): EngineNode[] {
  const body = functionNode.body
  if (!body || Array.isArray(body)) return []
  const values =
    body.type === 'BlockStatement' && Array.isArray(body.body)
      ? body.body.flatMap((statement) =>
          statement.type === 'ReturnStatement' && statement.argument ? [statement.argument] : [],
        )
      : [body]
  return values.filter((value) => ownDataProperties(value)?.has('then') === false)
}

function insideBaseDirectory(baseDir: string, file: string): boolean {
  const local = relative(baseDir, file)
  return local !== '..' && !local.startsWith('..' + sep) && !isAbsolute(local)
}

function sourceFiles(baseDir: string) {
  const files = new Map<string, { file: string; text: string; sha256: string } | undefined>()
  return (path: string) => {
    if (files.has(path)) return files.get(path)
    const file = realpathSync(resolve(baseDir, path))
    if (!insideBaseDirectory(baseDir, file)) {
      files.set(path, undefined)
      return
    }
    const bytes = readFileSync(file)
    const source = { file, text: bytes.toString('utf8'), sha256: sha256(bytes) }
    files.set(path, source)
    return source
  }
}

function useProjectConfig(
  resolver: EngineSolver['globalState']['tsModuleResolver'],
  compiler: typeof import('typescript'),
  config: string,
  baseDir: string,
) {
  const parsed = compiler.getParsedCommandLineOfConfigFile(
    config,
    {},
    {
      ...compiler.sys,
      onUnRecoverableConfigFileDiagnostic(diagnostic) {
        throw new Error(compiler.flattenDiagnosticMessageText(diagnostic.messageText, '\n'))
      },
    },
  )
  if (!parsed) throw new Error('Cannot read the Jelly TypeScript project: ' + config)
  const explicitSources = new Set<string>()
  for (const file of parsed.fileNames) {
    const canonical = compiler.sys.realpath?.(file) ?? file
    const local = relative(baseDir, canonical)
    if (local !== '..' && !local.startsWith('..' + sep) && !isAbsolute(local)) {
      explicitSources.add(canonical)
    }
  }
  const nearest = resolver.getConfigPath
  resolver.getConfigPath = function (file) {
    const canonical = compiler.sys.realpath?.(file) ?? file
    return explicitSources.has(canonical) ? config : nearest.call(this, file)
  }
}

export async function observeJelly(request: JellyEngineRequest): Promise<JellyEngineResult> {
  const load = createRequire(join(verifiedEngineDir(request.engineDir), 'package.json'))
  const baseDir = realpathSync(request.baseDir)
  const compiler = load('typescript') as typeof import('typescript')
  const resolver = request.observeInputs ? observeJellyResolver(compiler.sys) : undefined
  const parsedInputs = new Map<string, JellyParsedInput>()
  let consistentInputs = true
  if (request.observeInputs) {
    const parser = load('./lib/parsing/parser.js') as {
      parseAndDesugar(text: string, file: string, fragment: unknown): unknown
    }
    const parse = parser.parseAndDesugar
    // This hook is local to the pinned worker. Record the text Jelly actually parses.
    parser.parseAndDesugar = (text, file, fragment) => {
      const input = {
        file,
        canonical: realpathSync(file),
        sha256: createHash('sha256').update(text).digest('hex'),
      }
      const previous = parsedInputs.get(file)
      if (previous)
        consistentInputs &&= input.canonical === previous.canonical && input.sha256 === previous.sha256
      else parsedInputs.set(file, input)
      return parse(text, file, fragment)
    }
    const packages = load('./lib/misc/packagejson.js') as {
      getPackageJsonInfo(file: string): unknown
    }
    const getPackage = packages.getPackageJsonInfo
    const seen = new Set<string>()
    packages.getPackageJsonInfo = (file) => {
      let directory = dirname(file)
      while (!seen.has(directory)) {
        const within = relative(baseDir, directory)
        if (within === '..' || within.startsWith('..' + sep) || isAbsolute(within)) break
        seen.add(directory)
        compiler.sys.readFile(join(directory, 'package.json'))
        if (directory === baseDir) break
        directory = dirname(directory)
      }
      return getPackage(file)
    }
  }
  const { analyzeFiles } = load('./lib/analysis/analyzer.js') as {
    analyzeFiles(files: string[], solver: EngineSolver): Promise<void>
  }
  const { default: Solver, AbortedException } = load('./lib/analysis/solver.js') as {
    default: new () => EngineSolver
    AbortedException: typeof Error
  }
  const { TimeoutException } = load('./lib/misc/timer.js') as {
    TimeoutException: typeof Error
  }
  const { Operations } = load('./lib/analysis/operations.js') as {
    Operations: { prototype: EngineOperations }
  }
  const { AccessPathToken, AllocationSiteToken, FunctionToken, NativeObjectToken, ObjectToken } = load(
    './lib/analysis/tokens.js',
  ) as {
    AccessPathToken: new (...args: never[]) => EngineToken & { readonly ap: object }
    AllocationSiteToken: new (...args: never[]) => EngineAllocationToken
    FunctionToken: new (node: EngineNode) => EngineFunctionToken
    ObjectToken: new (...args: never[]) => EngineAllocationToken
    NativeObjectToken: new (
      name: string,
      module?: undefined,
      invoke?: (call: EngineNativeCall) => void,
    ) => EngineToken
  }
  const { UnknownAccessPath } = load('./lib/analysis/accesspaths.js') as {
    UnknownAccessPath: { readonly instance: object }
  }
  const { PROMISE_FULFILLED_VALUES } = load('./lib/natives/ecmascript.js') as {
    PROMISE_FULFILLED_VALUES: string
  }
  const { setOptions } = load('./lib/options.js') as {
    setOptions(options: object): void
  }
  const { setLogLevel } = load('./lib/misc/logger.js') as { setLogLevel(level: string): void }

  const sourceFile = sourceFiles(baseDir)
  const validSpan = (span: JellySourceSpan): JellySourceSpan => {
    const source = sourceFile(span.file)
    if (
      !source ||
      !Number.isSafeInteger(span.start) ||
      !Number.isSafeInteger(span.end) ||
      span.start < 0 ||
      span.end <= span.start ||
      span.end > source.text.length ||
      (span.sha256 !== undefined && span.sha256 !== source.sha256)
    ) {
      throw new Error('Invalid Jelly source span for ' + span.file)
    }
    return { file: source.file, start: span.start, end: span.end, sha256: source.sha256 }
  }
  const nodeSpan = (node: EngineNode): JellySourceSpan | undefined => {
    const path = node.loc?.module?.getPath()
    const { start, end } = node
    if (path === undefined || start == null || end == null || start < 0 || end <= start) return
    const source = sourceFile(path)
    if (source && end <= source.text.length) {
      return { file: source.file, start, end, sha256: source.sha256 }
    }
  }
  const entries = request.entries.map((entry) => {
    const source = sourceFile(entry)
    if (!source) throw new Error('Jelly entry is outside the analysis base directory: ' + entry)
    return source.file
  })
  if (!entries.length) throw new Error('Jelly requires at least one source entry.')
  const queries = (request.queries ?? []).map(validSpan)
  const frameworkCalls = (request.frameworkCalls ?? []).map((call) => ({
    ...call,
    site: validSpan(call.site),
    entry: validSpan(call.entry),
    ...((call.kind === 'publication-scope' ||
      call.kind === 'derivation-build' ||
      call.kind === 'publication-operation') &&
      call.service && { service: validSpan(call.service) }),
    ...(call.publicationSite && { publicationSite: validSpan(call.publicationSite) }),
    ...(call.producerSite && { producerSite: validSpan(call.producerSite) }),
    ...(call.operationRecord && { operationRecord: validSpan(call.operationRecord) }),
  }))
  const resourcePairs = (request.resourcePairs ?? []).map((pair): JellyResourcePair => ({
    site: validSpan(pair.site),
    acquire: validSpan(pair.acquire),
    release: validSpan(pair.release),
    ...(pair.lease && { lease: validSpan(pair.lease) }),
    ...(pair.factory && {
      factory: {
        site: validSpan(pair.factory.site),
        entry: validSpan(pair.factory.entry),
        record: validSpan(pair.factory.record),
        freeze: validSpan(pair.factory.freeze),
        leaseFreeze: validSpan(pair.factory.leaseFreeze),
        argument: pair.factory.argument,
      },
    }),
  }))
  const pairCounts = new Map<string, number>()
  for (const { site } of resourcePairs) {
    const key = spanKey(site)
    pairCounts.set(key, (pairCounts.get(key) ?? 0) + 1)
  }
  const validateEndpoint = ({ install, component, frames }: JellyReactionEndpoint) => ({
    install: validSpan(install),
    component: validSpan(component),
    frames: frames.map(({ site, entry }) => ({ site: validSpan(site), entry: validSpan(entry) })),
  })
  const reactionFlows = (request.reactionFlows ?? []).map((flow): JellyReactionFlow => ({
    site: validSpan(flow.site),
    entry: validSpan(flow.entry),
    runtime: validSpan(flow.runtime),
    caller: validSpan(flow.caller),
    declaration: validSpan(flow.declaration),
    service: validSpan(flow.service),
    component: validSpan(flow.component),
    ...(flow.projection && { projection: validSpan(flow.projection) }),
    owner: validateEndpoint(flow.owner),
    subject: validateEndpoint(flow.subject),
  }))
  const startupFlows = (request.startupFlows ?? []).map((flow): JellyStartupFlow => ({
    component: validSpan(flow.component),
    activation: validSpan(flow.activation),
    site: validSpan(flow.site),
    entry: validSpan(flow.entry),
    drivers: flow.drivers.map(({ site, acquire, release, lease }) => ({
      site: validSpan(site),
      acquire: validSpan(acquire),
      release: validSpan(release),
      lease: validSpan(lease),
    })),
    provisions: flow.provisions?.map(({ site, service }) => ({
      site: validSpan(site),
      service: validSpan(service),
    })),
  }))
  const timerFlows = (request.timerFlows ?? []).map((flow): JellyTimerFlow => ({
    kind: flow.kind,
    ref: flow.ref,
    component: validSpan(flow.component),
    activation: validSpan(flow.activation),
    site: validSpan(flow.site),
    entry: validSpan(flow.entry),
    delay: validSpan(flow.delay),
    ...(flow.options && { options: validSpan(flow.options) }),
    operations: flow.operations.map(({ site, use, service, provision, member, entry }) => ({
      site: validSpan(site),
      use: validSpan(use),
      service: validSpan(service),
      provision: validSpan(provision),
      member,
      entry: validSpan(entry),
    })),
    signals: flow.signals.map(validSpan),
  }))
  const middlewareFlows = (request.middlewareFlows ?? []).map((flow): JellyMiddlewareFlow => ({
    ...flow,
    site: validSpan(flow.site),
    use: validSpan(flow.use),
    scopeSite: validSpan(flow.scopeSite),
    scopeEntry: validSpan(flow.scopeEntry),
    service: validSpan(flow.service),
    projection: validSpan(flow.projection),
    selector: validSpan(flow.selector),
    registrations: flow.registrations.map((registration) => ({
      ...registration,
      site: validSpan(registration.site),
      use: validSpan(registration.use),
      component: validSpan(registration.component),
      activation: validSpan(registration.activation),
      entry: validSpan(registration.entry),
      projection: validSpan(registration.projection),
      selector: validSpan(registration.selector),
      order: validSpan(registration.order),
      next: registration.next && { ...registration.next, site: validSpan(registration.next.site) },
    })),
  }))
  const multicastFlows = (request.multicastFlows ?? []).map((flow): JellyMulticastFlow => {
    const registration = <T extends (typeof flow.registrations)[number]>(entry: T): T => ({
      ...entry,
      component: validSpan(entry.component),
      activation: validSpan(entry.activation),
      use: validSpan(entry.use),
      site: validSpan(entry.site),
      entry: validSpan(entry.entry),
      ...(entry.projection && { projection: validSpan(entry.projection) }),
    })
    const common = {
      site: validSpan(flow.site),
      member: flow.member,
      service: validSpan(flow.service),
      ...(flow.definition && { definition: validSpan(flow.definition) }),
      registrations: flow.registrations.map(registration),
    }
    if ('publisher' in flow) {
      const { publisher } = flow
      return {
        ...common,
        publisher: {
          root: {
            ...registration(publisher.root),
            service: validSpan(publisher.root.service),
            ...(publisher.root.definition && { definition: validSpan(publisher.root.definition) }),
          },
          scopes: publisher.scopes.map(({ site, entry }) => ({
            site: validSpan(site),
            entry: validSpan(entry),
          })),
          context: validSpan(publisher.context),
          ...(publisher.port && {
            port: {
              call: validSpan(publisher.port.call),
              helper: validSpan(publisher.port.helper),
              methodCall: validSpan(publisher.port.methodCall),
            },
          }),
          use: validSpan(publisher.use),
          projection: validSpan(publisher.projection),
        },
      }
    }
    return {
      ...common,
      self: validSpan(flow.self),
      provider: {
        ...flow.provider,
        component: validSpan(flow.provider.component),
        activation: validSpan(flow.provider.activation),
        startup: validSpan(flow.provider.startup),
        startupEntry: validSpan(flow.provider.startupEntry),
        provision: validSpan(flow.provider.provision),
        implementation: validSpan(flow.provider.implementation),
        entry: validSpan(flow.provider.entry),
      },
    }
  })
  const hostIngressFlows = (request.hostIngressFlows ?? []).map((flow): JellyHostIngressFlow => ({
    site: validSpan(flow.site),
    capture: { site: validSpan(flow.capture.site), entry: validSpan(flow.capture.entry) },
    adapter: { site: validSpan(flow.adapter.site), entry: validSpan(flow.adapter.entry) },
    registration: {
      ...flow.registration,
      site: validSpan(flow.registration.site),
      component: validSpan(flow.registration.component),
      activation: validSpan(flow.registration.activation),
      entry: validSpan(flow.registration.entry),
    },
  }))
  const endpointCalls = (endpoint: JellyReactionEndpoint) => [
    endpoint.install,
    endpoint.component,
    ...endpoint.frames.map(({ site }) => site),
  ]
  const requestedCalls = new Set([
    ...frameworkCalls.map(({ site }) => spanKey(site)),
    ...hostIngressFlows.flatMap(({ site, registration }) =>
      [site, registration.site, registration.component].map(spanKey),
    ),
    ...resourcePairs.flatMap(({ site, factory }) =>
      factory ? [site, factory.site, factory.freeze, factory.leaseFreeze].map(spanKey) : [],
    ),
    ...middlewareFlows.flatMap(({ site, use, scopeSite, service, projection, registrations }) =>
      [
        site,
        use,
        scopeSite,
        service,
        projection,
        ...registrations.flatMap(({ site, use, component, projection }) => [
          site,
          use,
          component,
          projection,
        ]),
      ].map(spanKey),
    ),
    ...multicastFlows.flatMap((flow) => {
      const { site, service, definition, registrations } = flow
      const registration = ({ component, site, use, projection }: (typeof registrations)[number]) =>
        projection ? [component, site, use, projection] : [component, site, use]
      const calls =
        'publisher' in flow
          ? [
              flow.publisher.use,
              flow.publisher.projection,
              ...registration(flow.publisher.root),
              flow.publisher.root.service,
              flow.publisher.root.definition ?? flow.publisher.root.service,
              ...flow.publisher.scopes.map(({ site }) => site),
              ...(flow.publisher.port
                ? [flow.publisher.port.call, flow.publisher.port.methodCall]
                : []),
            ]
          : [
              flow.self,
              flow.provider.component,
              flow.provider.startup,
              flow.provider.provision,
              flow.provider.implementation,
            ]
      return [
        site,
        service,
        definition ?? service,
        ...calls,
        ...registrations.flatMap(registration),
      ].map(spanKey)
    }),
    ...timerFlows.flatMap(({ site, component, operations }) =>
      [
        site,
        component,
        ...operations.flatMap(({ site, use, service, provision }) => [site, use, service, provision]),
      ].map(spanKey),
    ),

    ...startupFlows.flatMap(({ site, component, drivers, provisions }) =>
      [
        site,
        component,
        ...drivers.map(({ site }) => site),
        ...(provisions?.flatMap(({ site, service }) => [site, service]) ?? []),
      ].map(spanKey),
    ),
    ...reactionFlows.flatMap((flow) =>
      [
        flow.site,
        flow.runtime,
        flow.caller,
        flow.component,
        ...endpointCalls(flow.owner),
        ...endpointCalls(flow.subject),
      ].map(spanKey),
    ),
  ])
  const paths = new Map<string, { path: EnginePath; operation: EngineOperations } | null>()
  const original = Operations.prototype.callFunction
  const loadModule = Operations.prototype.loadModule
  const moduleLoads = new Map<string, JellyModuleLoad>()
  if (request.observeModuleLoads) {
    Operations.prototype.loadModule = function (mode, specifier, result, path) {
      const loaded = loadModule.call(this, mode, specifier, result, path)
      const site = nodeSpan(path.node)
      if (site) {
        const from = { site, specifier, mode }
        const file = loaded?.isIncluded && loaded.getPath?.()
        const load: JellyModuleLoad = isBuiltin(specifier)
          ? { ...from, kind: 'builtin' }
          : file
            ? { ...from, kind: 'resolved', file }
            : { ...from, kind: loaded ? 'opaque' : 'unresolved' }
        moduleLoads.set(JSON.stringify([spanKey(site), specifier, mode, file]), load)
      }
      return loaded
    }
  }
  if (requestedCalls.size) {
    Operations.prototype.callFunction = function (path) {
      const site = nodeSpan(path.node)
      if (site) {
        const key = spanKey(site)
        if (requestedCalls.has(key)) {
          const previous = paths.get(key)
          if (previous === undefined) paths.set(key, { path, operation: this })
          else if (previous && previous.path.node !== path.node) paths.set(key, null)
        }
      }
      original.call(this, path)
    }
  }
  const solver = new Solver()
  if (request.projectConfig) {
    const config = realpathSync(resolve(baseDir, request.projectConfig))
    useProjectConfig(solver.globalState.tsModuleResolver, compiler, config, baseDir)
  }
  setOptions({
    basedir: baseDir,
    printProgress: false,
    tty: false,
    ignoreDependencies: request.ignoreDependencies ?? false,
    excludePackages: request.opaquePackages,
    timeout: request.timeoutSeconds,
    spread: request.spread ?? false,
    approx: false,
  })
  setLogLevel('error')
  try {
    await analyzeFiles(entries, solver)
  } finally {
    Operations.prototype.callFunction = original
    Operations.prototype.loadModule = loadModule
  }

  if (solver.diagnostics.timeout) {
    return stopped('timeout', budgetFor(request))
  }
  const f = solver.fragmentState
  const global = solver.globalState
  const functionSpans = new Map<EngineFunctionInfo, JellySourceSpan>()
  const functions = new Map<string, EngineNode | null>()
  for (const [node, info] of global.functionInfos) {
    const span = nodeSpan(node)
    if (!span) continue
    functionSpans.set(info, span)
    const key = spanKey(span)
    functions.set(key, functions.has(key) ? null : node)
  }
  const queried = new Set(queries.map(spanKey))
  for (const flow of hostIngressFlows) {
    for (const site of [flow.site, flow.capture.site, flow.adapter.site]) {
      const key = spanKey(site)
      if (queried.has(key)) continue
      queried.add(key)
      queries.push(site)
    }
  }
  const observations = (): JellyCallObservation[] => {
    const calls = new Map<string, EngineNode | null>()
    for (const node of f.callLocations) {
      const span = nodeSpan(node)
      if (!span) continue
      const key = spanKey(span)
      if (queried.has(key)) calls.set(key, calls.has(key) ? null : node)
    }
    return queries.map((site) => {
      const node = calls.get(spanKey(site))
      const targets = new Map<string, JellySourceSpan>()
      if (node) {
        for (const info of f.callToFunction.get(node) ?? []) {
          const span = functionSpans.get(info)
          if (span) targets.set(spanKey(span), span)
        }
      }
      return {
        site,
        status: node ? 'mapped' : 'unmapped',
        targets: [...targets.values()].sort((a, b) =>
          a.file === b.file ? a.start - b.start || a.end - b.end : a.file < b.file ? -1 : 1,
        ),
        native: !!node && f.nativeCallLocations.has(node),
        external: !!node && f.externalCallLocations.has(node),
      }
    })
  }

  const raw = observations()
  const modeledCalls: JellyModeledCall[] = []
  const modeledKeys = new Set<string>()
  const unresolved: { site: JellySourceSpan; reason: string }[] = []
  const addModeled = (
    kind: JellyModeledCall['kind'],
    site: JellySourceSpan,
    entry: JellySourceSpan,
    publication?: PublicationLink,
    registration?: JellySourceSpan,
  ) => {
    const key = JSON.stringify([
      kind,
      spanKey(site),
      spanKey(entry),
      publication && [
        spanKey(publication.publicationSite),
        spanKey(publication.producerSite),
        spanKey(publication.operationRecord),
        publication.member,
      ],
      registration && spanKey(registration),
    ])
    if (!modeledKeys.has(key)) {
      modeledKeys.add(key)
      modeledCalls.push({ kind, site, entry, ...publication, ...(registration && { registration }) })
    }
  }
  const scopes = new Map<string, EngineToken>()
  const scopeAt = (key: string): EngineToken => {
    const existing = scopes.get(key)
    if (existing) return existing
    const scope = global.canonicalizeToken(new NativeObjectToken('cordis:scope:' + key))
    scopes.set(key, scope)
    solver.addTokenConstraint(withScope, solver.varProducer.objPropVar(scope, 'withScope'))
    return scope
  }
  const childScopeAt = (site: JellySourceSpan) => scopeAt('child:' + spanKey(site))
  const withScope = global.canonicalizeToken(
    new NativeObjectToken('cordis:withScope', undefined, ({ path, callArgs, op }) => {
      const [body] = callArgs
      const site = nodeSpan(path.node)
      if (!site || callArgs.length !== 1 || body.type === 'SpreadElement') return
      const callback = op.expVar(body, path)
      const caller = global.getEnclosingFunctionOrModule(path)
      // Jelly reserves the low 16 bits for listener kinds. This value is unused at the pin.
      solver.addForAllTokensConstraint(callback, 65534, { n: path.node, t: withScope }, (token) => {
        if (!(token instanceof FunctionToken)) return
        const entry = nodeSpan(token.fun)
        if (!entry) return
        const child = childScopeAt(site)
        // The outer promise also covers scope cleanup. Leave its result opaque.
        op.callFunctionTokenBound(token, undefined, caller, [child], undefined, false, path, {
          native: true,
        })
        addModeled('with-scope', site, entry)
      })
    }),
  )
  const resourceEntries = new Map<string, Set<EngineNode>>()
  const d = solver.diagnostics
  const interrupted = () =>
    d.aborted || d.timeout || d.waveLimitReached > 0 || d.indirectionsLimitReached > 0
  const vp = solver.varProducer
  const publicationBodies = new Map<string, { service: JellySourceSpan; facade: EngineToken }>()
  const derivations = new Map<
    string,
    {
      entry: EngineNode
      service: JellySourceSpan
      result: EngineVariable
    }
  >()
  const publicationCalls: FrameworkCallCandidate[] = []
  let modeledBoundaryConstraints = false
  for (const call of frameworkCalls) {
    if (interrupted()) {
      unresolved.push({ site: call.site, reason: 'Jelly stopped before framework modeling.' })
      continue
    }
    if (call.kind === 'publication-operation') {
      publicationCalls.push(call)
      continue
    }
    const record = paths.get(spanKey(call.site))
    const entry = functions.get(spanKey(call.entry))
    const args = record?.path.node.arguments
    if (
      !record ||
      record.path.node.type !== 'CallExpression' ||
      !entry ||
      !args ||
      args.some((argument) => argument.type === 'SpreadElement') ||
      !Number.isSafeInteger(call.argumentOffset) ||
      call.argumentOffset < 0 ||
      call.argumentOffset > args.length ||
      (call.kind === 'resource-acquire' &&
        (args.length !== 2 || call.argumentOffset !== args.length || call.scopeIndex !== undefined)) ||
      (call.scopeIndex !== undefined &&
        (!Number.isSafeInteger(call.scopeIndex) ||
          call.scopeIndex < 0 ||
          call.scopeIndex > args.length - call.argumentOffset ||
          entry.params?.[call.scopeIndex]?.type !== 'Identifier'))
    ) {
      unresolved.push({
        site: call.site,
        reason: 'The framework site or entry could not be bound exactly.',
      })
      continue
    }
    const { operation, path } = record
    if (call.kind === 'publication-scope' || call.kind === 'derivation-build') {
      const capturesPublication = call.kind === 'publication-scope'
      const expectedLength = capturesPublication ? 2 : 3
      const service = call.service
      const callback =
        args.length === expectedLength && operation.expVar(args[expectedLength - 1], path)
      const key = spanKey(call.site)
      if (
        !callback ||
        !service ||
        call.argumentOffset !== expectedLength ||
        call.scopeIndex !== undefined ||
        !entry.params ||
        entry.generator ||
        entry.params.length > (capturesPublication ? 1 : 2) ||
        (capturesPublication && entry.params.some((parameter) => parameter.type !== 'Identifier')) ||
        (capturesPublication ? publicationBodies.has(key) : derivations.has(key))
      ) {
        unresolved.push({
          site: call.site,
          reason: 'The publication syntax or callback could not be bound exactly.',
        })
        continue
      }
      const facade = capturesPublication
        ? global.canonicalizeToken(new NativeObjectToken('cordis:publication:' + key))
        : undefined
      const result = capturesPublication
        ? undefined
        : vp.intermediateVar(path.node, 'Cordis derived operation table')
      if (facade) publicationBodies.set(key, { service, facade })
      if (result) derivations.set(key, { entry, service, result })
      const target = global.canonicalizeToken(new FunctionToken(entry))
      const caller = global.getEnclosingFunctionOrModule(path)
      const seen = new Set<EngineToken>()
      solver.addForAllTokensConstraint(callback, 65532, { n: path.node, t: target }, (token) => {
        if (seen.has(token)) return
        seen.add(token)
        if (token !== target) {
          unresolved.push({
            site: call.site,
            reason: 'The framework callback has an additional unresolved value.',
          })
          return
        }
        operation.callFunctionTokenBound(
          target,
          undefined,
          caller,
          facade ? [facade] : [],
          undefined,
          false,
          path,
          { native: true },
        )
        // The caller normally discards ctx.derive's result. Its private builder result is still retained.
        if (result) solver.addSubsetConstraint(vp.returnVar(entry), result)
        addModeled(call.kind, call.site, call.entry)
      })
      modeledBoundaryConstraints = true
      continue
    }
    const argumentsToEntry: (EngineVariable | EngineToken | undefined)[] = args
      .slice(call.argumentOffset)
      .map((argument) => operation.expVar(argument, path))
    if (call.scopeIndex !== undefined) {
      argumentsToEntry.splice(
        call.scopeIndex,
        0,
        scopeAt('entry:' + spanKey(call.site) + ':' + spanKey(call.entry)),
      )
    }
    const token = global.canonicalizeToken(new FunctionToken(entry))
    operation.callFunctionTokenBound(
      token,
      undefined,
      global.getEnclosingFunctionOrModule(path),
      argumentsToEntry,
      // Dispatch and resource acquisition return framework wrappers.
      call.kind === 'provider-operation' ? operation.expVar(path.node, path) : undefined,
      false,
      path,
      { native: true },
    )
    addModeled(call.kind, call.site, call.entry)
    if (call.kind === 'resource-acquire') {
      const key = spanKey(call.site)
      const previous = resourceEntries.get(key)
      if (previous) previous.add(entry)
      else resourceEntries.set(key, new Set([entry]))
    }
  }

  function observeFulfilled(
    input: EngineVariable,
    key: number,
    node: EngineNode,
    accept: (token: EngineToken) => void,
    context?: EngineToken,
  ): void {
    const promises = new Set<EngineToken>()
    const listen = (variable: EngineVariable, origin?: EngineToken) => {
      solver.addForAllTokensConstraint(variable, key, { n: node, t: origin }, (token) => {
        if (token instanceof AllocationSiteToken && token.kind === 'Promise') {
          if (!promises.has(token)) {
            promises.add(token)
            listen(vp.objPropVar(token, PROMISE_FULFILLED_VALUES), token)
          }
        } else {
          accept(token)
        }
      })
    }
    listen(input, context)
  }

  type HeldMember = {
    entry: EngineNode
    target: EngineVariable
    receiver: EngineVariable
    link: PublicationLink
  }
  const publicationCallCounts = new Map<string, number>()
  for (const { site } of publicationCalls) {
    const key = spanKey(site)
    publicationCallCounts.set(key, (publicationCallCounts.get(key) ?? 0) + 1)
  }
  const publicationMembers = new Map<string, { token: EngineToken; sites: Map<string, HeldMember> }>()
  for (const call of publicationCalls) {
    const { publicationSite, producerSite, operationRecord, member, service } = call
    const lease = publicationSite && publicationBodies.get(spanKey(publicationSite))
    const producer = producerSite && derivations.get(spanKey(producerSite))
    const record = paths.get(spanKey(call.site))
    const entry = functions.get(spanKey(call.entry))
    const siteKey = spanKey(call.site)
    const candidate =
      producer &&
      operationRecord &&
      directOwnRecordReturns(producer.entry).find((node) => {
        const span = nodeSpan(node)
        return span && spanKey(span) === spanKey(operationRecord)
      })
    if (
      !publicationSite ||
      !producerSite ||
      !operationRecord ||
      !member ||
      !service ||
      !lease ||
      !producer ||
      !record ||
      !entry ||
      !candidate ||
      publicationCallCounts.get(siteKey) !== 1 ||
      spanKey(lease.service) !== spanKey(service) ||
      spanKey(producer.service) !== spanKey(service) ||
      driverFunction(ownDataProperties(candidate)?.get(member)) !== entry ||
      record.path.node.type !== 'CallExpression' ||
      call.argumentOffset !== 0 ||
      call.scopeIndex !== undefined
    ) {
      unresolved.push({
        site: call.site,
        reason: 'The publication member does not match a modeled lease and private operation table.',
      })
      continue
    }
    const key = JSON.stringify([spanKey(publicationSite), member])
    let binding = publicationMembers.get(key)
    if (!binding) {
      const sites = new Map<string, HeldMember>()
      const token = global.canonicalizeToken(
        new NativeObjectToken(
          'cordis:publication-member:' + key,
          undefined,
          ({ path, callArgs, op }) => {
            const site = nodeSpan(path.node)
            const selected = site && sites.get(spanKey(site))
            if (!site || !selected || callArgs.some((argument) => argument.type === 'SpreadElement'))
              return
            const caller = global.getEnclosingFunctionOrModule(path)
            const args = callArgs.map((argument) => op.expVar(argument, path))
            solver.addForAllTokensConstraint(
              selected.target,
              65530,
              { n: path.node, t: token },
              (target) => {
                // Jelly adds @Unknown to properties of objects it treats as escaping.
                // This field is an authored own function on the exact fresh return record.
                // Keep requiring that function token and leave other concrete values open.
                if (target instanceof AccessPathToken && target.ap === UnknownAccessPath.instance) {
                  return
                }
                if (!(target instanceof FunctionToken) || target.fun !== selected.entry) {
                  unresolved.push({
                    site,
                    reason: 'The held operation table contains an unresolved member value.',
                  })
                  return
                }
                const entry = nodeSpan(target.fun)
                if (!entry) return
                // Invocation completion includes the lease work bookkeeping, so the wrapper stays opaque.
                op.callFunctionTokenBound(
                  target,
                  selected.receiver,
                  caller,
                  args,
                  undefined,
                  false,
                  path,
                  {
                    native: true,
                  },
                )
                addModeled('publication-operation', site, entry, selected.link)
              },
            )
          },
        ),
      )
      binding = { token, sites }
      publicationMembers.set(key, binding)
      solver.addTokenConstraint(token, vp.objPropVar(lease.facade, member))
    }
    const target = vp.intermediateVar(record.path.node, 'Cordis held publication member')
    const receiver = vp.intermediateVar(record.path.node, 'Cordis held publication receiver')
    binding.sites.set(siteKey, {
      entry,
      target,
      receiver,
      link: { publicationSite, producerSite, operationRecord, member },
    })
    // Fit only the fulfilled return of the exact producer to this lease facade.
    // Keys and raw operation tables never flow into the body.
    observeFulfilled(
      producer.result,
      65531,
      record.path.node,
      (token) => {
        if (token instanceof ObjectToken && token.allocSite === candidate) {
          solver.addTokenConstraint(token, receiver)
          solver.addSubsetConstraint(vp.objPropVar(token, member), target)
        } else {
          unresolved.push({
            site: call.site,
            reason: 'The derivation can fulfill with an unresolved operation table.',
          })
        }
      },
      binding.token,
    )
  }

  const returnedLeases = new Map<string, EngineNode | null>()
  if (resourcePairs.some(({ lease }) => lease !== undefined)) {
    for (const fn of global.functionInfos.keys()) {
      for (const value of directOwnRecordReturns(fn)) {
        const span = nodeSpan(value)
        if (span) {
          const key = spanKey(span)
          const previous = returnedLeases.get(key)
          if (previous === undefined) returnedLeases.set(key, value)
          else if (previous !== value) returnedLeases.set(key, null)
        }
      }
    }
  }
  function frozenValue(target: JellySourceSpan, source: JellySourceSpan, enclosing: EngineNode) {
    const record = paths.get(spanKey(target))
    if (!record) return
    const { path, operation } = record
    const call = path.node
    const member = call.callee
    const argument = call.arguments?.[0]
    const span = argument && nodeSpan(argument)
    if (
      call.type !== 'CallExpression' ||
      member?.type !== 'MemberExpression' ||
      member.computed ||
      member.object?.type !== 'Identifier' ||
      member.object.name !== 'Object' ||
      member.property?.type !== 'Identifier' ||
      member.property.name !== 'freeze' ||
      call.arguments?.length !== 1 ||
      argument?.type !== 'ObjectExpression' ||
      !span ||
      spanKey(span) !== spanKey(source) ||
      span.sha256 !== source.sha256 ||
      global.getEnclosingFunctionOrModule(path) !== global.functionInfos.get(enclosing) ||
      !f.nativeCallLocations.has(call) ||
      f.externalCallLocations.has(call) ||
      (f.callToFunction.get(call)?.size ?? 0) > 0
    )
      return
    const operand = operation.expVar(argument, path)
    const result = operation.expVar(call, path)
    if (operand && result) return { operand, result }
  }
  const frozenModeled = new Set<string>()
  let factoryResourceConstraints = false
  const pendingTransfers = resourcePairs.map((pair) => {
    const values = new Map<string, JellySourceSpan>()
    const evidence: {
      pair: JellyResourcePair
      values: Map<string, JellySourceSpan>
      reason?: string
      driverBound?: boolean
    } = { pair, values }
    const key = spanKey(pair.site)
    const record = paths.get(key)
    const driver = record && inlineDriver(record.path.node)
    const acquire = functions.get(spanKey(pair.acquire))
    const release = functions.get(spanKey(pair.release))
    const entries = resourceEntries.get(key)
    if (pair.factory) {
      const { factory, lease } = pair
      const argument = record?.path.node.arguments?.[factory.argument]
      const origin = paths.get(spanKey(factory.site))?.path.node
      const entry = functions.get(spanKey(factory.entry))
      const info = entry && global.functionInfos.get(entry)
      const factoryTargets = origin && f.callToFunction.get(origin)
      const leaseParam = release?.params?.[0]
      if (
        interrupted() ||
        pairCounts.get(key) !== 1 ||
        !record ||
        !argument ||
        argument.type === 'SpreadElement' ||
        record.path.node.arguments?.length !== factory.argument + 1 ||
        !origin ||
        !info ||
        factoryTargets?.size !== 1 ||
        !factoryTargets.has(info) ||
        f.externalCallLocations.has(origin) ||
        !acquire ||
        !release ||
        !lease ||
        release.params?.length !== 1 ||
        leaseParam?.type !== 'Identifier'
      ) {
        evidence.reason = 'Jelly did not resolve the one installed driver factory and its endpoints.'
        return evidence
      }
      const { path, operation } = record
      const driverValue = operation.expVar(argument, path)
      if (!driverValue) {
        evidence.reason = 'The factory-produced driver operand could not be observed.'
        return evidence
      }
      const recordFreeze = entry && frozenValue(factory.freeze, factory.record, entry)
      const leaseFreeze = frozenValue(factory.leaseFreeze, lease, acquire)
      if (!recordFreeze || !leaseFreeze) {
        evidence.reason =
          'Jelly did not bind the installed Object.freeze calls to the native intrinsic.'
        return evidence
      }
      // The pinned native model omits the value returned by Object.freeze. Supply
      // only these two independently identified record identities under the source
      // evidence's standard-intrinsics premise.
      for (const [key, { operand, result }] of [
        [spanKey(factory.freeze), recordFreeze],
        [spanKey(factory.leaseFreeze), leaseFreeze],
      ] as const) {
        if (frozenModeled.has(key)) continue
        frozenModeled.add(key)
        solver.addSubsetConstraint(operand, result)
      }
      factoryResourceConstraints = true
      evidence.driverBound = false
      const receiver = vp.intermediateVar(path.node, 'Cordis exact factory driver')
      const privateResult = vp.intermediateVar(path.node, 'Cordis factory driver private result')
      const fulfilled = vp.intermediateVar(path.node, 'Cordis factory driver fulfilled lease')
      solver.addSubsetConstraint(fulfilled, vp.nodeVar(leaseParam))
      const signal = global.canonicalizeToken(new NativeObjectToken('cordis:resource-signal:' + key))
      solver.addForAllTokensConstraint(driverValue, 65529, { n: path.node }, (token) => {
        const span = token instanceof ObjectToken && nodeSpan(token.allocSite)
        if (
          !span ||
          spanKey(span) !== spanKey(factory.record) ||
          span.sha256 !== factory.record.sha256
        ) {
          evidence.reason ??= 'Jelly found a driver operand outside the installed factory record.'
          return
        }
        solver.addTokenConstraint(token, receiver)
        if (evidence.driverBound) return
        evidence.driverBound = true
        operation.callFunctionTokenBound(
          global.canonicalizeToken(new FunctionToken(acquire)),
          receiver,
          global.getEnclosingFunctionOrModule(path),
          [signal],
          privateResult,
          false,
          path,
          { native: true },
        )
        addModeled('resource-acquire', pair.site, pair.acquire)
      })
      observeFulfilled(privateResult, 65528, path.node, (token) => {
        const span = token instanceof ObjectToken && nodeSpan(token.allocSite)
        if (!span || spanKey(span) !== spanKey(lease) || span.sha256 !== lease.sha256) {
          evidence.reason ??= 'Jelly found a result outside the installed private lease.'
          return
        }
        solver.addSubsetConstraint(receiver, vp.thisVar(release))
        values.set(spanKey(span), span)
        solver.addTokenConstraint(token, fulfilled)
      })
      return evidence
    }
    if (
      !record ||
      !driver ||
      !acquire ||
      !release ||
      driver.acquire !== acquire ||
      driver.release !== release ||
      entries?.size !== 1 ||
      !entries.has(acquire) ||
      pairCounts.get(key) !== 1 ||
      interrupted()
    ) {
      evidence.reason = 'The site and two endpoints do not identify one modeled inline driver.'
      return evidence
    }
    const claimedLease = pair.lease && returnedLeases.get(spanKey(pair.lease))
    if (pair.lease && !claimedLease) {
      evidence.reason = 'The evidenced lease is not one fresh, directly returned data record.'
      return evidence
    }
    const allowed = claimedLease ? new Set([claimedLease]) : new Set(directOwnRecordReturns(acquire))
    const { path, operation } = record
    const raw = vp.intermediateVar(path.node, 'Cordis private driver result')
    const fulfilled = vp.intermediateVar(path.node, 'Cordis private fulfilled lease')
    const receiver = operation.expVar(driver.literal, path)
    if (acquire.type !== 'ArrowFunctionExpression')
      solver.addSubsetConstraint(receiver, vp.thisVar(acquire))
    // A discarded public acquisition can still own a lease. Its facade is a
    // different solver variable from the private driver result and fulfillment.
    solver.addSubsetConstraint(vp.returnVar(acquire), raw)
    solver.addSubsetConstraint(fulfilled, vp.nodeVar(driver.leaseParam))
    observeFulfilled(raw, 65533, path.node, (token) => {
      if (token instanceof ObjectToken && allowed.has(token.allocSite)) {
        const span = nodeSpan(token.allocSite)
        if (span) {
          if (values.size === 0 && release.type !== 'ArrowFunctionExpression') {
            solver.addSubsetConstraint(receiver, vp.thisVar(release))
          }
          values.set(spanKey(span), span)
          solver.addTokenConstraint(token, fulfilled)
          return
        }
      }
      evidence.reason ??= 'Jelly found a result outside the supported non-thenable lease record.'
    })
    return evidence
  })
  const reactions = prepareJellyReactions(
    {
      solver,
      paths,
      functions,
      key: spanKey,
      native: (name) => global.canonicalizeToken(new NativeObjectToken(name)),
      callable: (node) => global.canonicalizeToken(new FunctionToken(node)),
    },
    reactionFlows,
  )
  const startups = prepareJellyStartups(
    {
      solver,
      paths,
      functions,
      key: spanKey,
      span: nodeSpan,
      native: (name, invoke) =>
        global.canonicalizeToken(new NativeObjectToken(name, undefined, invoke)),
      callable: (node) => global.canonicalizeToken(new FunctionToken(node)),
      object: (token) => (token instanceof ObjectToken ? token : undefined),
      escapeMarker: (token) =>
        token instanceof AccessPathToken && token.ap === UnknownAccessPath.instance,
      fields: ownDataProperties,
      fulfillment: observeFulfilled,
      fulfilledProperty: PROMISE_FULFILLED_VALUES,
      modeled: addModeled,
    },
    startupFlows,
  )
  const timers = prepareJellyTimers(
    {
      solver,
      paths,
      functions,
      key: spanKey,
      span: nodeSpan,
      native: (name, invoke) =>
        global.canonicalizeToken(new NativeObjectToken(name, undefined, invoke)),
      scope: scopeAt,
      callable: (node) => global.canonicalizeToken(new FunctionToken(node)),
      object: (token) => (token instanceof ObjectToken ? token : undefined),
      escapeMarker: (token) =>
        token instanceof AccessPathToken && token.ap === UnknownAccessPath.instance,
      fields: ownDataProperties,
      modeled: addModeled,
    },
    timerFlows,
  )
  const middleware = prepareJellyMiddleware(
    {
      solver,
      paths,
      functions,
      key: spanKey,
      span: nodeSpan,
      native: (name, invoke) =>
        global.canonicalizeToken(new NativeObjectToken(name, undefined, invoke)),
      scope: scopeAt,
      callable: (node) => global.canonicalizeToken(new FunctionToken(node)),
      escapeMarker: (token) =>
        token instanceof AccessPathToken && token.ap === UnknownAccessPath.instance,
      fields: ownDataProperties,
      modeled: addModeled,
    },
    middlewareFlows,
  )
  const multicast = prepareJellyMulticast(
    {
      solver,
      paths,
      functions,
      key: spanKey,
      span: nodeSpan,
      native: (name, invoke) =>
        global.canonicalizeToken(new NativeObjectToken(name, undefined, invoke)),
      scope: scopeAt,
      childScope: childScopeAt,
      callable: (node) => global.canonicalizeToken(new FunctionToken(node)),
      escapeMarker: (token) =>
        token instanceof AccessPathToken && token.ap === UnknownAccessPath.instance,
      fields: ownDataProperties,
      modeled: addModeled,
    },
    multicastFlows,
  )
  const hostIngress = prepareJellyHostIngress(
    {
      solver,
      paths,
      functions,
      key: spanKey,
      rawCalls: new Map(raw.map((row) => [spanKey(row.site), row])),
      scope: scopeAt,
      callable: (node) => global.canonicalizeToken(new FunctionToken(node)),
      escapeMarker: (token) =>
        token instanceof AccessPathToken && token.ap === UnknownAccessPath.instance,
      modeled: (site, entry, registration) =>
        addModeled('host-ingress-callback', site, entry, undefined, registration),
    },
    hostIngressFlows,
  )
  async function propagate(): Promise<void> {
    try {
      await solver.propagate('Analyzing')
    } catch (error) {
      if (error instanceof TimeoutException) d.timeout = true
      else if (error instanceof AbortedException) d.aborted = true
      else throw error
    }
    solver.updateDiagnostics()
  }
  if (
    modeledCalls.length ||
    modeledBoundaryConstraints ||
    factoryResourceConstraints ||
    reactions.hasConstraints ||
    startups.hasConstraints ||
    timers.hasConstraints ||
    middleware.hasConstraints ||
    multicast.hasConstraints ||
    hostIngress.hasConstraints
  )
    await propagate()
  const previousCalls = modeledCalls.length
  const reactionDeliveries = reactions.finish((site, entry) =>
    addModeled('reaction-activation', site, entry),
  )
  if (modeledCalls.length > previousCalls && !interrupted()) await propagate()
  if (d.timeout) return stopped('timeout', budgetFor(request))
  unresolved.push(...hostIngress.unresolved())
  const issues: JellyEngineResult['diagnostics']['issues'][number][] = []
  for (const [node, messages] of f.errors) {
    const site = node && nodeSpan(node)
    for (const message of typeof messages === 'string' ? [messages] : messages) {
      issues.push({ message, ...(site && { site }) })
    }
  }
  for (const file of global.filesWithParseErrors) {
    issues.push({ message: 'Jelly could not parse ' + file })
  }
  if (!consistentInputs) issues.push({ message: 'A module changed between Jelly parses.' })
  const opaquePackages = request.opaquePackages ?? []
  if (opaquePackages.length) {
    issues.push({
      message: 'Jelly treated ' + opaquePackages.join(', ') + ' as opaque packages.',
    })
  }
  return {
    engine: jellyEnginePin,
    ...(resolver && { inputs: [...parsedInputs.values()], resolverInputs: resolver.rows() }),
    ...(request.observeModuleLoads && { moduleLoads: [...moduleLoads.values()] }),
    diagnostics: {
      modules: d.modules,
      functions: d.functions,
      errors: d.errors,
      warnings: d.warnings,
      incomplete: d.errors > 0 || interrupted() || !consistentInputs || opaquePackages.length > 0,
      ...(opaquePackages.length && { opaquePackages }),
      issues,
    },
    raw,
    augmented: observations(),
    modeledCalls,
    resourceTransfers: pendingTransfers.map(({ pair, values, reason, driverBound }) => {
      const open =
        reason ??
        (interrupted() ? 'Jelly stopped before completing private fulfillment.' : undefined) ??
        (pair.factory && (!driverBound || !values.size)
          ? 'Jelly did not retain the installed driver operand and its exact private lease.'
          : undefined)
      return {
        ...pair,
        values: [...values.values()],
        status: open ? 'open' : values.size ? 'fulfilled-candidate' : 'no-fulfillment',
        ...(open && { reason: open }),
      }
    }),
    reactionDeliveries,
    startupDeliveries: startups.deliveries(),
    timerDeliveries: timers.deliveries(),
    middlewareDeliveries: middleware.deliveries(),
    multicastDeliveries: multicast.deliveries(),
    unresolved,
  }
}

export type JellyEngineReply =
  | { readonly ok: true; readonly result: JellyEngineResult }
  | { readonly ok: false; readonly error: Error }

const defaultTimeoutSeconds = 60
const defaultMemoryLimitMiB = 768
const maximumTimerMilliseconds = 2_147_483_647

interface ExecutionBudget {
  readonly timeoutSeconds: number
  readonly memoryLimitMiB: number
}

function budgetFor(request: JellyEngineRequest): ExecutionBudget {
  const timeoutSeconds = request.timeoutSeconds ?? defaultTimeoutSeconds
  const memoryLimitMiB = request.memoryLimitMiB ?? defaultMemoryLimitMiB
  if (
    !Number.isFinite(timeoutSeconds) ||
    timeoutSeconds <= 0 ||
    timeoutSeconds * 1_000 > maximumTimerMilliseconds
  ) {
    throw new RangeError('Expected a positive Jelly timeout within the Node timer range.')
  }
  if (!Number.isSafeInteger(memoryLimitMiB) || memoryLimitMiB < 32) {
    throw new RangeError('Expected a Jelly memory limit of at least 32 MiB.')
  }
  return { timeoutSeconds, memoryLimitMiB }
}

function normalizeOpaquePackages(packages: readonly string[] = []): string[] {
  const packageName = /^(?:@[a-z0-9][a-z0-9._~-]*\/)?[a-z0-9][a-z0-9._~-]*$/i
  if (
    !Array.isArray(packages) ||
    ![...packages].every((name) => typeof name === 'string' && packageName.test(name))
  ) {
    throw new RangeError('Expected exact package names for Jelly opaque package boundaries.')
  }
  return [...new Set(packages)].sort()
}

function stopped(
  reason: JellyWorkerStop,
  budget: ExecutionBudget,
  detail?: number | NodeJS.Signals | null,
): JellyEngineResult {
  const message =
    reason === 'timeout'
      ? 'Jelly reached its ' + budget.timeoutSeconds + ' second execution deadline.'
      : reason === 'memory-limit'
        ? 'Jelly exhausted its ' + budget.memoryLimitMiB + ' MiB V8 old-space budget.'
        : 'The Jelly worker exited before reporting observations' +
          (detail == null ? '.' : ' (' + detail + ').')
  return {
    engine: jellyEnginePin,
    diagnostics: {
      modules: 0,
      functions: 0,
      errors: 0,
      warnings: 0,
      incomplete: true,
      stopped: reason,
      issues: [{ message }],
    },
    raw: [],
    augmented: [],
    modeledCalls: [],
    resourceTransfers: [],
    reactionDeliveries: [],
    startupDeliveries: [],
    timerDeliveries: [],
    middlewareDeliveries: [],
    multicastDeliveries: [],
    unresolved: [],
  }
}

/** Isolate engine globals and heap failure from CLI and ESLint processes. */
export async function analyzeJelly(request: JellyEngineRequest): Promise<JellyEngineResult> {
  const budget = budgetFor(request)
  const opaquePackages = normalizeOpaquePackages(request.opaquePackages)
  // A bad engine or missing root is a setup error, even with a very short analysis budget.
  const engineDir = verifiedEngineDir(request.engineDir)
  const baseDir = realpathSync(request.baseDir)
  const projectConfig = request.projectConfig && realpathSync(resolve(baseDir, request.projectConfig))
  if (!request.entries.length) throw new Error('Jelly requires at least one source entry.')
  const entries = request.entries.map((entry) => {
    const file = realpathSync(resolve(baseDir, entry))
    if (!insideBaseDirectory(baseDir, file)) {
      throw new Error('Jelly entry is outside the analysis base directory: ' + entry)
    }
    return file
  })
  const runner = realpathSync(fileURLToPath(new URL('./jelly-worker-process.js', import.meta.url)))
  const env = { ...process.env }
  // Analyzer options and preloads belong to this isolated process, even when the host sets NODE_OPTIONS.
  delete env.NODE_OPTIONS
  return new Promise((resolve, reject) => {
    const worker = fork(runner, [], {
      env,
      execArgv: ['--max-old-space-size=' + budget.memoryLimitMiB],
      stdio: ['ignore', 'ignore', 'pipe', 'ipc'],
      serialization: 'advanced',
    })
    let reply: JellyEngineReply | undefined
    let workerError: Error | undefined
    let invalidRequest: { readonly cause: unknown } | undefined
    let expired = false
    let stderr = ''
    worker.stderr?.setEncoding('utf8')
    worker.stderr?.on('data', (text: string) => {
      stderr = (stderr + text).slice(-16_384)
    })
    const timer = setTimeout(() => {
      expired = true
      worker.kill('SIGKILL')
    }, budget.timeoutSeconds * 1_000)
    worker.once('exit', () => clearTimeout(timer))
    worker.once('message', (message: JellyEngineReply) => {
      reply = message
    })
    worker.on('error', (error) => {
      workerError ??= error
    })
    worker.once('close', (code, signal) => {
      clearTimeout(timer)
      if (invalidRequest) reject(invalidRequest.cause)
      else if (workerError && worker.pid === undefined) reject(workerError)
      else if (expired) resolve(stopped('timeout', budget))
      else if (reply && !reply.ok) reject(reply.error)
      else if (reply?.ok && code === 0) resolve(reply.result)
      else if (/^FATAL ERROR: .*heap out of memory/im.test(stderr))
        resolve(stopped('memory-limit', budget))
      else resolve(stopped('worker-exit', budget, signal ?? code))
    })
    try {
      worker.send(
        { ...request, ...budget, engineDir, baseDir, projectConfig, entries, opaquePackages },
        (error) => {
          if (error) {
            workerError ??= error
            worker.kill('SIGKILL')
          }
        },
      )
    } catch (error) {
      invalidRequest = { cause: error }
      worker.kill('SIGKILL')
    }
  })
}
