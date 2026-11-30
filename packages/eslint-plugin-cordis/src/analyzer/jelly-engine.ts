import { createHash } from 'node:crypto'
import { readFileSync, readdirSync, realpathSync } from 'node:fs'
import { createRequire } from 'node:module'
import { isAbsolute, join, relative, resolve, sep } from 'node:path'
import { isMainThread, parentPort, Worker, workerData } from 'node:worker_threads'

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

export interface FrameworkCallCandidate {
  readonly kind: 'provider-operation' | 'callback-dispatch' | 'resource-acquire'
  readonly site: JellySourceSpan
  readonly entry: JellySourceSpan
  readonly argumentOffset: number
  readonly scopeIndex?: number
}

export interface JellyResourcePair {
  readonly site: JellySourceSpan
  readonly acquire: JellySourceSpan
  readonly release: JellySourceSpan
  /** The fresh record independently identified by a supported source handoff. */
  readonly lease?: JellySourceSpan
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
  readonly ignoreDependencies?: boolean
  readonly timeoutSeconds?: number
}

export interface JellyCallObservation {
  readonly site: JellySourceSpan
  readonly status: 'mapped' | 'unmapped'
  readonly targets: readonly JellySourceSpan[]
  readonly native: boolean
  readonly external: boolean
}

export interface JellyModeledCall {
  readonly kind: FrameworkCallCandidate['kind'] | 'with-scope'
  readonly site: JellySourceSpan
  readonly entry: JellySourceSpan
}

export interface JellyEngineResult {
  readonly engine: typeof jellyEnginePin
  readonly diagnostics: {
    readonly modules: number
    readonly functions: number
    readonly errors: number
    readonly warnings: number
    readonly incomplete: boolean
    readonly issues: readonly { readonly message: string; readonly site?: JellySourceSpan }[]
  }
  readonly raw: readonly JellyCallObservation[]
  readonly augmented: readonly JellyCallObservation[]
  readonly modeledCalls: readonly JellyModeledCall[]
  readonly resourceTransfers: readonly JellyResourceTransfer[]
  readonly unresolved: readonly { readonly site: JellySourceSpan; readonly reason: string }[]
}

type EngineVariable = object
type EngineToken = object
type EngineFunctionInfo = object

interface EngineNode {
  readonly type: string
  readonly start?: number | null
  readonly end?: number | null
  readonly loc?: { readonly module?: { getPath(): string } } | null
  readonly arguments?: EngineNode[]
  readonly params?: EngineNode[]
  readonly body?: EngineNode | EngineNode[]
  readonly argument?: EngineNode
  readonly properties?: EngineNode[]
  readonly key?: EngineNode
  readonly name?: string
  readonly value?: unknown
  readonly kind?: string
  readonly computed?: boolean
  readonly generator?: boolean
}

interface EnginePath {
  readonly node: EngineNode
}

interface EngineFunctionToken extends EngineToken {
  readonly fun: EngineNode
}

interface EngineAllocationToken extends EngineToken {
  readonly kind: string
  readonly allocSite: EngineNode
}

interface EngineOperations {
  callFunction(path: EnginePath): void
  expVar(node: EngineNode, path: EnginePath): EngineVariable | undefined
  callFunctionTokenBound(
    token: EngineFunctionToken,
    base: undefined,
    caller: object,
    args: (EngineToken | EngineVariable | undefined)[],
    result: EngineVariable | undefined,
    construct: false,
    path: EnginePath,
    kind: { native: true },
  ): void
}

interface EngineNativeCall {
  readonly path: EnginePath
  readonly callArgs: EngineNode[]
  readonly op: EngineOperations
}

interface EngineSolver {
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

function verifiedEngine(engineDir: string) {
  const root = realpathSync(engineDir)
  const packageFile = join(root, 'package.json')
  const metadata = JSON.parse(readFileSync(packageFile, 'utf8'))
  const library = join(root, 'lib')
  const hash = createHash('sha256')
  const names = readdirSync(library, { recursive: true, encoding: 'utf8' })
    .filter((file) => file.endsWith('.js'))
    .sort()
  for (const name of names) {
    hash.update(name.split(sep).join('/') + '\0')
    hash.update(readFileSync(join(library, name)))
    hash.update('\0')
  }
  if (
    metadata.name !== '@cs-au-dk/jelly' ||
    metadata.version !== jellyEnginePin.version ||
    sha256(readFileSync(join(root, 'package-lock.json'))) !== jellyEnginePin.packageLockSha256 ||
    hash.digest('hex') !== jellyEnginePin.compiledJavaScriptSha256
  ) {
    throw new Error('Expected the offline build of pinned Jelly revision ' + jellyEnginePin.revision)
  }
  return createRequire(packageFile)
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

function directLeaseReturns(functionNode: EngineNode): EngineNode[] {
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

function sourceFiles(baseDir: string) {
  const files = new Map<string, { file: string; text: string; sha256: string } | undefined>()
  return (path: string) => {
    if (files.has(path)) return files.get(path)
    const file = realpathSync(resolve(baseDir, path))
    const local = relative(baseDir, file)
    if (local === '..' || local.startsWith('..' + sep) || isAbsolute(local)) {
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

async function observe(request: JellyEngineRequest): Promise<JellyEngineResult> {
  const load = verifiedEngine(request.engineDir)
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
  const { AllocationSiteToken, FunctionToken, NativeObjectToken, ObjectToken } = load(
    './lib/analysis/tokens.js',
  ) as {
    AllocationSiteToken: new (...args: never[]) => EngineAllocationToken
    FunctionToken: new (node: EngineNode) => EngineFunctionToken
    ObjectToken: new (...args: never[]) => EngineAllocationToken
    NativeObjectToken: new (
      name: string,
      module?: undefined,
      invoke?: (call: EngineNativeCall) => void,
    ) => EngineToken
  }
  const { PROMISE_FULFILLED_VALUES } = load('./lib/natives/ecmascript.js') as {
    PROMISE_FULFILLED_VALUES: string
  }
  const { setOptions } = load('./lib/options.js') as {
    setOptions(options: object): void
  }
  const { setLogLevel } = load('./lib/misc/logger.js') as { setLogLevel(level: string): void }

  const baseDir = realpathSync(request.baseDir)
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
  }))
  const resourcePairs = (request.resourcePairs ?? []).map((pair): JellyResourcePair => ({
    site: validSpan(pair.site),
    acquire: validSpan(pair.acquire),
    release: validSpan(pair.release),
    ...(pair.lease && { lease: validSpan(pair.lease) }),
  }))
  const pairCounts = new Map<string, number>()
  for (const { site } of resourcePairs) {
    const key = spanKey(site)
    pairCounts.set(key, (pairCounts.get(key) ?? 0) + 1)
  }
  const requestedCalls = new Set(frameworkCalls.map(({ site }) => spanKey(site)))
  const paths = new Map<string, { path: EnginePath; operation: EngineOperations } | null>()
  const original = Operations.prototype.callFunction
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
    useProjectConfig(
      solver.globalState.tsModuleResolver,
      load('typescript') as typeof import('typescript'),
      config,
      baseDir,
    )
  }
  setOptions({
    basedir: baseDir,
    printProgress: false,
    tty: false,
    ignoreDependencies: request.ignoreDependencies ?? false,
    timeout: request.timeoutSeconds,
    approx: false,
  })
  setLogLevel('error')
  try {
    await analyzeFiles(entries, solver)
  } finally {
    Operations.prototype.callFunction = original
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
  ) => {
    const key = JSON.stringify([kind, spanKey(site), spanKey(entry)])
    if (!modeledKeys.has(key)) {
      modeledKeys.add(key)
      modeledCalls.push({ kind, site, entry })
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
        const child = scopeAt('child:' + spanKey(site))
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
  for (const call of frameworkCalls) {
    if (interrupted()) {
      unresolved.push({ site: call.site, reason: 'Jelly stopped before framework modeling.' })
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

  const returnedLeases = new Map<string, EngineNode | null>()
  if (resourcePairs.some(({ lease }) => lease !== undefined)) {
    for (const fn of global.functionInfos.keys()) {
      for (const value of directLeaseReturns(fn)) {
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
  const pendingTransfers = resourcePairs.map((pair) => {
    const values = new Map<string, JellySourceSpan>()
    const evidence: { pair: JellyResourcePair; values: Map<string, JellySourceSpan>; reason?: string } =
      { pair, values }
    const key = spanKey(pair.site)
    const record = paths.get(key)
    const driver = record && inlineDriver(record.path.node)
    const acquire = functions.get(spanKey(pair.acquire))
    const release = functions.get(spanKey(pair.release))
    const entries = resourceEntries.get(key)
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
    const allowed = claimedLease ? new Set([claimedLease]) : new Set(directLeaseReturns(acquire))
    const { path, operation } = record
    const vp = solver.varProducer
    const raw = vp.intermediateVar(path.node, 'Cordis private driver result')
    const fulfilled = vp.intermediateVar(path.node, 'Cordis private fulfilled lease')
    const receiver = operation.expVar(driver.literal, path)
    if (acquire.type !== 'ArrowFunctionExpression')
      solver.addSubsetConstraint(receiver, vp.thisVar(acquire))
    // A discarded public acquisition can still own a lease. Its facade is a
    // different solver variable from the private driver result and fulfillment.
    solver.addSubsetConstraint(vp.returnVar(acquire), raw)
    solver.addSubsetConstraint(fulfilled, vp.nodeVar(driver.leaseParam))
    const inspected = new Set<EngineToken>()
    const listen = (input: EngineVariable, origin?: EngineToken) => {
      // Reserve a distinct listener kind from withScope and upstream Jelly.
      solver.addForAllTokensConstraint(input, 65533, { n: path.node, t: origin }, (token) => {
        if (token instanceof AllocationSiteToken && token.kind === 'Promise') {
          if (!inspected.has(token)) {
            inspected.add(token)
            listen(vp.objPropVar(token, PROMISE_FULFILLED_VALUES), token)
          }
          return
        }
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
    }
    listen(raw)
    return evidence
  })
  if (modeledCalls.length) {
    try {
      await solver.propagate('Analyzing')
    } catch (error) {
      if (error instanceof TimeoutException) d.timeout = true
      else if (error instanceof AbortedException) d.aborted = true
      else throw error
    }
    solver.updateDiagnostics()
  }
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
  return {
    engine: jellyEnginePin,
    diagnostics: {
      modules: d.modules,
      functions: d.functions,
      errors: d.errors,
      warnings: d.warnings,
      incomplete: d.errors > 0 || interrupted(),
      issues,
    },
    raw,
    augmented: observations(),
    modeledCalls,
    resourceTransfers: pendingTransfers.map(({ pair, values, reason }) => {
      const open =
        reason ?? (interrupted() ? 'Jelly stopped before completing private fulfillment.' : undefined)
      return {
        ...pair,
        values: [...values.values()],
        status: open ? 'open' : values.size ? 'fulfilled-candidate' : 'no-fulfillment',
        ...(open && { reason: open }),
      }
    }),
    unresolved,
  }
}

type EngineReply =
  | { readonly ok: true; readonly result: JellyEngineResult }
  | { readonly ok: false; readonly error: Error }

/** Query a separate engine worker so process-local options and hooks cannot cross requests. */
export function analyzeJelly(request: JellyEngineRequest): Promise<JellyEngineResult> {
  return new Promise((resolve, reject) => {
    const worker = new Worker(new URL(import.meta.url), {
      workerData: { cordisJelly: request },
      execArgv: [],
      stdout: true,
      stderr: true,
    })
    worker.stdout.resume()
    worker.stderr.resume()
    worker.once('message', (reply: EngineReply) => {
      if (reply.ok) resolve(reply.result)
      else reject(reply.error)
    })
    worker.once('error', reject)
    worker.once('exit', (code) => {
      reject(new Error('The Jelly worker exited before reporting observations (exit ' + code + ').'))
    })
  })
}

if (!isMainThread && parentPort && workerData?.cordisJelly) {
  const port = parentPort
  const send = (reply: EngineReply) => {
    port.postMessage(reply)
    port.close()
  }
  void observe(workerData.cordisJelly as JellyEngineRequest).then(
    (result) => send({ ok: true, result }),
    (cause) => send({ ok: false, error: cause instanceof Error ? cause : new Error(String(cause)) }),
  )
}
