import { createHash, randomUUID } from 'node:crypto'
import {
  mkdtempSync,
  mkdirSync,
  readdirSync,
  readFileSync,
  realpathSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from 'node:fs'
import { createRequire, registerHooks } from 'node:module'
import { tmpdir } from 'node:os'
import { dirname, join, posix, relative, sep } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { types } from 'node:util'
import ts from 'typescript'
import { observeSourceCatalog } from './source-catalog-observation.mjs'

const runtimeDirectory = fileURLToPath(new URL('../../packages/cordis-safe/', import.meta.url))
const runtimeModule = 'runtime/lib/index.js'
const analyzerHome = fileURLToPath(
  new URL('../../packages/eslint-plugin-cordis/lib/analyzer/', import.meta.url),
)
const fromHere = createRequire(import.meta.url)
const typescriptHome = dirname(realpathSync(fromHere.resolve('typescript/package.json')))
const typescriptEngine = realpathSync(fromHere.resolve('typescript'))
const artifacts = new WeakMap()
const intrinsics = new Set(['node:async_hooks', 'node:events', 'node:timers', 'node:util'])
const factories = new Set([
  'defineComponent',
  'defineRealm',
  'defineService',
  'defineProtocol',
  'local',
])
const unsupported = new Set([
  'require',
  'eval',
  'Function',
  'createRequire',
  'process',
  'module',
  'global',
  'globalThis',
])
const hash = (bytes) => createHash('sha256').update(bytes).digest('hex')
const own = (record, key) => Object.hasOwn(record, key)

function requireEvidence(condition, message) {
  if (!condition) throw new TypeError(`Cannot attest source catalog. ${message}`)
}

function dataRecord(input) {
  requireEvidence(input && typeof input === 'object' && !types.isProxy(input), 'Expected plain data.')
  const prototype = Object.getPrototypeOf(input)
  requireEvidence(prototype === null || prototype === Object.prototype, 'Expected plain data.')
  const record = Object.create(null)
  for (const key of Reflect.ownKeys(input)) {
    const field = Object.getOwnPropertyDescriptor(input, key)
    requireEvidence(
      typeof key === 'string' && field?.enumerable && own(field, 'value'),
      'Expected own data fields.',
    )
    record[key] = field.value
  }
  return record
}

function appPath(file) {
  requireEvidence(
    typeof file === 'string' && /^(?:[A-Za-z0-9_-]+\/)*[A-Za-z0-9_-]+\.ts$/.test(file),
    'Expected a relative TypeScript module path.',
  )
  return file
}

function runtimeFiles() {
  const result = new Map()
  const pending = ['lib']
  for (const directory of pending) {
    for (const entry of readdirSync(join(runtimeDirectory, directory), { withFileTypes: true })) {
      const name = `${directory}/${entry.name}`
      if (entry.isDirectory()) pending.push(name)
      else {
        requireEvidence(entry.isFile(), 'Expected regular runtime files.')
        if (/\.(?:js|d\.ts)$/.test(name))
          result.set(name, readFileSync(join(runtimeDirectory, name), 'utf8'))
      }
    }
  }
  const manifest = readFileSync(join(runtimeDirectory, 'package.json'), 'utf8')
  const metadata = JSON.parse(manifest)
  requireEvidence(
    metadata.name === 'cordis-safe' &&
      metadata.type === 'module' &&
      metadata.exports?.['.']?.default === './lib/index.js' &&
      metadata.exports?.['.']?.types === './lib/index.d.ts',
    'Unexpected runtime package entry.',
  )
  result.set('package.json', manifest)
  return result
}

function stage(directory, relativeFile, bytes) {
  const file = join(directory, relativeFile)
  mkdirSync(dirname(file), { recursive: true })
  writeFileSync(file, bytes, { mode: 0o400, flag: 'wx' })
}

function pinnedImport(from, specifier) {
  if (from.startsWith('app/') && specifier === 'cordis-safe') return runtimeModule
  if (from.startsWith('runtime/') && intrinsics.has(specifier)) return specifier
  requireEvidence(
    /^\.\.?\/[A-Za-z0-9_./-]+\.js$/.test(specifier),
    `Unsupported import ${specifier} in ${from}.`,
  )
  const resolved = posix.normalize(posix.join(posix.dirname(from), specifier))
  requireEvidence(
    resolved.startsWith(from.startsWith('app/') ? 'app/' : 'runtime/lib/'),
    `Import escapes its roots in ${from}.`,
  )
  return resolved
}

function staticImports(module, record) {
  const targets = new Map()
  for (const node of module.statements) {
    if ((!ts.isImportDeclaration(node) && !ts.isExportDeclaration(node)) || !node.moduleSpecifier)
      continue
    requireEvidence(
      ts.isStringLiteral(node.moduleSpecifier) && !node.attributes,
      `Unsupported import or export syntax in ${record}.`,
    )
    const specifier = node.moduleSpecifier.text
    targets.set(specifier, pinnedImport(record, specifier))
  }
  return targets
}

function checkInitializer(input, checker, program) {
  if (!input) return false
  if (
    ts.isParenthesizedExpression(input) ||
    ts.isAsExpression(input) ||
    ts.isSatisfiesExpression(input)
  )
    return checkInitializer(input.expression, checker, program)
  if (
    ts.isStringLiteralLike(input) ||
    ts.isNumericLiteral(input) ||
    [ts.SyntaxKind.TrueKeyword, ts.SyntaxKind.FalseKeyword, ts.SyntaxKind.NullKeyword].includes(
      input.kind,
    ) ||
    ts.isArrowFunction(input) ||
    ts.isFunctionExpression(input)
  )
    return true
  if (ts.isIdentifier(input)) {
    if (input.text === 'undefined') return true
    const declarations = checker.getSymbolAtLocation(input)?.declarations ?? []
    return (
      declarations.length === 1 &&
      declarations.every(
        (node) =>
          ts.isImportSpecifier(node) ||
          (ts.isVariableDeclaration(node) && !!(node.parent.flags & ts.NodeFlags.Const)),
      )
    )
  }
  if (ts.isArrayLiteralExpression(input))
    return input.elements.every((element) => checkInitializer(element, checker, program))
  if (ts.isObjectLiteralExpression(input))
    return input.properties.every(
      (property) =>
        ts.isPropertyAssignment(property) &&
        (ts.isIdentifier(property.name) || ts.isStringLiteral(property.name)) &&
        property.name.text !== '__proto__' &&
        checkInitializer(property.initializer, checker, program),
    )
  if (!ts.isCallExpression(input) || ts.isOptionalChain(input)) return false
  const callee = input.expression
  let known = false
  if (ts.isIdentifier(callee)) {
    const declarations = checker.getSymbolAtLocation(callee)?.declarations ?? []
    if (declarations.length === 1 && ts.isImportSpecifier(declarations[0])) {
      const imported = declarations[0]
      const source = imported.parent.parent.parent.moduleSpecifier
      known =
        ts.isStringLiteral(source) &&
        source.text === 'cordis-safe' &&
        factories.has((imported.propertyName ?? imported.name).text)
    }
  } else if (
    ts.isPropertyAccessExpression(callee) &&
    ts.isIdentifier(callee.expression) &&
    callee.expression.text === 'Object' &&
    callee.name.text === 'freeze'
  ) {
    const symbol = checker.getSymbolAtLocation(callee.expression)
    const signature = checker.getResolvedSignature(input)?.declaration
    known =
      !!signature &&
      program.isSourceFileDefaultLibrary(signature.getSourceFile()) &&
      !!symbol?.declarations?.every((decl) => program.isSourceFileDefaultLibrary(decl.getSourceFile()))
  }
  return known && input.arguments.every((argument) => checkInitializer(argument, checker, program))
}

function checkAppModule(module, name, program) {
  const checker = program.getTypeChecker()
  for (const statement of module.statements) {
    if (
      ts.isImportDeclaration(statement) ||
      ts.isExportDeclaration(statement) ||
      ts.isInterfaceDeclaration(statement) ||
      ts.isTypeAliasDeclaration(statement) ||
      ts.isEmptyStatement(statement)
    )
      continue
    requireEvidence(
      ts.isVariableStatement(statement) &&
        !!(statement.declarationList.flags & ts.NodeFlags.Const) &&
        statement.declarationList.declarations.every(
          ({ name, initializer }) =>
            ts.isIdentifier(name) && checkInitializer(initializer, checker, program),
        ),
      `Unsupported module initialization in ${name}.`,
    )
  }
}

function checkSourceImports(source) {
  for (const [name, contents] of source) {
    const module = ts.createSourceFile(name, contents, ts.ScriptTarget.ESNext, true, ts.ScriptKind.TS)
    requireEvidence(
      !module.referencedFiles.length &&
        !module.typeReferenceDirectives.length &&
        !module.libReferenceDirectives.length,
      `Unpinned reference directives in ${name}.`,
    )
    for (const target of staticImports(module, `app/${name.replace(/\.ts$/, '.js')}`).values()) {
      requireEvidence(
        target === runtimeModule || source.has(target.slice(4).replace(/\.js$/, '.ts')),
        `Missing pinned source import ${target}.`,
      )
    }
    function visit(node) {
      requireEvidence(
        !ts.isImportTypeNode(node) &&
          !ts.isImportEqualsDeclaration(node) &&
          !(ts.isCallExpression(node) && node.expression.kind === ts.SyntaxKind.ImportKeyword) &&
          !(ts.isIdentifier(node) && unsupported.has(node.text)),
        `Dynamic or ambient module access in ${name}.`,
      )
      ts.forEachChild(node, visit)
    }
    visit(module)
  }
}

function structuralActivation(row, sourceFactories, program, provenance) {
  const factory = sourceFactories.get(exportSite(row.component))
  const activate = factory?.arguments[1]
  const scope = activate?.parameters?.[0]
  requireEvidence(
    activate &&
      (ts.isArrowFunction(activate) || ts.isFunctionExpression(activate)) &&
      !activate.asteriskToken &&
      !activate.modifiers?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword) &&
      activate.parameters.length === 1 &&
      scope &&
      ts.isIdentifier(scope.name) &&
      !scope.dotDotDotToken &&
      !scope.initializer,
    'Expected an inline synchronous activation with one scope parameter.',
  )
  const expressions = ts.isBlock(activate.body)
    ? activate.body.statements.map((node) =>
        ts.isExpressionStatement(node) ? node.expression : undefined,
      )
    : [activate.body]
  requireEvidence(
    expressions.length <= row.budget && (!row.word || expressions.length === row.word.length),
    'The activation must contain exactly its sealed structural operations.',
  )
  const checker = program.getTypeChecker()
  const scopeSymbol = checker.getSymbolAtLocation(scope.name)
  const remaining = new Map(row.provisions.map(({ service }) => [service.id, service]))
  const result = []
  for (const [index, expression] of expressions.entries()) {
    const access = expression?.expression
    requireEvidence(
      expression &&
        ts.isCallExpression(expression) &&
        ts.isPropertyAccessExpression(access) &&
        !ts.isOptionalChain(expression) &&
        ts.isIdentifier(access.expression) &&
        scopeSymbol &&
        checker.getSymbolAtLocation(access.expression) === scopeSymbol &&
        expression.arguments[0] &&
        ts.isIdentifier(expression.arguments[0]),
      'Expected a direct, unconditional scope provision or spawn.',
    )
    const op = access.name.text
    const target = provenance.singleton(expression.arguments[0])
    const sealed = row.word?.[index]
    const options = op === 'provide' ? remaining.values() : row.declaredChildren
    const reference =
      target && [...options].find((item) => sourceFactories.get(exportSite(item)) === target)
    requireEvidence(
      reference &&
        (!sealed || (sealed.op === op && (sealed.service ?? sealed.component).id === reference.id)),
      'The operation uses the exact sealed singleton reference.',
    )
    if (op === 'provide') {
      requireEvidence(
        expression.arguments.length === 1 && remaining.delete(reference.id),
        'Expected a single provision of a declared service without an implementation.',
      )
      result.push({ op, service: reference })
    } else {
      const argument = expression.arguments[1]
      const global = argument && ts.isIdentifier(argument) && checker.getSymbolAtLocation(argument)
      requireEvidence(
        op === 'spawn' &&
          expression.arguments.length === 2 &&
          argument &&
          ts.isIdentifier(argument) &&
          argument.text === 'undefined' &&
          global &&
          (global.declarations ?? []).every((node) =>
            program.isSourceFileDefaultLibrary(node.getSourceFile()),
          ),
        'Expected a declared spawn with the intrinsic undefined configuration.',
      )
      result.push({ op, component: reference })
    }
  }
  requireEvidence(!remaining.size, 'Every sealed provision must occur once.')
  return result
}

function buildGraph(bytes, entry) {
  const graph = new Map()
  const pending = [entry, runtimeModule]
  for (const name of pending) {
    if (graph.has(name)) continue
    const code = bytes.get(name)
    requireEvidence(typeof code === 'string', `Missing pinned module ${name}.`)
    const source = ts.createSourceFile(name, code, ts.ScriptTarget.ESNext, true, ts.ScriptKind.JS)
    const imports = staticImports(source, name)
    graph.set(name, imports)
    for (const target of imports.values()) if (!intrinsics.has(target)) pending.push(target)
  }
  return graph
}

const exportSite = ({ file, offset }) => JSON.stringify([file, offset])

/** Final-catalog evidence for the supported, normally-returning structural source profile. */
export async function prepareSealedSourceCatalog(input) {
  const request = dataRecord(input)
  requireEvidence(
    Object.keys(request).every((key) => ['files', 'entry', 'exportName', 'profile'].includes(key)),
    'Unexpected source preparation option.',
  )
  const { files, entry: requested, exportName = 'roots', profile = 'structural' } = request
  requireEvidence(profile === 'structural' || profile === 'reactions', 'Unknown sealed source profile.')
  const reactions = profile === 'reactions'
  requireEvidence(
    typeof exportName === 'string' && exportName.length > 0,
    'Expected a named roots export.',
  )
  const entry = appPath(requested)
  const source = new Map(
    Object.entries(dataRecord(files)).map(([file, content]) => {
      requireEvidence(typeof content === 'string', 'Expected TypeScript source text.')
      return [appPath(file), content]
    }),
  )
  requireEvidence(source.has(entry), 'Missing source entry.')
  checkSourceImports(source)
  const library = runtimeFiles()
  const project = realpathSync(mkdtempSync(join(tmpdir(), 'cordis-sealed-source-')))
  try {
    const compilerOptions = {
      target: 'ES2022',
      module: 'NodeNext',
      strict: true,
      skipLibCheck: true,
      types: [],
      rootDir: 'app',
      outDir: 'emitted',
    }
    const configText = JSON.stringify({
      compilerOptions,
      files: [...source.keys()].map((file) => `app/${file}`),
    })
    const inputs = new Map([...source].map(([file, bytes]) => [`app/${file}`, bytes]))
    inputs.set('package.json', '{"type":"module"}')
    inputs.set('tsconfig.json', configText)
    for (const [name, bytes] of library) inputs.set(`node_modules/cordis-safe/${name}`, bytes)
    for (const name of readdirSync(analyzerHome).filter((name) => name.endsWith('.js'))) {
      inputs.set(`tooling/${name}`, readFileSync(join(analyzerHome, name), 'utf8'))
    }
    for (const [file, bytes] of inputs) stage(project, file, bytes)
    symlinkSync(typescriptHome, join(project, 'node_modules/typescript'), 'junction')
    // The checker authenticates its own installed product. Place the trusted analyzer
    // beside the copied declarations so both compiler passes see the same package.
    const { inspectEffectsAssembly } = await import(
      pathToFileURL(join(project, 'tooling/effects-assembly.js')).href
    )
    const { effectDeclarations } = await import(
      pathToFileURL(join(project, 'tooling/effects-source.js')).href
    )
    const config = join(project, 'tsconfig.json')
    const parsed = ts.parseJsonConfigFileContent(JSON.parse(configText), ts.sys, project)
    const program = ts.createProgram(parsed.fileNames, parsed.options)
    const compilerLibraries = new Map()
    for (const sourceFile of program.getSourceFiles()) {
      const path = relative(project, sourceFile.fileName).split(sep).join('/')
      if (program.isSourceFileDefaultLibrary(sourceFile)) {
        compilerLibraries.set(posix.basename(path), hash(sourceFile.text))
      } else {
        requireEvidence(
          inputs.get(path) === sourceFile.text,
          `The compiler used an unpinned file ${path}.`,
        )
      }
    }
    const diagnostics = [...parsed.errors, ...ts.getPreEmitDiagnostics(program)]
    requireEvidence(
      !diagnostics.length,
      diagnostics[0] && ts.flattenDiagnosticMessageText(diagnostics[0].messageText, '\n'),
    )
    const provenance = effectDeclarations(program)
    const exported = new Map()
    const sourceFactories = new Map()
    for (const name of source.keys()) {
      const file = `app/${name}`
      const module = program.getSourceFile(join(project, file))
      requireEvidence(module, `Cannot resolve ${file} in the compiler program.`)
      checkAppModule(module, file, program)
      for (const [specifier, target] of staticImports(module, file.replace(/\.ts$/, '.js'))) {
        const expected =
          target === runtimeModule
            ? join(project, 'node_modules/cordis-safe/lib/index.d.ts')
            : join(project, target.replace(/\.js$/, '.ts'))
        const resolved = ts.resolveModuleName(
          specifier,
          module.fileName,
          parsed.options,
          ts.sys,
          undefined,
          undefined,
          ts.ModuleKind.ESNext,
        ).resolvedModule
        requireEvidence(
          resolved?.resolvedFileName === expected,
          `Compiler and loader disagree for ${specifier} in ${file}.`,
        )
      }
      for (const statement of module.statements) {
        if (
          !ts.isVariableStatement(statement) ||
          !statement.modifiers?.some((mod) => mod.kind === ts.SyntaxKind.ExportKeyword)
        )
          continue
        for (const { name } of statement.declarationList.declarations) {
          const factory = provenance.realm(name) ?? provenance.singleton(name)
          if (!factory || factory.getSourceFile() !== module) continue
          const site = exportSite({ file, offset: factory.getStart(module) })
          exported.set(site, { module: file.replace(/\.ts$/, '.js'), name: name.text })
          sourceFactories.set(site, factory)
        }
      }
    }
    const assembly = inspectEffectsAssembly(config, {
      entry: `app/${entry}`,
      exportName,
      lexical: true,
    })
    if (reactions) {
      requireEvidence(
        assembly.reactionCatalog?.status === 'verified' &&
          assembly.rows.some((row) => row.declaredReactions?.length),
        'Expected a verified literal reaction declaration catalog.',
      )
    } else {
      requireEvidence(
        assembly.rows.every((row) => row.declaredReactions === undefined),
        'Declared reactions require the separate sealed reaction profile.',
      )
      requireEvidence(
        assembly.lexical?.status === 'candidate',
        `Unsupported source assembly. ${assembly.lexical?.issues[0]?.message ?? assembly.status}`,
      )
    }
    requireEvidence(
      assembly.realms?.length === 1 && assembly.realms[0].imports.length === 0,
      'Expected one explicit Realm without imported protocols.',
    )
    requireEvidence(
      assembly.rows.every(
        (row) =>
          row.realm &&
          (row.word || (reactions && row.declaredReactions)) &&
          !row.resources.length &&
          row.requirements.every((dep) => !dep.optional && !dep.projections?.length) &&
          row.declaredReactions?.every(({ projection }) => !projection) !== false &&
          row.word?.every((step) => step.op !== 'provideAsync') !== false,
      ),
      'The source row falls outside the normal structural profile.',
    )
    const checkedRows = assembly.rows.map((row) => ({
      ...row,
      word: structuralActivation(row, sourceFactories, program, provenance),
    }))
    const bytes = new Map(
      [...library]
        .filter(([name]) => name.endsWith('.js'))
        .map(([name, code]) => [`runtime/${name}`, code]),
    )
    const emitted = program.emit(undefined, (name, code) => {
      if (name.endsWith('.js'))
        bytes.set(`app/${relative(join(project, 'emitted'), name).split(sep).join('/')}`, code)
    })
    requireEvidence(
      !emitted.emitSkipped && !emitted.diagnostics.length,
      'The sealed compiler emit failed.',
    )
    for (const [name, content] of inputs)
      requireEvidence(
        readFileSync(join(project, name), 'utf8') === content,
        `Compiler input changed at ${name}.`,
      )
    const main = `app/${entry.replace(/\.ts$/, '.js')}`
    const graph = buildGraph(bytes, main)
    const roots = [...assembly.roots, ...assembly.realms.map(({ reference }) => reference)]
    for (const row of assembly.rows) {
      roots.push(
        row.component,
        ...row.requirements.map(({ service }) => service),
        ...row.provisions.map(({ service }) => service),
        ...(row.declaredReactions ?? []).flatMap(({ component, service }) => [component, service]),
      )
    }
    for (const reference of roots) {
      const anchor = exported.get(exportSite(reference))
      requireEvidence(
        anchor && graph.has(anchor.module),
        `Missing reachable singleton export for ${reference.id}.`,
      )
    }
    const modules = Object.freeze(
      Object.fromEntries([...graph.keys()].map((name) => [name, bytes.get(name)])),
    )
    const digests = Object.freeze(
      Object.fromEntries(Object.entries(modules).map(([name, content]) => [name, hash(content)])),
    )
    const manifest = Object.freeze({
      profile,
      node: process.version,
      typescript: ts.version,
      typescriptDigest: hash(readFileSync(typescriptEngine)),
      compilerLibraries: Object.freeze(Object.fromEntries(compilerLibraries)),
      inputs: Object.freeze(
        Object.fromEntries([...inputs].map(([name, content]) => [name, hash(content)])),
      ),
      digests,
    })
    const artifact = Object.freeze({ manifest, modules })
    artifacts.set(artifact, {
      assembly: { ...assembly, rows: checkedRows },
      exported,
      graph,
      main,
      reactions,
    })
    return artifact
  } finally {
    rmSync(project, { recursive: true, force: true })
  }
}

/** Loads exact emitted bytes through a closed ESM graph inside a trusted verifier. */
export async function withSealedSourceCatalog(artifact, run, candidate) {
  const prepared = artifacts.get(artifact)
  requireEvidence(prepared, 'Expected a compiler-issued artifact in this verifier.')
  requireEvidence(
    artifact.manifest.node === process.version,
    'Node version changed between preparation and evaluation.',
  )
  const bytes = dataRecord(candidate ?? artifact.modules)
  const { digests } = artifact.manifest
  requireEvidence(
    Object.keys(bytes).length === Object.keys(digests).length,
    'The emitted module set differs.',
  )
  for (const [name, expected] of Object.entries(digests))
    requireEvidence(
      typeof bytes[name] === 'string' && hash(bytes[name]) === expected,
      `The emitted bytes differ for ${name}.`,
    )
  const prefix = `cordis-sealed:/${randomUUID()}/`
  const names = new Map([...prepared.graph.keys()].map((name) => [prefix + name, name]))
  const hook = registerHooks({
    resolve(specifier, context, next) {
      const parent = names.get(context.parentURL)
      if (parent) {
        const target = prepared.graph.get(parent).get(specifier)
        requireEvidence(target, `No pinned import ${specifier} from ${parent}.`)
        return { url: intrinsics.has(target) ? target : prefix + target, shortCircuit: true }
      }
      if (names.has(specifier)) return { url: specifier, shortCircuit: true }
      return next(specifier, context)
    },
    load(url, context, next) {
      const name = names.get(url)
      if (name) return { format: 'module', source: bytes[name], shortCircuit: true }
      return next(url, context)
    },
  })
  try {
    const entry = await import(prefix + prepared.main)
    const runtime = await import(prefix + runtimeModule)
    const anchored = new Map()
    for (const [site, { module, name }] of prepared.exported) {
      if (!prepared.graph.has(module)) continue
      const loaded = await import(prefix + module)
      anchored.set(site, loaded[name])
    }
    const instances = new WeakMap()
    const realm = anchored.get(exportSite(prepared.assembly.realms[0].reference))
    const roots = new Set(prepared.assembly.roots.map((root) => anchored.get(exportSite(root))))
    function issued(live) {
      const state = instances.get(live)
      requireEvidence(state, 'Expected a runtime issued by the sealed module evaluation.')
      return state
    }
    function observedTrace(live) {
      const { trace } = issued(live)
      for (const event of live.takeLifecycleTrace()) trace.push(event)
      return trace
    }
    function installRoot(live, component, slot) {
      const { handles } = issued(live)
      requireEvidence(prepared.reactions && roots.has(component), 'Expected a sealed reaction root.')
      const handle = live.install(component, undefined, { realm, instance: slot })
      const instance = live
        .inspect()
        .instances.find(
          ({ scope }) => scope.length === 1 && scope[0][0] === 'root' && scope[0][1] === slot,
        )
      requireEvidence(instance, 'Expected the installed sealed root at its host slot.')
      handles.set(handle, instance.instance)
      return handle
    }
    function attachReaction(live, owner, component, subject, retireBeforeBegin) {
      const { handles, attachments } = issued(live)
      requireEvidence(prepared.reactions, 'Expected a sealed reaction runtime.')
      const at = observedTrace(live).length
      const { instances } = live.inspect()
      const activeEndpoint = (handle) => {
        const anchor = handles.get(handle)
        const endpoint = instances.find((row) => row.instance === anchor)
        requireEvidence(endpoint?.phase === 'active', 'Expected an active sealed root handle.')
        return endpoint
      }
      const parent = activeEndpoint(owner)
      const target = activeEndpoint(subject)
      requireEvidence(
        retireBeforeBegin === undefined ||
          retireBeforeBegin === 'owner' ||
          retireBeforeBegin === 'subject',
        'Expected a specific endpoint for a sealed pre-Begin cancellation.',
      )
      const expected = {
        at,
        owner: parent.generation,
        subject: target.generation,
        component: live.lifecycleTraceIdentity({ kind: 'placement', realm, component }),
      }
      requireEvidence(expected.component !== undefined, 'Expected a sealed reaction placement.')
      const handle = live.react(owner, component, subject, undefined)
      if (retireBeforeBegin !== undefined) {
        const anchor = retireBeforeBegin === 'owner' ? parent : target
        expected.retirement = {
          endpoint: retireBeforeBegin,
          at: observedTrace(live).length,
          instance: anchor.instance,
          generation: anchor.generation,
        }
        live.requestDispose(retireBeforeBegin === 'owner' ? owner : subject)
      }
      attachments.push(expected)
      return handle
    }
    return await run(
      Object.freeze({
        entry,
        createRuntime(options) {
          const live = runtime.createLifecycleRuntime({ ...options, traceLifecycle: true })
          instances.set(live, { trace: [], handles: new WeakMap(), attachments: [] })
          return live
        },
        installRoot,
        attachReaction,
        checkpoint(live) {
          return observedTrace(live).length
        },
        observe(live) {
          return observeSourceCatalog(
            prepared.assembly,
            live,
            structuredClone(observedTrace(live)),
            anchored,
            exportSite,
            issued(live).attachments,
          )
        },
      }),
    )
  } finally {
    hook.deregister()
  }
}
