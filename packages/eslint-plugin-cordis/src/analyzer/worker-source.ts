import { createHash } from 'node:crypto'
import { readFileSync, realpathSync, statSync } from 'node:fs'
import { extname, isAbsolute, relative, sep } from 'node:path'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { analyzeEffectsSource } from './effects-source.js'
import { locate } from './jelly-source-location.js'
import { nativeEsm, staticMember, valueSymbol } from './lifecycle-value-flow.js'
import { sourceModuleFileURL } from './native-node-loader.js'
import {
  nativeRange,
  NativeProvenance,
  precedingConst,
  unwrapNativeExpression,
  type NativeSourceRange,
} from './native-provenance.js'
import type { AnalysisLocation, DirectEffectObligation } from './report.js'

export interface WorkerSourceEffect {
  readonly kind:
    'filesystem-read' | 'filesystem-access' | 'filesystem-write' | 'worker-message' | 'external-process'
  readonly module: string
  readonly member: string
  readonly site: NativeSourceRange
}

const readOnlyAssumptions = Object.freeze([
  'same-worker-entry-bytes',
  'standard-node-module-and-worker-intrinsics',
  'no-opaque-worker-preload-or-loader',
  'ordinary-json-worker-data',
] as const)

type WorkerReadOnly =
  | {
      readonly verdict: 'verified'
      readonly effects: readonly WorkerSourceEffect[]
      readonly assumptions: typeof readOnlyAssumptions
    }
  | {
      readonly verdict: 'refuted'
      readonly effects: readonly WorkerSourceEffect[]
      readonly witness: WorkerSourceEffect
      readonly assumptions: typeof readOnlyAssumptions
      readonly conditionalOn: 'worker-entry-and-normal-prefix'
    }
  | {
      readonly verdict: 'unknown'
      readonly effects: readonly WorkerSourceEffect[]
      readonly reason: string
    }

export interface WorkerSourceInspection {
  readonly source: DirectEffectObligation
  readonly factory: AnalysisLocation
  readonly entry:
    | {
        readonly status: 'bound'
        readonly site: NativeSourceRange
        readonly file: string
        readonly path: string
        readonly sha256: string
        readonly mode: 'absolute-path' | 'module-url'
      }
    | { readonly status: 'unknown'; readonly reason: string }
  readonly readOnly: WorkerReadOnly
}

type NodeBinding = {
  readonly module: string
  readonly member: string
  readonly kind: WorkerSourceEffect['kind'] | 'worker-data' | 'worker-port'
}

const builtinScopes: Readonly<Record<string, Readonly<Record<string, NodeBinding['kind']>>>> = {
  'node:worker_threads': { workerData: 'worker-data', parentPort: 'worker-port' },
  'node:fs': {
    readFileSync: 'filesystem-read',
    writeFileSync: 'filesystem-write',
    appendFileSync: 'filesystem-write',
    truncateSync: 'filesystem-write',
    unlinkSync: 'filesystem-write',
  },
  'node:fs/promises': {
    readFile: 'filesystem-read',
    writeFile: 'filesystem-write',
    appendFile: 'filesystem-write',
    truncate: 'filesystem-write',
    unlink: 'filesystem-write',
  },
  'node:child_process': {
    spawn: 'external-process',
    spawnSync: 'external-process',
    fork: 'external-process',
  },
  'node:cluster': { fork: 'external-process' },
}

function constValue(
  input: ts.Expression,
  provenance: NativeProvenance,
  seen = new Set<ts.Symbol>(),
): ts.Expression | undefined {
  const node = unwrapNativeExpression(input)
  if (!ts.isIdentifier(node)) return node
  const symbol = valueSymbol(node, provenance)
  const declaration = symbol?.valueDeclaration
  if (
    !symbol ||
    !declaration ||
    !ts.isVariableDeclaration(declaration) ||
    declaration.getSourceFile() !== node.getSourceFile()
  )
    return node
  if (seen.has(symbol) || seen.size >= 32) return
  const origin = precedingConst(declaration, node)
  if (!origin) return
  seen.add(symbol)
  return constValue(origin.initializer, provenance, seen)
}

function ownWorkerOptions(input: ts.Expression | undefined): boolean {
  if (!input) return true
  const node = unwrapNativeExpression(input)
  if (!ts.isObjectLiteralExpression(node) || node.properties.length > 1) return false
  const [property] = node.properties
  return (
    !property ||
    ((ts.isPropertyAssignment(property) || ts.isShorthandPropertyAssignment(property)) &&
      (ts.isIdentifier(property.name) || ts.isStringLiteral(property.name)) &&
      property.name.text === 'data')
  )
}

function readOnlyUnknown(reason: string, effects: readonly WorkerSourceEffect[] = []): WorkerReadOnly {
  return { verdict: 'unknown', effects, reason }
}

function readOnlyArguments(node: ts.CallExpression): boolean {
  if (node.arguments.length !== 2 || ts.isOptionalChain(node)) return false
  const encoding = unwrapNativeExpression(node.arguments[1])
  // Object options can select a write-capable fs flag. Accept only a read-only overload.
  return ts.isStringLiteralLike(encoding) && (encoding.text === 'utf8' || encoding.text === 'utf-8')
}

function inspectPayload(source: ts.SourceFile, provenance: NativeProvenance): WorkerReadOnly {
  const bindings = new Map<ts.Symbol, NodeBinding>()
  let closedImports = true
  for (const statement of source.statements) {
    if (!ts.isImportDeclaration(statement)) continue
    const clause = statement.importClause
    if (clause?.isTypeOnly) continue
    const module = ts.isStringLiteral(statement.moduleSpecifier) && statement.moduleSpecifier.text
    const imports = clause?.namedBindings
    if (
      !module ||
      !Object.hasOwn(builtinScopes, module) ||
      !clause ||
      clause.name ||
      clause.phaseModifier !== undefined ||
      !imports ||
      !ts.isNamedImports(imports) ||
      statement.attributes
    ) {
      closedImports = false
      continue
    }
    for (const member of imports.elements) {
      if (member.isTypeOnly) continue
      const name = (member.propertyName ?? member.name).text
      const scope = builtinScopes[module]
      const kind = Object.hasOwn(scope, name) && scope[name]
      const symbol = provenance.checker.getSymbolAtLocation(member.name)
      const declaration = provenance.symbol(member.name)?.declarations
      if (
        !kind ||
        !symbol ||
        !declaration?.some((node) => provenance.fromPackage(node, '@types/node'))
      ) {
        closedImports = false
        continue
      }
      bindings.set(symbol, { module, member: name, kind })
    }
  }
  // Compiler identity follows the exact named import even for a const alias.
  const builtin = (input: ts.Expression) => {
    const node = constValue(input, provenance)
    const symbol = node && ts.isIdentifier(node) && provenance.checker.getSymbolAtLocation(node)
    return symbol ? bindings.get(symbol) : undefined
  }
  function effect(node: ts.CallExpression): WorkerSourceEffect | undefined {
    const method = staticMember(node.expression)
    if (method?.key === 'postMessage' && builtin(method.base)?.kind === 'worker-port') {
      return {
        kind: 'worker-message',
        module: 'node:worker_threads',
        member: 'parentPort.postMessage',
        site: nativeRange(source, node),
      }
    }
    // Optional parentPort is the standard Node Worker message sink.
    if (
      ts.isPropertyAccessChain(node.expression) &&
      node.expression.name.text === 'postMessage' &&
      builtin(node.expression.expression)?.kind === 'worker-port'
    ) {
      return {
        kind: 'worker-message',
        module: 'node:worker_threads',
        member: 'parentPort.postMessage',
        site: nativeRange(source, node),
      }
    }
    const binding = builtin(node.expression)
    if (!binding || binding.kind === 'worker-data' || binding.kind === 'worker-port') return
    const kind =
      binding.kind === 'filesystem-read' && !readOnlyArguments(node)
        ? 'filesystem-access'
        : binding.kind
    return { ...binding, kind, site: nativeRange(source, node) }
  }

  const effects: WorkerSourceEffect[] = []
  const pending: ts.Node[] = [source]
  while (pending.length > 0) {
    const node = pending.pop()!
    if (ts.isCallExpression(node)) {
      const observed = effect(node)
      if (observed) effects.push(observed)
    }
    ts.forEachChild(node, (child) => {
      pending.push(child)
    })
  }
  effects.sort((left, right) => left.site.start - right.site.start)
  if (!closedImports)
    return readOnlyUnknown(
      'The Worker imports behavior outside the supported Node module profile.',
      effects,
    )

  const values = new Set<ts.Symbol>()
  let remaining = 4096
  function plain(input: ts.Expression): boolean {
    if (--remaining < 0) return false
    const node = unwrapNativeExpression(input)
    if (
      ts.isStringLiteralLike(node) ||
      ts.isNumericLiteral(node) ||
      node.kind === ts.SyntaxKind.NullKeyword ||
      node.kind === ts.SyntaxKind.TrueKeyword ||
      node.kind === ts.SyntaxKind.FalseKeyword
    )
      return true
    if (ts.isIdentifier(node)) {
      const symbol = valueSymbol(node, provenance)
      return builtin(node)?.kind === 'worker-data' || (!!symbol && values.has(symbol))
    }
    const member = staticMember(node)
    if (member) return plain(member.base)
    if (ts.isArrayLiteralExpression(node)) return node.elements.every(plain)
    if (ts.isObjectLiteralExpression(node)) {
      return node.properties.every((item) => {
        const name = item.name
        if (!name || !(ts.isIdentifier(name) || ts.isStringLiteral(name)) || name.text === '__proto__')
          return false
        if (ts.isPropertyAssignment(item)) return plain(item.initializer)
        return (
          ts.isShorthandPropertyAssignment(item) &&
          !item.objectAssignmentInitializer &&
          plain(item.name)
        )
      })
    }
    return false
  }
  function operation(input: ts.Expression) {
    const evaluated = unwrapNativeExpression(input)
    const node = ts.isAwaitExpression(evaluated)
      ? unwrapNativeExpression(evaluated.expression)
      : evaluated
    if (!ts.isCallExpression(node) || node.arguments.some(ts.isSpreadElement)) return
    const occurrence = effect(node)
    if (!occurrence || !node.arguments.every(plain)) return
    return { node, occurrence }
  }
  function read(input: ts.Expression): boolean {
    return operation(input)?.occurrence.kind === 'filesystem-read'
  }
  for (const statement of source.statements) {
    if (--remaining < 0)
      return readOnlyUnknown('The Worker source exceeded the read-only profile budget.', effects)
    if (ts.isImportDeclaration(statement) || ts.isEmptyStatement(statement)) continue
    if (ts.isVariableStatement(statement) && statement.declarationList.flags & ts.NodeFlags.Const) {
      for (const local of statement.declarationList.declarations) {
        if (!ts.isIdentifier(local.name) || !local.initializer)
          return readOnlyUnknown('The Worker has an unsupported local binding.', effects)
        const symbol = provenance.symbol(local.name)
        const alias = builtin(local.initializer)
        if (!symbol || !(alias || plain(local.initializer) || read(local.initializer)))
          return readOnlyUnknown('The Worker has an opaque or non-read-only initializer.', effects)
        if (!alias) values.add(symbol)
      }
      continue
    }
    if (ts.isExpressionStatement(statement)) {
      const call = operation(statement.expression)
      if (
        call &&
        (call.occurrence.kind === 'filesystem-write' || call.occurrence.kind === 'external-process')
      ) {
        return {
          verdict: 'refuted',
          effects,
          witness: call.occurrence,
          assumptions: readOnlyAssumptions,
          conditionalOn: 'worker-entry-and-normal-prefix',
        }
      }
      if (
        (call?.occurrence.kind === 'worker-message' && call.node.arguments.length === 1) ||
        plain(statement.expression) ||
        read(statement.expression)
      )
        continue
    }
    return readOnlyUnknown(
      'The Worker has control or effects outside the supported read-only fragment.',
      effects,
    )
  }
  return { verdict: 'verified', effects, assumptions: readOnlyAssumptions }
}

/** Bind a compiler-authenticated managed Worker acquisition to an authored entry without running it. */
export function inspectWorkerSource(
  program: ts.Program,
  source: ts.SourceFile,
  obligation: DirectEffectObligation,
  baseDir: string,
): WorkerSourceInspection | undefined {
  const evidence =
    obligation.evidence.kind === 'async-work-ownership' && obligation.evidence.builtInDriver
  if (
    obligation.verdict !== 'verified' ||
    !evidence ||
    evidence.kind !== 'node-worker-thread' ||
    !analyzeEffectsSource(program, source).obligations.includes(obligation)
  )
    return
  const common = { source: obligation, factory: evidence.factory }
  const unknown = (reason: string): WorkerSourceInspection => ({
    ...common,
    entry: { status: 'unknown', reason },
    readOnly: readOnlyUnknown(reason),
  })
  const author = evidence.factory.file && program.getSourceFile(evidence.factory.file)
  if (!author || author.isDeclarationFile || program.isSourceFileFromExternalLibrary(author))
    return unknown('The Worker factory is outside the authored compiler source.')
  const provenance = new NativeProvenance(program.getTypeChecker())
  try {
    const authorFile = realpathSync(author.fileName)
    const factory = locate(new Map([[authorFile, author]]), evidence.factory, ts.isCallExpression)
    if (!factory || readFileSync(authorFile, 'utf8') !== author.text)
      return unknown('The Worker factory does not have a current source identity.')
    if (!ownWorkerOptions(factory.arguments[1]))
      return unknown('The Worker options are outside the literal data profile.')
    const selected = constValue(factory.arguments[0], provenance)
    if (!selected) return unknown('The Worker entry is computed or unresolved.')
    const literal = ts.isStringLiteralLike(selected) && selected.text
    let path: string
    let mode: 'absolute-path' | 'module-url'
    if (typeof literal === 'string' && isAbsolute(literal)) {
      path = literal
      mode = 'absolute-path'
    } else {
      const moduleURL = nativeEsm(author) && sourceModuleFileURL(program, provenance, selected)
      if (!moduleURL)
        return unknown(
          'The Worker entry is computed, unresolved, or relative to a runtime working directory.',
        )
      path = fileURLToPath(moduleURL)
      mode = 'module-url'
    }
    const file = realpathSync(path)
    const local = relative(realpathSync(baseDir), file)
    if (local === '..' || local.startsWith('..' + sep) || isAbsolute(local) || !statSync(file).isFile())
      return unknown('The Worker entry is outside the analysis base or is not a regular file.')
    const bytes = readFileSync(file)
    if (realpathSync(path) !== file)
      return unknown('The selected Worker path changed during source inspection.')
    const entry = {
      status: 'bound',
      site: nativeRange(selected.getSourceFile(), selected),
      file,
      path,
      sha256: createHash('sha256').update(bytes).digest('hex'),
      mode,
    } as const
    const worker = program.getSourceFile(file)
    if (
      !worker ||
      worker.isDeclarationFile ||
      program.isSourceFileFromExternalLibrary(worker) ||
      !nativeEsm(worker) ||
      !['.mjs', '.js'].includes(extname(file)) ||
      bytes.toString('utf8') !== worker.text ||
      program.getSyntacticDiagnostics(worker).length > 0
    ) {
      return {
        ...common,
        entry,
        readOnly: readOnlyUnknown('The Worker entry has no matching authored ESM compiler source.'),
      }
    }
    return { ...common, entry, readOnly: inspectPayload(worker, provenance) }
  } catch {
    return unknown('The Worker entry could not be resolved to current local source bytes.')
  }
}
