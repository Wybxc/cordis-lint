import ts from 'typescript'
import { bindingsAreStable } from './effects-reachability.js'
import { nativeCancellationSlices, type NativeCancellationSlice } from './native-cancellation.js'
import { NativeNodeLoader, type NativeNodeCordisResolution } from './native-node-loader.js'
import {
  constInitializer,
  nativeRange,
  precedingConst,
  NativeProvenance,
  unwrapNativeExpression,
  usesNativeBinding,
  type NativeSourceRange,
} from './native-provenance.js'
import {
  nativeRecoveryGuards,
  type NativeRecoveryEntry,
  type NativeRecoveryEvidence,
} from './native-recovery.js'
import { nativeRollbackCandidates, type NativeRollbackEvidence } from './native-rollback.js'

interface NativeFindingBase extends NativeSourceRange {
  readonly message: string
  readonly subject: string
}

export type NativeFinding = NativeFindingBase &
  (
    | { readonly code: 'CL4001' | 'CL4002' }
    | { readonly code: 'CL4003'; readonly evidence: NativeRecoveryEvidence }
    | { readonly code: 'CL4004'; readonly evidence: NativeRollbackEvidence }
    | { readonly code: 'CL4005'; readonly evidence: NativeCancellationSlice }
  )

interface Setup {
  readonly body: ts.ConciseBody
  readonly context: ts.Symbol
  readonly injected: ReadonlySet<string>
  readonly entry: NativeRecoveryEntry
  readonly nativeContext: boolean
  readonly loader?: NativeNodeCordisResolution
}

type SetupFunction =
  ts.ArrowFunction | ts.FunctionExpression | ts.MethodDeclaration | ts.FunctionDeclaration

function nameOf(property: ts.ObjectLiteralElementLike): string | undefined {
  const name = property.name
  if (name && (ts.isIdentifier(name) || ts.isStringLiteralLike(name))) {
    if (name.text !== '__proto__') return name.text
  }
}

function literal(
  input: ts.Expression | undefined,
  provenance?: NativeProvenance,
  seen = new Set<ts.Symbol>(),
): string | undefined {
  if (!input) return
  const expression = unwrapNativeExpression(input)
  if (ts.isStringLiteralLike(expression)) return expression.text || undefined
  if (!provenance || !ts.isIdentifier(expression)) return
  const binding = provenance.symbol(expression)
  const declaration = binding?.valueDeclaration
  if (
    !binding ||
    seen.has(binding) ||
    seen.size >= 32 ||
    !declaration ||
    !ts.isVariableDeclaration(declaration)
  )
    return
  const source = precedingConst(declaration, expression)
  if (!source) return
  seen.add(binding)
  return literal(source.initializer, provenance, seen)
}

function injectedKeys(
  input: ts.Expression,
  provenance: NativeProvenance,
): ReadonlySet<string> | undefined {
  let expression = unwrapNativeExpression(input)
  if (
    ts.isAsExpression(expression) &&
    ts.isTypeReferenceNode(expression.type) &&
    ts.isIdentifier(expression.type.typeName) &&
    expression.type.typeName.text === 'const'
  )
    expression = unwrapNativeExpression(expression.expression)

  const keys = new Set<string>()
  if (ts.isArrayLiteralExpression(expression)) {
    for (const entry of expression.elements) {
      const key = literal(entry, provenance)
      if (!key) return
      keys.add(key)
    }
    return keys
  }
  if (ts.isObjectLiteralExpression(expression)) {
    for (const entry of expression.properties) {
      if (!ts.isPropertyAssignment(entry) && !ts.isShorthandPropertyAssignment(entry)) return
      const key = nameOf(entry)
      if (!key) return
      keys.add(key)
    }
    return keys
  }
}

function setupByFunction(
  node: SetupFunction,
  injected: ReadonlySet<string>,
  provenance: NativeProvenance,
  entry: NativeRecoveryEntry,
  loader?: NativeNodeCordisResolution,
): Setup | undefined {
  const context = node.parameters[0]
  if (
    !node.body ||
    !context ||
    !ts.isIdentifier(context.name) ||
    context.dotDotDotToken ||
    context.initializer ||
    context.name.text === 'this' ||
    node.asteriskToken
  )
    return
  // Cordis use uses a generic parameter, so an inline callback can be typed as any
  // by the compiler. The known native call itself supplies the first Context.
  const nativeContext =
    !loader &&
    ((entry === 'cordis-registration' && !context.type) || provenance.contextType(context.name))
  // A JavaScript plugin can export a Cordis-compatible entry without naming
  // the Context type. Its exported ABI supplies a conditional source subject.
  const source = node.getSourceFile()
  if (
    !nativeContext &&
    !loader &&
    (entry !== 'plugin-exports' ||
      !injected.size ||
      !/\.(?:mjs|js)$/.test(source.fileName) ||
      !ts.isExternalModule(source) ||
      source.impliedNodeFormat === ts.ModuleKind.CommonJS)
  )
    return
  const symbol = provenance.symbol(context.name)
  if (symbol)
    return {
      injected,
      context: symbol,
      body: node.body,
      entry,
      nativeContext,
      ...(loader && { loader }),
    }
}

function setupByCall(
  call: ts.CallExpression,
  provenance: NativeProvenance,
  nodeLoader: NativeNodeLoader,
): Setup | undefined {
  const callee = provenance.method(call, 'cordis')
  const typed =
    callee &&
    (callee.name.text === 'use' || callee.name.text === 'plugin') &&
    provenance.hostContext(callee.expression)
  const loader = typed ? undefined : nodeLoader.registration(call)
  if (!typed && !loader) return

  const arg = call.arguments[0]
  if (!arg) return
  const component = unwrapNativeExpression(arg)
  if (ts.isFunctionExpression(component) || ts.isArrowFunction(component)) {
    return setupByFunction(component, new Set(), provenance, 'cordis-registration', loader)
  }
  if (!ts.isObjectLiteralExpression(component)) return

  let apply: SetupFunction | undefined
  let injected: ReadonlySet<string> = new Set()
  const seen = new Set<string>()
  for (const entry of component.properties) {
    const key = nameOf(entry)
    if (key === undefined || seen.has(key)) return
    seen.add(key)
    if (key === 'inject') {
      const dependencies = ts.isPropertyAssignment(entry)
        ? injectedKeys(entry.initializer, provenance)
        : undefined
      if (!dependencies) return
      injected = dependencies
    } else if (key === 'apply') {
      if (ts.isMethodDeclaration(entry)) apply = entry
      else if (ts.isPropertyAssignment(entry)) {
        const initializer = unwrapNativeExpression(entry.initializer)
        if (ts.isFunctionExpression(initializer) || ts.isArrowFunction(initializer)) apply = initializer
      }
    }
  }
  if (apply) return setupByFunction(apply, injected, provenance, 'cordis-registration', loader)
}

function directExport(source: ts.SourceFile, provenance: NativeProvenance, name: string) {
  const module = provenance.checker.getSymbolAtLocation(source)
  if (!module) return
  const exported = provenance.checker.getExportsOfModule(module).find((entry) => entry.name === name)
  return exported && (exported.flags & ts.SymbolFlags.Alias) !== 0
    ? provenance.checker.getAliasedSymbol(exported)
    : exported
}

function metadataIsUsed(
  source: ts.SourceFile,
  binding: ts.Symbol,
  provenance: NativeProvenance,
): boolean {
  function used(node: ts.Node): boolean {
    if (
      ts.isIdentifier(node) &&
      !ts.isExportSpecifier(node.parent) &&
      (!ts.isVariableDeclaration(node.parent) || node.parent.name !== node)
    ) {
      const symbol = ts.isShorthandPropertyAssignment(node.parent)
        ? provenance.checker.getShorthandAssignmentValueSymbol(node.parent)
        : provenance.symbol(node)
      if (symbol === binding) return true
    }
    return ts.forEachChild(node, used) ?? false
  }
  return used(source)
}

function exportedSetup(source: ts.SourceFile, provenance: NativeProvenance): Setup | undefined {
  const apply = directExport(source, provenance, 'apply')
  const declaration = apply?.declarations?.find(
    (entry): entry is ts.FunctionDeclaration =>
      entry.getSourceFile() === source && ts.isFunctionDeclaration(entry) && !!entry.body,
  )
  if (!declaration?.name) return
  const binding = provenance.symbol(declaration.name)
  if (!binding || !bindingsAreStable(source, new Set([binding]), provenance)) return

  const injection = directExport(source, provenance, 'inject')
  if (!injection) return setupByFunction(declaration, new Set(), provenance, 'plugin-exports')
  if (
    injection.valueDeclaration?.getSourceFile() !== source ||
    metadataIsUsed(source, injection, provenance)
  )
    return
  const initializer = constInitializer(injection)
  const declared = initializer && injectedKeys(initializer, provenance)
  if (declared) return setupByFunction(declaration, declared, provenance, 'plugin-exports')
}

function auditSetup(
  setup: Setup,
  source: ts.SourceFile,
  provenance: NativeProvenance,
  emit: (finding: NativeFinding) => void,
): void {
  const context = (expression: ts.Expression) =>
    usesNativeBinding(expression, setup.context, provenance)
  const candidates: NativeFinding[] = []
  let possibleCleanup = false
  let contextReassigned = false

  function finding(
    code: 'CL4001' | 'CL4002',
    call: ts.CallExpression,
    subject: string,
    message: string,
  ) {
    candidates.push(Object.freeze({ code, message, subject, ...nativeRange(source, call) }))
  }

  function visit(node: ts.Node, nested = false): void {
    if (
      ts.isBinaryExpression(node) &&
      node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
      node.operatorToken.kind <= ts.SyntaxKind.LastAssignment &&
      (context(node.left) ||
        (ts.isPropertyAccessExpression(node.left) && context(node.left.expression)))
    )
      contextReassigned = true

    if (ts.isReturnStatement(node) && !nested && node.expression) possibleCleanup = true
    if (ts.isCallExpression(node)) {
      const native = provenance.method(node, 'cordis')
      if (native && context(native.expression)) {
        const method = native.name.text
        if (
          method === 'effect' ||
          method === 'on' ||
          method === 'once' ||
          method === 'inject' ||
          method === 'use' ||
          method === 'plugin'
        )
          possibleCleanup = true
        if (method === 'get' && !nested) {
          const key = literal(node.arguments[0])
          if (key && !setup.injected.has(key)) {
            finding(
              'CL4001',
              node,
              key,
              `Startup reads ${JSON.stringify(key)} without declaring it as an injected dependency. Native Cordis does not use this snapshot read to refresh the plugin when the provider changes.`,
            )
          }
        }
      }
      const process = provenance.method(node, '@types/node')
      if (process && provenance.process(process.expression)) {
        const method = process.name.text
        if (method === 'off' || method === 'removeListener' || method === 'removeAllListeners') {
          possibleCleanup = true
        }
        if (method === 'on' && !nested && node.arguments.length >= 2) {
          const event = literal(node.arguments[0])
          if (event === 'beforeExit' || event === 'exit') {
            finding(
              'CL4002',
              node,
              event,
              `Startup registers a process ${JSON.stringify(event)} listener without recognized fiber cleanup. Own its removal in a Cordis effect.`,
            )
          }
        }
      }
    }

    const inside = nested || ts.isFunctionLike(node)
    ts.forEachChild(node, (child) => visit(child, inside))
  }

  visit(setup.body)
  if (contextReassigned) return
  for (const candidate of candidates) {
    if (candidate.code !== 'CL4002' || !possibleCleanup) emit(candidate)
  }
}

const cache = new WeakMap<ts.Program, WeakMap<ts.SourceFile, readonly NativeFinding[]>>()

export function analyzeNativeSource(
  program: ts.Program,
  source: ts.SourceFile,
): readonly NativeFinding[] {
  if (source.isDeclarationFile || program.getSourceFile(source.fileName) !== source) return []
  let sources = cache.get(program)
  if (!sources) cache.set(program, (sources = new WeakMap()))
  const cached = sources.get(source)
  if (cached) return cached

  const provenance = new NativeProvenance(program.getTypeChecker())
  const loader = new NativeNodeLoader(program, provenance)
  const findings = new Map<string, NativeFinding>()
  const emit = (finding: NativeFinding) => findings.set(finding.code + ':' + finding.start, finding)
  function audit(setup: Setup): void {
    if (setup.nativeContext) auditSetup(setup, source, provenance, emit)
    if (!ts.isBlock(setup.body)) return
    if (setup.nativeContext && setup.entry === 'cordis-registration') {
      for (const evidence of nativeRollbackCandidates(setup.body, setup.context, provenance)) {
        emit(
          Object.freeze({
            code: 'CL4004',
            message:
              'This entry is added before its disposer is enrolled. If the intervening native effect throws on this path, rollback can leave the entry installed.',
            subject: 'rollback-enrollment',
            evidence,
            ...evidence.insertion,
          }),
        )
      }
    }
    for (const { guard, evidence } of nativeRecoveryGuards(
      program,
      source,
      { ...setup, body: setup.body },
      provenance,
    )) {
      emit(
        Object.freeze({
          code: 'CL4003',
          message:
            'A previously recorded Context can skip lifecycle setup on reentry. If dependency replacement retires those registrations, the setup must run again.',
          subject: 'dependency-reentry',
          evidence,
          ...guard,
        }),
      )
    }
  }
  const exported = exportedSetup(source, provenance)
  if (exported) audit(exported)
  function visit(node: ts.Node): void {
    if (ts.isCallExpression(node)) {
      const setup = setupByCall(node, provenance, loader)
      if (setup) audit(setup)
    }
    ts.forEachChild(node, visit)
  }
  visit(source)
  for (const evidence of nativeCancellationSlices(program, source)) {
    if (evidence.status !== 'unfenced') continue
    const context = evidence.path === 'first-iteration' ? 'the first attempt' : 'the next attempt'
    emit({
      code: 'CL4005',
      subject: 'cancellation-before-attempt',
      message:
        'The selected path resumes toward ' +
        context +
        ' without rechecking the same cancellation phase. Establish a guard before the attempt.',
      evidence,
      ...evidence.suspension,
    })
  }
  const result = Object.freeze([...findings.values()].sort((a, b) => a.start - b.start))
  sources.set(source, result)
  return result
}
