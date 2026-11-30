import { createHash } from 'node:crypto'
import { readFileSync, realpathSync, statSync } from 'node:fs'
import { createRequire } from 'node:module'
import { basename, dirname, join } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import ts from 'typescript'
import {
  installedPackage,
  precedingConst,
  unwrapNativeExpression,
  type NativeProvenance,
} from './native-provenance.js'
import { valueSymbol } from './lifecycle-value-flow.js'

const premises = Object.freeze([
  'same-node-module-resolution',
  'standard-node-loader-builtins',
  'installed-cordis-api',
  'native-methods-retained',
] as const)

export interface NativeNodeCordisResolution {
  readonly kind: 'node-cordis-resolution'
  readonly package: 'cordis'
  readonly version: string
  readonly anchorFile: string
  readonly entryFile: string
  readonly declarationFile: string
  readonly entrySha256: string
  readonly premises: typeof premises
}

type RegistrationName = 'use' | 'plugin'
const methodNames = new Set(['use', 'plugin', 'get'])
const literalString = (value: ts.Node) => (ts.isStringLiteralLike(value) ? value.text : undefined)

function builtin(
  input: ts.Expression,
  checker: ts.TypeChecker,
  module: 'node:module' | 'node:url',
  name: string,
): boolean {
  const node = unwrapNativeExpression(input)
  if (!ts.isIdentifier(node)) return false
  const binding = checker.getSymbolAtLocation(node)
  const declaration = binding?.declarations?.[0]
  if (
    binding?.declarations?.length !== 1 ||
    !declaration ||
    !ts.isImportSpecifier(declaration) ||
    declaration.isTypeOnly ||
    (declaration.propertyName ?? declaration.name).text !== name
  )
    return false
  const clause = declaration.parent.parent
  return !clause.isTypeOnly && literalString(clause.parent.moduleSpecifier) === module
}

function property(input: ts.Expression, name: string): ts.PropertyAccessExpression | undefined {
  const node = unwrapNativeExpression(input)
  if (ts.isPropertyAccessExpression(node) && !ts.isOptionalChain(node) && node.name.text === name) {
    return node
  }
}

function writesUrlBinding(node: ts.Node, url: ts.Symbol, provenance: NativeProvenance): boolean {
  if (
    !ts.isBinaryExpression(node) ||
    node.operatorToken.kind < ts.SyntaxKind.FirstAssignment ||
    node.operatorToken.kind > ts.SyntaxKind.LastAssignment
  )
    return false
  const target = unwrapNativeExpression(node.left)
  if (ts.isIdentifier(target)) return provenance.symbol(target) === url
  if (!ts.isPropertyAccessExpression(target) && !ts.isElementAccessExpression(target)) return false
  const receiver = unwrapNativeExpression(target.expression)
  if (!ts.isIdentifier(receiver) || receiver.text !== 'globalThis') return false
  return ts.isPropertyAccessExpression(target)
    ? target.name.text === 'URL'
    : literalString(unwrapNativeExpression(target.argumentExpression)) === 'URL'
}

function ordinaryCall(input: ts.Expression, count: number): ts.CallExpression | undefined {
  const node = unwrapNativeExpression(input)
  if (
    ts.isCallExpression(node) &&
    !ts.isOptionalChain(node) &&
    node.arguments.length === count &&
    !node.arguments.some(ts.isSpreadElement)
  )
    return node
}

function boundedSourceCheck(root: ts.Node, accepts: (node: ts.Node) => boolean): boolean {
  const pending: ts.Node[] = [root]
  let budget = 100_000
  while (pending.length) {
    if (--budget < 0) return false
    const node = pending.pop()!
    if (!accepts(node)) return false
    if (!ts.isTypeNode(node) || ts.isExpressionWithTypeArguments(node)) {
      ts.forEachChild(node, (child) => {
        pending.push(child)
      })
    }
  }
  return true
}

function localUses(
  scope: ts.SourceFile | ts.Block,
  name: ts.Identifier,
  provenance: NativeProvenance,
  accepts: (use: ts.Identifier) => boolean,
): boolean {
  const binding = provenance.symbol(name)
  if (!binding) return false
  return boundedSourceCheck(scope, (node) => {
    if (ts.isWithStatement(node)) return false
    if (ts.isCallExpression(node)) {
      const target = unwrapNativeExpression(node.expression)
      if (ts.isIdentifier(target) && target.text === 'eval') return false
    }
    return (
      !ts.isIdentifier(node) ||
      node === name ||
      valueSymbol(node, provenance) !== binding ||
      accepts(node)
    )
  })
}

function hasOrdinaryNamespace(source: ts.SourceFile): boolean {
  const names = new Set<string>()
  for (const statement of source.statements) {
    if (ts.isExportDeclaration(statement)) {
      if (!statement.exportClause || !ts.isNamedExports(statement.exportClause)) return false
      for (const element of statement.exportClause.elements) names.add(element.name.text)
      continue
    }
    if (
      !ts.canHaveModifiers(statement) ||
      !ts.getModifiers(statement)?.some(({ kind }) => kind === ts.SyntaxKind.ExportKeyword) ||
      ts.getModifiers(statement)?.some(({ kind }) => kind === ts.SyntaxKind.DefaultKeyword)
    )
      continue
    // An exported binding named "then" intercepts import() promise resolution.
    if (ts.isFunctionDeclaration(statement) || ts.isClassDeclaration(statement)) {
      if (statement.name) names.add(statement.name.text)
    } else if (ts.isVariableStatement(statement)) {
      for (const declaration of statement.declarationList.declarations) {
        if (!ts.isIdentifier(declaration.name)) return false
        names.add(declaration.name.text)
      }
    }
  }
  return names.has('Context') && !names.has('then')
}

type InstalledContext = {
  readonly evidence: NativeNodeCordisResolution
  readonly methods: ReadonlySet<RegistrationName>
}

const options: ts.CompilerOptions = {
  module: ts.ModuleKind.NodeNext,
  moduleResolution: ts.ModuleResolutionKind.NodeNext,
  noEmit: true,
  noLib: true,
  skipLibCheck: true,
  types: [],
}

function inspectPackage(anchor: URL): InstalledContext | undefined {
  const anchorFile = fileURLToPath(anchor)
  if (basename(anchorFile) !== 'package.json' || !statSync(anchorFile).isFile()) return
  const entryFile = realpathSync(createRequire(anchor).resolve('cordis'))
  const identity = installedPackage(entryFile)
  if (
    !identity ||
    identity.name !== 'cordis' ||
    !/^4\./.test(identity.version) ||
    !(entryFile.endsWith('.mjs') || (entryFile.endsWith('.js') && identity.type === 'module'))
  )
    return

  const bytes = readFileSync(entryFile)
  const source = ts.createSourceFile(entryFile, bytes.toString('utf8'), ts.ScriptTarget.Latest)
  if (!hasOrdinaryNamespace(source)) return

  const selected = ts.resolveModuleName(
    'cordis',
    join(dirname(anchorFile), '__cordis_native_loader__.cts'),
    options,
    ts.sys,
    undefined,
    undefined,
    ts.ModuleKind.CommonJS,
  ).resolvedModule
  if (!selected) return
  const declarationFile = realpathSync(selected.resolvedFileName)
  if (installedPackage(declarationFile)?.root !== identity.root) return

  const types = ts.createProgram([declarationFile], options)
  const declaration = types.getSourceFile(declarationFile)
  if (!declaration?.isDeclarationFile) return
  const checker = types.getTypeChecker()
  const module = checker.getSymbolAtLocation(declaration)
  const exported = module && checker.getExportsOfModule(module).find(({ name }) => name === 'Context')
  if (!exported) return
  const context = exported.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(exported) : exported
  if (
    !context.declarations?.some(
      (node) =>
        ts.isClassDeclaration(node) &&
        installedPackage(node.getSourceFile().fileName)?.root === identity.root,
    )
  )
    return

  const declared = checker.getDeclaredTypeOfSymbol(context)
  const methods = new Set<RegistrationName>()
  for (const name of ['use', 'plugin'] as const) {
    const member = declared.getProperty(name)
    if (
      member?.declarations?.some(
        (node) =>
          installedPackage(node.getSourceFile().fileName)?.root === identity.root &&
          checker.getTypeOfSymbolAtLocation(member, node).getCallSignatures().length > 0,
      )
    )
      methods.add(name)
  }
  if (!methods.size) return
  return {
    methods,
    evidence: Object.freeze({
      kind: 'node-cordis-resolution',
      package: 'cordis',
      version: identity.version,
      anchorFile,
      entryFile,
      declarationFile,
      entrySha256: createHash('sha256').update(bytes).digest('hex'),
      premises,
    }),
  }
}

export function sourceModuleFileURL(
  program: ts.Program,
  provenance: NativeProvenance,
  input: ts.Expression,
): URL | undefined {
  const expression = unwrapNativeExpression(input)
  if (!ts.isNewExpression(expression) || expression.arguments?.length !== 2) return
  const constructor = unwrapNativeExpression(expression.expression)
  if (!ts.isIdentifier(constructor) || constructor.text !== 'URL') return
  const url = provenance.symbol(constructor)
  if (
    !url?.declarations?.length ||
    !url.declarations.every(
      (declaration) =>
        program.isSourceFileDefaultLibrary(declaration.getSourceFile()) ||
        provenance.fromPackage(declaration, '@types/node'),
    )
  )
    return
  const [base, meta] = expression.arguments
  const relative = literalString(unwrapNativeExpression(base))
  const moduleUrl = property(meta, 'url')
  if (
    !relative ||
    (!relative.startsWith('./') && !relative.startsWith('../')) ||
    !moduleUrl ||
    !ts.isMetaProperty(moduleUrl.expression) ||
    moduleUrl.expression.keywordToken !== ts.SyntaxKind.ImportKeyword ||
    moduleUrl.expression.name.text !== 'meta'
  )
    return
  const source = expression.getSourceFile()
  const expected = moduleUrl.expression
  if (
    !boundedSourceCheck(
      source,
      (node) =>
        !writesUrlBinding(node, url, provenance) &&
        (!ts.isMetaProperty(node) ||
          node.keywordToken !== ts.SyntaxKind.ImportKeyword ||
          node === expected),
    )
  )
    return
  const sourceFile = pathToFileURL(realpathSync(source.fileName))
  const anchor = new URL(relative, sourceFile)
  if (anchor.protocol === 'file:' && !anchor.search && !anchor.hash) return anchor
}

export class NativeNodeLoader {
  readonly #bindings = new WeakMap<ts.BindingElement, InstalledContext | null>()
  readonly #packages = new Map<string, InstalledContext | null>()

  constructor(
    readonly program: ts.Program,
    readonly provenance: NativeProvenance,
  ) {}

  #selectedPackage(input: ts.Expression): URL | undefined {
    const href = property(input, 'href')
    const path = href && ordinaryCall(href.expression, 1)
    if (!path || !builtin(path.expression, this.provenance.checker, 'node:url', 'pathToFileURL')) return
    const resolve = ordinaryCall(path.arguments[0], 1)
    if (!resolve || literalString(resolve.arguments[0]) !== 'cordis') return
    const receiver = property(resolve.expression, 'resolve')?.expression
    if (!receiver || !ts.isIdentifier(receiver)) return
    const declaration = this.provenance.symbol(receiver)?.valueDeclaration
    if (!declaration || !ts.isVariableDeclaration(declaration) || !ts.isIdentifier(declaration.name))
      return
    const earlier = precedingConst(declaration, receiver)
    if (!earlier || !ts.isSourceFile(earlier.scope)) return
    const create = ordinaryCall(earlier.initializer, 1)
    if (
      !create ||
      !builtin(create.expression, this.provenance.checker, 'node:module', 'createRequire') ||
      !localUses(earlier.scope, declaration.name, this.provenance, (use) => use === receiver)
    )
      return
    return sourceModuleFileURL(this.program, this.provenance, create.arguments[0])
  }

  #contextBinding(binding: ts.BindingElement, initializer: ts.Expression, scope: ts.SourceFile) {
    const cached = this.#bindings.get(binding)
    if (cached !== undefined) return cached
    this.#bindings.set(binding, null)
    const field = binding.propertyName ?? binding.name
    if (
      !ts.isIdentifier(binding.name) ||
      !ts.isObjectBindingPattern(binding.parent) ||
      binding.parent.elements.length !== 1 ||
      !(ts.isIdentifier(field) || ts.isStringLiteral(field)) ||
      field.text !== 'Context' ||
      binding.dotDotDotToken ||
      binding.initializer ||
      !localUses(
        scope,
        binding.name,
        this.provenance,
        (use) =>
          ts.isNewExpression(use.parent) &&
          use.parent.expression === use &&
          (use.parent.arguments?.length ?? 0) === 0,
      )
    )
      return
    const expression = unwrapNativeExpression(initializer)
    if (!ts.isAwaitExpression(expression)) return
    const imported = ordinaryCall(expression.expression, 1)
    if (!imported || imported.expression.kind !== ts.SyntaxKind.ImportKeyword) return
    let found: InstalledContext | null | undefined
    try {
      const anchor = this.#selectedPackage(imported.arguments[0])
      if (!anchor) return
      found = this.#packages.get(anchor.href)
      if (found === undefined) {
        found = inspectPackage(anchor) ?? null
        this.#packages.set(anchor.href, found)
      }
    } catch {
      // An unavailable or inconsistent install does not establish a native origin.
      return
    }
    this.#bindings.set(binding, found)
    return found
  }

  registration(call: ts.CallExpression): NativeNodeCordisResolution | undefined {
    if (ts.isOptionalChain(call)) return
    const target = unwrapNativeExpression(call.expression)
    if (!ts.isPropertyAccessExpression(target) || ts.isOptionalChain(target)) return
    const method = target.name.text
    if (method !== 'use' && method !== 'plugin') return
    const host = unwrapNativeExpression(target.expression)
    if (!ts.isIdentifier(host)) return
    const declaration = this.provenance.symbol(host)?.valueDeclaration
    if (!declaration || !ts.isVariableDeclaration(declaration) || !ts.isIdentifier(declaration.name))
      return
    const earlier = precedingConst(declaration, host)
    if (!earlier) return
    const allocation = unwrapNativeExpression(earlier.initializer)
    if (
      !ts.isNewExpression(allocation) ||
      allocation.arguments?.length ||
      !ts.isIdentifier(allocation.expression)
    )
      return
    const binding = this.provenance.symbol(allocation.expression)?.valueDeclaration
    if (!binding || !ts.isBindingElement(binding) || !ts.isObjectBindingPattern(binding.parent)) return
    const exported = binding.parent.parent
    if (!ts.isVariableDeclaration(exported)) return
    const module = precedingConst(exported, allocation)
    if (!module || !ts.isSourceFile(module.scope) || !ts.isExternalModule(module.scope)) return
    const context = this.#contextBinding(binding, module.initializer, module.scope)
    if (!context?.methods.has(method)) return
    if (
      !localUses(earlier.scope, declaration.name, this.provenance, (use) => {
        const access = use.parent
        return (
          ts.isPropertyAccessExpression(access) &&
          access.expression === use &&
          !ts.isOptionalChain(access) &&
          methodNames.has(access.name.text) &&
          ts.isCallExpression(access.parent) &&
          access.parent.expression === access &&
          !ts.isOptionalChain(access.parent)
        )
      })
    )
      return
    return context.evidence
  }
}
