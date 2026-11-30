import { createHash } from 'node:crypto'
import ts from 'typescript'
import { bindingsAreStable, immediateNodes, unwrap } from './effects-reachability.js'
import { immutableDeclaration, staticMember, valueSymbol } from './lifecycle-value-flow.js'
import { inInstalledPackage } from './model-origin.js'
import { NativeProvenance, precedingConst } from './native-provenance.js'
import type { SourceOccurrence } from './report.js'

interface ReactionSourceOptions {
  readonly entry: string
  readonly offset: number
  readonly end?: number
}

interface ReactionOccurrence extends SourceOccurrence {
  readonly end: number
}

interface ReactionCallFrame {
  readonly site: ReactionOccurrence
  readonly entry: ReactionOccurrence
}

interface ReactionSourcePath {
  readonly call: ReactionOccurrence
  readonly ownerInstall: ReactionOccurrence
  readonly subjectInstall: ReactionOccurrence
  readonly ownerFrames: readonly ReactionCallFrame[]
  readonly subjectFrames: readonly ReactionCallFrame[]
}

const premises = Object.freeze([
  'exact-cordis-api',
  'selected-source-site-reached',
  'runtime-admits-exact-endpoints',
] as const)

export interface ReactionSourceAuthorityEvidence {
  readonly profile: 'cordis-reaction-source-v1'
  readonly sourceSha256: string
  readonly entry: ReactionOccurrence
  readonly site: ReactionOccurrence
  readonly runtime: ReactionOccurrence
  readonly owner: ReactionOccurrence
  readonly subject: ReactionOccurrence
  readonly component: ReactionOccurrence
  readonly activation?: ReactionOccurrence
  readonly declaration: ReactionOccurrence
  readonly service: ReactionOccurrence
  readonly projection?: ReactionOccurrence
  readonly apiDefault?: ReactionOccurrence
  readonly paths: readonly ReactionSourcePath[]
  readonly premises: typeof premises
}

export type ReactionSourceAuthority =
  | { readonly status: 'candidate'; readonly evidence: ReactionSourceAuthorityEvidence }
  | { readonly status: 'unknown'; readonly reason: string; readonly at?: SourceOccurrence }

class Unsupported extends Error {
  constructor(
    message: string,
    readonly node: ts.Node,
  ) {
    super(message)
  }
}

function at(node: ts.Node): ReactionOccurrence {
  const file = node.getSourceFile()
  const offset = node.getStart(file)
  const { line, character } = file.getLineAndCharacterOfPosition(offset)
  return Object.freeze({
    file: file.fileName,
    offset,
    end: node.getEnd(),
    line: line + 1,
    column: character + 1,
  })
}

function enclosingFunction(node: ts.Node): ts.SignatureDeclaration | undefined {
  for (let cursor = node.parent; cursor; cursor = cursor.parent) {
    if (ts.isFunctionLike(cursor)) return cursor
  }
}

function plainCall(node: ts.Expression): node is ts.CallExpression {
  return (
    ts.isCallExpression(node) && !ts.isOptionalChain(node) && !node.arguments.some(ts.isSpreadElement)
  )
}

function ownFields(input: ts.Expression | undefined): ReadonlyMap<string, ts.Expression> | undefined {
  const value = input && unwrap(input)
  if (!value || !ts.isObjectLiteralExpression(value)) return
  const fields = new Map<string, ts.Expression>()
  for (const item of value.properties) {
    if (!ts.isPropertyAssignment(item) && !ts.isShorthandPropertyAssignment(item)) return
    const { name } = item
    if (!ts.isIdentifier(name) && !ts.isStringLiteralLike(name)) return
    if (name.text === '__proto__' || fields.has(name.text)) return
    fields.set(name.text, ts.isPropertyAssignment(item) ? item.initializer : name)
  }
  return fields
}

function list(input: ts.Expression | undefined): readonly ts.Expression[] | undefined {
  const value = input && unwrap(input)
  if (
    value &&
    ts.isArrayLiteralExpression(value) &&
    !value.elements.some((entry) => ts.isSpreadElement(entry) || ts.isOmittedExpression(entry))
  )
    return value.elements
}

interface Frame {
  readonly fn: ts.FunctionDeclaration
  readonly call: ts.CallExpression
  readonly parent?: Frame
}

interface Origin {
  readonly node: ts.Expression
  readonly frame?: Frame
}

interface Endpoint {
  readonly site: ts.CallExpression
  readonly component: ts.CallExpression
  readonly frames: readonly ReactionCallFrame[]
}

function callFrames(frame: Frame | undefined): readonly ReactionCallFrame[] {
  const frames: ReactionCallFrame[] = []
  for (let active = frame; active; active = active.parent) {
    frames.push(Object.freeze({ site: at(active.call), entry: at(active.fn) }))
  }
  return Object.freeze(frames.reverse())
}

const factoryFiles = {
  createLifecycleRuntime: 'runtime',
  defineComponent: 'definitions',
  defineService: 'service-protocol',
  select: 'projection',
} as const

type Factory = keyof typeof factoryFiles

function inEffectsFile(node: ts.Node | undefined, module: string): boolean {
  const file = node?.getSourceFile().fileName.replaceAll('\\', '/')
  return (
    !!file &&
    (file.endsWith('/effects/' + module + '.ts') || file.endsWith('/effects/' + module + '.d.ts')) &&
    inInstalledPackage(file)
  )
}

function lifecycleMethod(
  call: ts.CallExpression,
  expected: 'install' | 'react',
  checker: ts.TypeChecker,
): boolean {
  const declaration = checker.getResolvedSignature(call)?.declaration
  return (
    !!declaration &&
    ts.isMethodSignature(declaration) &&
    ts.isIdentifier(declaration.name) &&
    declaration.name.text === expected &&
    ts.isInterfaceDeclaration(declaration.parent) &&
    declaration.parent.name.text === 'LifecycleRuntime' &&
    inEffectsFile(declaration, 'runtime')
  )
}

/** Recognize the authentic method signature before checking the receiver and endpoints. */
export function hasReactionSignature(call: ts.CallExpression, checker: ts.TypeChecker): boolean {
  return lifecycleMethod(call, 'react', checker)
}

class SourceAuthority {
  readonly provenance: NativeProvenance
  readonly #stable = new Map<ts.Symbol, boolean>()
  readonly #readonly = new Map<ts.Symbol, boolean>()
  #fuel = 32768
  apiDefault?: ts.Expression

  constructor(
    readonly checker: ts.TypeChecker,
    readonly entry: ts.FunctionDeclaration,
  ) {
    this.provenance = new NativeProvenance(checker)
  }

  #work(node: ts.Node): void {
    if (--this.#fuel < 0) throw new Unsupported('The source inspection limit was reached.', node)
  }

  #require<Value>(value: Value | false | undefined, reason: string, node: ts.Node): Value {
    if (value === false || value === undefined) throw new Unsupported(reason, node)
    return value
  }

  #binding(node: ts.Identifier): ts.Symbol | undefined {
    return valueSymbol(node, this.provenance)
  }

  #stableBinding(symbol: ts.Symbol): boolean {
    const cached = this.#stable.get(symbol)
    if (cached !== undefined) return cached
    const stable =
      symbol.declarations?.length === 1 &&
      bindingsAreStable(this.entry, new Set([symbol]), this.provenance)
    this.#stable.set(symbol, stable)
    return stable
  }

  #memberOfNamespace(input: ts.Expression, name: Factory, permitDefault = true): boolean {
    const value = unwrap(input)
    if (!ts.isIdentifier(value)) return false
    const symbol = this.checker.getSymbolAtLocation(value)
    const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
    if (!symbol || !declaration) return false
    if (ts.isParameter(declaration) && permitDefault) {
      if (
        declaration.parent !== this.entry ||
        declaration.dotDotDotToken ||
        !declaration.initializer ||
        !this.#stableBinding(symbol)
      )
        return false
      if (!this.#memberOfNamespace(declaration.initializer, name, false)) return false
      if (this.apiDefault && this.apiDefault !== declaration.initializer) return false
      this.apiDefault = declaration.initializer
      return true
    }
    if (!ts.isNamespaceImport(declaration) || declaration.parent.isTypeOnly) return false
    const reference = declaration.parent.parent.moduleSpecifier
    const module = this.checker.getSymbolAtLocation(reference)
    const member =
      module && this.checker.getExportsOfModule(module).find((entry) => entry.name === name)
    const exported =
      member && member.flags & ts.SymbolFlags.Alias ? this.checker.getAliasedSymbol(member) : member
    return exported?.name === name && inEffectsFile(exported.valueDeclaration, factoryFiles[name])
  }

  #factory(input: ts.Expression, name: Factory): boolean {
    const value = unwrap(input)
    this.#work(value)
    const access = staticMember(value)
    if (access) return access.key === name && this.#memberOfNamespace(access.base, name)
    if (!ts.isIdentifier(value)) return false
    const raw = this.checker.getSymbolAtLocation(value)
    const binding = this.#binding(value)
    const declaration = raw?.valueDeclaration ?? raw?.declarations?.[0]
    if (!binding || !declaration) return false
    if (ts.isImportSpecifier(declaration)) {
      return (
        !declaration.isTypeOnly &&
        !declaration.parent.parent.isTypeOnly &&
        binding.name === name &&
        inEffectsFile(binding.valueDeclaration, factoryFiles[name])
      )
    }
    if (immutableDeclaration(declaration)) {
      const initial = precedingConst(declaration, value)
      return !!initial && this.#factory(initial.initializer, name)
    }
    if (
      ts.isBindingElement(declaration) &&
      !declaration.initializer &&
      !declaration.dotDotDotToken &&
      ts.isObjectBindingPattern(declaration.parent) &&
      immutableDeclaration(declaration.parent.parent)
    ) {
      const key = declaration.propertyName ?? declaration.name
      const initial = precedingConst(declaration.parent.parent, value)
      return (
        (ts.isIdentifier(key) || ts.isStringLiteralLike(key)) &&
        key.text === name &&
        !!initial &&
        this.#memberOfNamespace(initial.initializer, name)
      )
    }
    return false
  }

  #localFunction(input: ts.Expression): ts.FunctionDeclaration | undefined {
    const node = unwrap(input)
    if (!ts.isIdentifier(node)) return
    const symbol = this.#binding(node)
    const fn = symbol?.valueDeclaration
    if (
      symbol &&
      fn &&
      ts.isFunctionDeclaration(fn) &&
      fn.parent === this.entry.body &&
      fn.body &&
      !fn.asteriskToken &&
      !ts.getModifiers(fn)?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword) &&
      fn.parameters.every(
        ({ name, initializer, dotDotDotToken }) =>
          ts.isIdentifier(name) && name.text !== 'this' && !initializer && !dotDotDotToken,
      ) &&
      this.#stableBinding(symbol)
    )
      return fn
  }

  #references(symbol: ts.Symbol, use: (ref: ts.Identifier) => boolean): boolean {
    const name = (symbol.valueDeclaration as ts.NamedDeclaration | undefined)?.name
    const visit = (node: ts.Node): true | undefined => {
      this.#work(node)
      if (ts.isIdentifier(node) && node !== name && this.#binding(node) === symbol && !use(node))
        return true
      if (ts.isExpressionWithTypeArguments(node)) return visit(node.expression)
      if (!ts.isTypeNode(node)) return ts.forEachChild(node, visit)
    }
    return !visit(this.entry)
  }

  #readonlyRecord(symbol: ts.Symbol): boolean {
    const declaration = symbol.valueDeclaration
    const owner = declaration && enclosingFunction(declaration)
    // Only uses inside this host entry are sealed by the local reference scan.
    if (!owner || (owner !== this.entry && owner.parent !== this.entry.body)) return false
    const cached = this.#readonly.get(symbol)
    if (cached !== undefined) return cached
    this.#readonly.set(symbol, false)
    const stable =
      this.#stableBinding(symbol) &&
      this.#references(symbol, (node) => {
        const parent = node.parent
        if (
          (ts.isPropertyAccessExpression(parent) ||
            (ts.isElementAccessExpression(parent) &&
              ts.isStringLiteralLike(parent.argumentExpression))) &&
          parent.expression === node
        ) {
          let value: ts.Node = parent
          while (ts.isExpression(value.parent) && unwrap(value.parent) === parent) value = value.parent
          const outer = value.parent
          return (
            !(
              (ts.isCallExpression(outer) || ts.isNewExpression(outer)) &&
              outer.expression === value
            ) &&
            !ts.isTaggedTemplateExpression(outer) &&
            !ts.isDeleteExpression(outer)
          )
        }
        if (
          immutableDeclaration(parent) &&
          parent.initializer === node &&
          ts.isIdentifier(parent.name)
        ) {
          const alias = this.#binding(parent.name)
          return !!alias && this.#readonlyRecord(alias)
        }
        if (ts.isCallExpression(parent) && plainCall(parent)) {
          const fn = this.#localFunction(parent.expression)
          const name = fn?.parameters[parent.arguments.indexOf(node)]?.name
          const parameter = name && ts.isIdentifier(name) && this.#binding(name)
          return !!parameter && this.#readonlyRecord(parameter)
        }
        return false
      })
    this.#readonly.set(symbol, stable)
    return stable
  }

  #returned(fn: ts.FunctionDeclaration): ts.Expression | undefined {
    const tail = fn.body!.statements.at(-1)
    if (!tail || !ts.isReturnStatement(tail)) return
    let separateReturn = false
    immediateNodes(fn.body!, (node) => {
      this.#work(node)
      if (ts.isReturnStatement(node) && node !== tail) separateReturn = true
    })
    return separateReturn ? undefined : tail.expression
  }

  #origin(
    input: ts.Expression,
    frame?: Frame,
    fields: readonly string[] = [],
    depth = 0,
  ): Origin | undefined {
    const node = unwrap(input)
    this.#work(node)
    if (depth > 64 || fields.length > 1) return
    if (ts.isIdentifier(node)) {
      const symbol = this.#binding(node)
      const declaration = symbol?.valueDeclaration
      if (!symbol || !declaration || (fields.length && !this.#readonlyRecord(symbol))) return
      if (immutableDeclaration(declaration)) {
        const initial = precedingConst(declaration, node)
        let lexical = frame
        const fn = enclosingFunction(declaration)
        while (lexical && lexical.fn !== fn) lexical = lexical.parent
        if (initial && (lexical || !fn || fn === this.entry)) {
          return this.#origin(initial.initializer, lexical, fields, depth + 1)
        }
      }
      if (ts.isParameter(declaration) && this.#stableBinding(symbol)) {
        for (let current = frame; current; current = current.parent) {
          if (current.fn !== declaration.parent) continue
          const argument = current.call.arguments[current.fn.parameters.indexOf(declaration)]
          return argument && this.#origin(argument, current.parent, fields, depth + 1)
        }
      }
      return
    }
    const member = staticMember(node)
    if (member) return this.#origin(member.base, frame, [member.key, ...fields], depth + 1)
    if (plainCall(node)) {
      const fn = this.#localFunction(node.expression)
      if (fn) {
        for (let active = frame; active; active = active.parent) if (active.fn === fn) return
        const result = this.#returned(fn)
        const next = { fn, call: node, parent: frame }
        return result && this.#origin(result, next, fields, depth + 1)
      }
    }
    if (!fields.length) return { node, frame }
    if (!ts.isObjectLiteralExpression(node)) return
    const [key, ...rest] = fields
    for (let index = node.properties.length - 1; index >= 0; index--) {
      const property = node.properties[index]
      if (ts.isSpreadAssignment(property))
        return this.#origin(property.expression, frame, fields, depth + 1)
      if (!ts.isPropertyAssignment(property) && !ts.isShorthandPropertyAssignment(property)) return
      const { name } = property
      if (!ts.isIdentifier(name) && !ts.isStringLiteralLike(name)) return
      if (name.text === '__proto__') return
      if (name.text === key) {
        const value = ts.isPropertyAssignment(property) ? property.initializer : name
        return this.#origin(value, frame, rest, depth + 1)
      }
    }
  }

  #constructorCall(input: ts.Expression, name: Factory, frame?: Frame): ts.CallExpression | undefined {
    const node = this.#origin(input, frame)?.node
    if (!node || !plainCall(node) || !this.#factory(node.expression, name)) return
    // A helper may evaluate the same construction site multiple times and return different tokens.
    // Only singleton lexical declarations of this entry or module can denote exact identities.
    let value: ts.Node = node
    while (ts.isExpression(value.parent) && unwrap(value.parent) === node) value = value.parent
    const declaration = value.parent
    if (!immutableDeclaration(declaration) || declaration.initializer !== value) return
    const block = declaration.parent.parent.parent
    if (block === this.entry.body || block === this.entry.getSourceFile()) return node
  }

  #runtimeMethod(call: ts.CallExpression, expected: 'install' | 'react'): ts.Expression | undefined {
    const member = staticMember(unwrap(call.expression))
    if (member?.key === expected && lifecycleMethod(call, expected, this.checker)) return member.base
  }

  #endpoint(input: ts.Expression, runtime: ts.CallExpression, frame?: Frame): Endpoint | undefined {
    const value = this.#origin(input, frame)
    const site = value?.node
    if (!site || !plainCall(site) || site.arguments.length < 2 || site.arguments.length > 3) return
    const receiver = this.#runtimeMethod(site, 'install')
    if (!receiver || this.#constructorCall(receiver, 'createLifecycleRuntime', value.frame) !== runtime)
      return
    const options = site.arguments[2]
    if (options) {
      const fields = ownFields(options)
      if (!fields || [...fields.keys()].some((key) => key !== 'instance')) return
    }
    const component = this.#constructorCall(site.arguments[0], 'defineComponent', value.frame)
    if (component) return { site, component, frames: callFrames(value.frame) }
  }

  #frames(site: ts.CallExpression): readonly (Frame | undefined)[] {
    const helper = enclosingFunction(site)
    if (helper === this.entry) return [undefined]
    if (!helper || !ts.isFunctionDeclaration(helper) || !helper.name) return []
    const symbol = this.#binding(helper.name)
    if (!symbol || this.#localFunction(helper.name) !== helper) return []
    const frames: Frame[] = []
    const local = this.#references(symbol, (node) => {
      const call = node.parent
      if (
        !ts.isCallExpression(call) ||
        !plainCall(call) ||
        call.expression !== node ||
        enclosingFunction(call) !== this.entry
      )
        return false
      frames.push({ fn: helper, call })
      return frames.length <= 32
    })
    return local ? frames : []
  }

  inspect(site: ts.CallExpression): ReactionSourceAuthorityEvidence {
    this.#require(
      plainCall(site) && site.arguments.length === 4,
      'Expected an exact host reaction call.',
      site,
    )
    const receiver = this.#require(
      this.#runtimeMethod(site, 'react'),
      'Expected the authentic Runtime react method.',
      site,
    )
    const runtime = this.#require(
      this.#constructorCall(receiver, 'createLifecycleRuntime'),
      'Could not resolve the exact Runtime constructor.',
      receiver,
    )
    const rootsField = ownFields(runtime.arguments[0])?.get('roots')
    const roots = this.#require(
      list(rootsField),
      'Expected a finite default-Realm root list.',
      runtime,
    ).map((item) =>
      this.#require(
        this.#constructorCall(item, 'defineComponent'),
        'Could not resolve a root component.',
        item,
      ),
    )
    const child = this.#require(
      this.#constructorCall(site.arguments[1], 'defineComponent'),
      'Could not resolve the reaction component.',
      site,
    )
    const frames = this.#frames(site)
    this.#require(
      frames.length > 0,
      'The host call is outside the direct or closed local helper profile.',
      site,
    )

    const endpoints = frames.map((frame) => {
      const left = this.#require(
        this.#endpoint(site.arguments[0], runtime, frame),
        'Could not prove the owner handle origin.',
        site.arguments[0],
      )
      const right = this.#require(
        this.#endpoint(site.arguments[2], runtime, frame),
        'Could not prove the subject handle origin.',
        site.arguments[2],
      )
      return { frame, left, right }
    })
    const {
      left: { component: owner },
      right: { component: subject },
    } = endpoints[0]
    this.#require(
      owner !== subject &&
        roots.includes(owner) &&
        roots.includes(subject) &&
        endpoints.every(({ left, right }) => left.component === owner && right.component === subject),
      'All paths need the same distinct owner and subject component definitions in this root list.',
      site,
    )
    const paths = endpoints.map(({ frame, left, right }) =>
      Object.freeze({
        call: at(frame?.call ?? site),
        ownerInstall: at(left.site),
        subjectInstall: at(right.site),
        ownerFrames: left.frames,
        subjectFrames: right.frames,
      }),
    )

    const declarations = list(ownFields(owner.arguments[0])?.get('reactions'))
    const matches = declarations?.flatMap((declaration) => {
      const fields = ownFields(declaration)
      const component = fields?.get('component')
      const grant = fields?.get('subject')
      return fields?.size === 2 &&
        component &&
        grant &&
        this.#constructorCall(component, 'defineComponent') === child
        ? [{ declaration, grant }]
        : []
    })
    const { declaration, grant } = this.#require(
      matches?.length === 1 && matches[0],
      'Expected one exact declared owner reaction edge.',
      owner,
    )
    const projection = this.#constructorCall(grant, 'select')
    if (projection) {
      const masks = ownFields(projection.arguments[1])
      this.#require(
        projection.arguments.length === 2 &&
          masks &&
          [...masks].every(([phase, value]) => {
            const entries = list(value)
            return (
              ['activate', 'invoke', 'startup'].includes(phase) &&
              !!entries?.every((item) => ts.isStringLiteralLike(unwrap(item)))
            )
          }),
        'Expected immutable inline projection masks.',
        projection,
      )
    }
    const service = this.#require(
      this.#constructorCall(projection?.arguments[0] ?? grant, 'defineService'),
      'Could not resolve the subject service constructor.',
      grant,
    )
    const fields = ownFields(child.arguments[0])
    const deps = list(fields?.get('requires'))
    this.#require(
      fields &&
        deps?.length === 1 &&
        this.#constructorCall(deps[0], projection ? 'select' : 'defineService') ===
          (projection ?? service) &&
        !['optional', 'provides', 'exports', 'children', 'reactions'].some((key) => fields.has(key)),
      'The reaction needs its sole required subject as the exact declared grant.',
      child,
    )
    const exports = list(ownFields(subject.arguments[0])?.get('exports'))
    this.#require(
      exports?.some((item) => this.#constructorCall(item, 'defineService') === service),
      'The subject installation must export the exact physical service.',
      subject,
    )
    const callback = child.arguments[1] && unwrap(child.arguments[1])
    const activation =
      callback &&
      (ts.isArrowFunction(callback) || ts.isFunctionExpression(callback)) &&
      !callback.asteriskToken
        ? at(callback)
        : undefined
    return Object.freeze({
      profile: 'cordis-reaction-source-v1',
      sourceSha256: createHash('sha256').update(site.getSourceFile().text).digest('hex'),
      entry: at(this.entry),
      site: at(site),
      runtime: at(runtime),
      owner: at(owner),
      subject: at(subject),
      component: at(child),
      ...(activation && { activation }),
      declaration: at(declaration),
      service: at(service),
      ...(projection && { projection: at(projection) }),
      ...(this.apiDefault && { apiDefault: at(this.apiDefault) }),
      paths: Object.freeze(paths),
      premises,
    })
  }
}

/** Inspect one host attachment. Live generations and release completion are checked independently. */
export function inspectReactionSourceAuthority(
  program: ts.Program,
  source: ts.SourceFile,
  { entry, offset, end }: ReactionSourceOptions,
): ReactionSourceAuthority {
  if (program.getSourceFile(source.fileName) !== source || source.isDeclarationFile) {
    return {
      status: 'unknown',
      reason: 'Expected the actual source of the supplied TypeScript program.',
    }
  }
  const checker = program.getTypeChecker()
  const module = checker.getSymbolAtLocation(source)
  const exported = module && checker.getExportsOfModule(module).find((symbol) => symbol.name === entry)
  const fn = exported?.valueDeclaration
  if (!fn || !ts.isFunctionDeclaration(fn) || fn.getSourceFile() !== source || !fn.body) {
    return { status: 'unknown', reason: 'Expected an exact exported host function with a body.' }
  }
  let site: ts.CallExpression | undefined
  function locate(node: ts.Node): void {
    if (node.getFullStart() > offset || node.end <= offset) return
    if (
      ts.isCallExpression(node) &&
      node.getStart(source) === offset &&
      (end === undefined || node.getEnd() === end)
    )
      site = node
    if (!site) ts.forEachChild(node, locate)
  }
  locate(fn.body)
  if (!site) return { status: 'unknown', reason: 'No authored call starts at the selected offset.' }
  try {
    return { status: 'candidate', evidence: new SourceAuthority(checker, fn).inspect(site) }
  } catch (error) {
    if (!(error instanceof Unsupported)) throw error
    return { status: 'unknown', reason: error.message, at: at(error.node) }
  }
}
