import ts from 'typescript'
import { EvaluationBuiltins } from './evaluation-builtins.js'
import {
  Callable,
  EvaluationUnknown,
  Opaque,
  arrayIndex,
  isRecord,
  keyOf,
  makeRecord,
  own,
  scalar,
  type Value,
  type ValueRecord,
} from './evaluation-values.js'

export { Callable, EvaluationUnknown, Opaque }
export type { Value, ValueRecord }

export interface EvaluationLimits {
  readonly fuel?: number
  readonly maxCallDepth?: number
  readonly maxSyntaxDepth?: number
  readonly maxCollectionSize?: number
  readonly maxStringLength?: number
}

export type ImportResolver = (specifier: string, exported: string, node: ts.Node) => Value

type Read = (node: ts.Node) => Value
type Completion = { kind: 'return'; value: Value } | { kind: 'break' | 'continue' }
type FunctionNode =
  ts.ArrowFunction | ts.FunctionExpression | ts.FunctionDeclaration | ts.MethodDeclaration
type Binding =
  | { readonly get: Read }
  | { readonly writable: boolean; readonly owner: number; initialized: boolean; value: Value }

class Scope {
  readonly bindings = new Map<string, Binding>()

  receiver: Value

  constructor(readonly parent?: Scope) {
    this.receiver = parent?.receiver
  }

  find(name: string): Binding | undefined {
    for (let scope: Scope | undefined = this; scope; scope = scope.parent) {
      const binding = scope.bindings.get(name)
      if (binding) return binding
    }
  }

  iteration(): Scope {
    const next = new Scope(this.parent)
    next.receiver = this.receiver
    for (const [name, binding] of this.bindings) next.bindings.set(name, { ...binding })
    return next
  }
}

interface Module {
  readonly scope: Scope
  readonly exports: Map<string, Read>
  readonly stars: ts.ExportDeclaration[]
}

const short = Symbol('optional chain short circuit')
type RawValue = Value | typeof short
type Access = { readonly receiver: Value; readonly key: string }

const prototypeNames = new Set([
  '__proto__',
  'constructor',
  'hasOwnProperty',
  'isPrototypeOf',
  'propertyIsEnumerable',
  'toLocaleString',
  'toString',
  'valueOf',
  '__defineGetter__',
  '__defineSetter__',
  '__lookupGetter__',
  '__lookupSetter__',
])

function fail(node: ts.Node, message: string): never {
  throw new EvaluationUnknown(node, message)
}

function limit(value: number | undefined, defaultValue: number): number {
  if (value === undefined) return defaultValue
  if (Number.isSafeInteger(value) && value > 0) return value
  throw new TypeError('Evaluation limits must be positive safe integers.')
}

function modifier(node: ts.Node, kind: ts.SyntaxKind): boolean {
  return ts.canHaveModifiers(node) && !!ts.getModifiers(node)?.some((item) => item.kind === kind)
}

function tokenText(name: ts.PropertyName | ts.ModuleExportName): string | undefined {
  if (ts.isIdentifier(name) || ts.isStringLiteral(name) || ts.isNumericLiteral(name)) return name.text
}

/** Interprets a bounded declaration graph. Project code is never loaded as JavaScript. */
export class Evaluator {
  readonly #program: ts.Program
  readonly #checker: ts.TypeChecker
  readonly #resolveImport: ImportResolver
  readonly #limits: Required<EvaluationLimits>
  readonly #builtins: EvaluationBuiltins
  readonly #modules = new WeakMap<ts.SourceFile, Module>()
  readonly #namespaces = new WeakMap<Opaque, ts.SourceFile>()
  readonly #owned = new WeakMap<Value[] | ValueRecord, number>()
  readonly #sealed = new WeakSet<Callable>()
  readonly #recordSizes = new WeakMap<ValueRecord, number>()
  #lastNode?: ts.Node
  #lastOwner = 0
  #owner = 0
  #fuel = 0
  #syntax = 0
  #calls = 0
  #running = false

  constructor(program: ts.Program, resolveImport: ImportResolver, limits: EvaluationLimits = {}) {
    this.#program = program
    this.#checker = program.getTypeChecker()
    this.#resolveImport = resolveImport
    this.#limits = {
      fuel: limit(limits.fuel, 100_000),
      maxCallDepth: limit(limits.maxCallDepth, 40),
      maxSyntaxDepth: limit(limits.maxSyntaxDepth, 300),
      maxCollectionSize: limit(limits.maxCollectionSize, 4096),
      maxStringLength: limit(limits.maxStringLength, 65_536),
    }
    this.#builtins = new EvaluationBuiltins({
      tick: (node, cost) => this.#tick(node, cost),
      size: (length, node) => this.#size(length, node),
      string: (value, node) => this.#string(value, node),
      stringLength: (length, node) => this.#stringLength(length, node),
      invoke: (value, args, node, receiver) => this.#invoke(value, args, node, receiver),
      create: (value) => this.#create(value),
      mutate: (value, node) => this.#requireOwned(value, node),
    })
  }

  evaluateExport(source: ts.SourceFile, name: string): Value {
    return this.#run(() => this.#readExport(source, name, source, new Set()))
  }

  invoke(value: Value, args: readonly Value[], node: ts.Node): Value {
    if (this.#running) return this.#invoke(value, args, node)
    return this.#run(() => this.#withOwner(() => this.#invoke(value, args, node)))
  }

  /** Charge trusted construction adapters for copying interpreter values. */
  consume(node: ts.Node): void {
    this.#tick(node)
  }

  /** A sealed callback can change data created in its current invocation and its helpers. */
  seal(value: Callable, node: ts.Node): void {
    if (!(value instanceof Callable)) fail(node, 'Expected a callable render or service operation.')
    this.#sealed.add(value)
  }

  #run<T>(action: () => T): T {
    if (this.#running) return action()
    this.#running = true
    this.#fuel = this.#limits.fuel
    try {
      return action()
    } catch (error) {
      if (
        error instanceof RangeError &&
        error.message === 'Maximum call stack size exceeded' &&
        this.#lastNode
      ) {
        fail(this.#lastNode, 'Evaluation exceeded the available stack.')
      }
      throw error
    } finally {
      this.#running = false
    }
  }

  #tick(node: ts.Node, cost = 1): void {
    this.#lastNode = node
    this.#fuel -= cost
    if (this.#fuel < 0) fail(node, 'Evaluation fuel exhausted.')
  }

  #size(length: number, node: ts.Node): void {
    if (length > this.#limits.maxCollectionSize)
      fail(node, 'Collection exceeds the evaluation size limit.')
  }

  #stringLength(length: number, node: ts.Node): void {
    if (length > this.#limits.maxStringLength) fail(node, 'String exceeds the evaluation length limit.')
  }

  #string(value: string, node: ts.Node): string {
    this.#stringLength(value.length, node)
    this.#tick(node, Math.ceil(value.length / 64))
    return value
  }

  #within<T>(node: ts.Node, action: () => T): T {
    this.#tick(node)
    if (this.#syntax >= this.#limits.maxSyntaxDepth) fail(node, 'Evaluation nesting limit reached.')
    this.#syntax++
    try {
      return action()
    } finally {
      this.#syntax--
    }
  }

  #withOwner<T>(action: () => T): T {
    const prior = this.#owner
    this.#owner = ++this.#lastOwner
    try {
      return action()
    } finally {
      this.#owner = prior
    }
  }

  #create<T extends Value[] | ValueRecord>(value: T): T {
    this.#owned.set(value, this.#owner)
    if (isRecord(value)) this.#recordSizes.set(value, Object.keys(value).length)
    return value
  }

  #requireOwned(value: Value[] | ValueRecord, node: ts.Node): void {
    if (this.#owned.get(value) !== this.#owner || this.#owner === 0 || Object.isFrozen(value)) {
      fail(node, 'Evaluation can mutate only data created during this invocation.')
    }
  }

  #invoke(value: Value, args: readonly Value[], node: ts.Node, receiver?: Value): Value {
    this.#size(args.length, node)
    this.#tick(node, 1 + args.length)
    if (!(value instanceof Callable)) fail(node, 'Only evaluated or approved functions can be called.')
    if (this.#calls >= this.#limits.maxCallDepth) fail(node, 'Evaluation call depth limit reached.')
    this.#calls++
    const call = () => value.invoke(args, node, receiver)
    try {
      return this.#sealed.has(value) ? this.#withOwner(call) : call()
    } finally {
      this.#calls--
    }
  }

  #lazy(compute: () => Value): Read {
    let state: 'pending' | 'running' | 'ready' = 'pending'
    let stored: Value
    return (node) => {
      if (state === 'ready') return stored
      if (state === 'running') fail(node, 'Cyclic declaration initialization is outside evaluation.')
      state = 'running'
      try {
        stored = this.#within(node, compute)
        state = 'ready'
        return stored
      } finally {
        if (state === 'running') state = 'pending'
      }
    }
  }

  #module(source: ts.SourceFile): Module {
    const existing = this.#modules.get(source)
    if (existing) return existing
    if (source.isDeclarationFile || this.#program.isSourceFileFromExternalLibrary(source)) {
      fail(source, 'Only project TypeScript declarations can be evaluated.')
    }
    const module: Module = { scope: new Scope(), exports: new Map(), stars: [] }
    for (const statement of source.statements) {
      this.#tick(statement)
      const { scope, exports } = module
      const local =
        (name: string): Read =>
        (node) =>
          this.#read(scope, name, node)
      if (ts.isVariableStatement(statement)) {
        const exported = modifier(statement, ts.SyntaxKind.ExportKeyword)
        const constant =
          (statement.declarationList.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const
        for (const item of statement.declarationList.declarations) {
          const values = new Map<string, Value>()
          this.#tick(item)
          const initialize = this.#lazy(() =>
            this.#withOwner(() => {
              if (!constant || !item.initializer)
                fail(item, 'Module declarations must be initialized constants.')
              try {
                this.#bind(item.name, this.#value(item.initializer, scope), scope, (name, value) =>
                  values.set(name, value),
                )
                return undefined
              } catch (error) {
                values.clear()
                throw error
              }
            }),
          )
          for (const name of this.#bindingNames(item.name)) {
            scope.bindings.set(name, {
              get: (node) => {
                if (!values.has(name)) initialize(node)
                return values.get(name)
              },
            })
            if (exported) exports.set(name, local(name))
          }
        }
      } else if (ts.isFunctionDeclaration(statement)) {
        const get = this.#lazy(() => this.#function(statement, scope))
        if (statement.name) scope.bindings.set(statement.name.text, { get })
        if (modifier(statement, ts.SyntaxKind.DefaultKeyword)) exports.set('default', get)
        else if (statement.name && modifier(statement, ts.SyntaxKind.ExportKeyword)) {
          exports.set(statement.name.text, get)
        }
      } else if (
        ts.isImportDeclaration(statement) &&
        statement.importClause &&
        !statement.importClause.isTypeOnly
      ) {
        const clause = statement.importClause
        const register = (localName: string, name: string, node: ts.Node) => {
          const get = this.#lazy(() => this.#import(statement.moduleSpecifier, name, node))
          scope.bindings.set(localName, { get })
        }
        if (clause.name) register(clause.name.text, 'default', clause.name)
        if (clause.namedBindings && ts.isNamespaceImport(clause.namedBindings)) {
          register(clause.namedBindings.name.text, '*', clause.namedBindings)
        } else if (clause.namedBindings) {
          for (const item of clause.namedBindings.elements) {
            if (!item.isTypeOnly) register(item.name.text, (item.propertyName ?? item.name).text, item)
          }
        }
      } else if (ts.isExportAssignment(statement)) {
        if (!statement.isExportEquals) {
          exports.set(
            'default',
            this.#lazy(() => this.#withOwner(() => this.#value(statement.expression, scope))),
          )
        }
      } else if (ts.isExportDeclaration(statement) && !statement.isTypeOnly) {
        if (!statement.exportClause) module.stars.push(statement)
        else if (ts.isNamespaceExport(statement.exportClause) && statement.moduleSpecifier) {
          const specifier = statement.moduleSpecifier
          exports.set(
            statement.exportClause.name.text,
            this.#lazy(() => this.#import(specifier, '*', statement)),
          )
        } else if (ts.isNamedExports(statement.exportClause)) {
          for (const item of statement.exportClause.elements) {
            if (item.isTypeOnly) continue
            const name = (item.propertyName ?? item.name).text
            const specifier = statement.moduleSpecifier
            exports.set(
              item.name.text,
              specifier ? this.#lazy(() => this.#import(specifier, name, item)) : local(name),
            )
          }
        }
      }
    }
    this.#modules.set(source, module)
    return module
  }

  #projectModule(specifier: ts.Expression, node: ts.Node): ts.SourceFile | undefined {
    if (!ts.isStringLiteral(specifier)) fail(node, 'Expected a literal module specifier.')
    if (!specifier.text.startsWith('./') && !specifier.text.startsWith('../')) return
    const symbol = this.#checker.getSymbolAtLocation(specifier)
    const target = symbol?.declarations?.find(ts.isSourceFile)
    if (
      !target ||
      target.isDeclarationFile ||
      !/\.(?:[cm]?ts|tsx)$/.test(target.fileName) ||
      this.#program.isSourceFileFromExternalLibrary(target)
    ) {
      fail(node, 'The import does not resolve to a project TypeScript source.')
    }
    return target
  }

  #import(specifier: ts.Expression, name: string, node: ts.Node): Value {
    const target = this.#projectModule(specifier, node)
    if (!target) return this.#resolveImport((specifier as ts.StringLiteral).text, name, specifier)
    if (name !== '*') return this.#readExport(target, name, node, new Set())
    const namespace = new Opaque()
    this.#namespaces.set(namespace, target)
    return namespace
  }

  #exported(
    source: ts.SourceFile,
    name: string,
    node: ts.Node,
    seen: Set<ts.SourceFile>,
  ): Read | undefined {
    if (seen.has(source)) return
    seen.add(source)
    return this.#within(node, () => {
      const module = this.#module(source)
      const direct = module.exports.get(name)
      if (direct || name === 'default') return direct
      let match: Read | undefined
      for (const star of module.stars) {
        if (!star.moduleSpecifier) continue
        const target = this.#projectModule(star.moduleSpecifier, star)
        if (!target) fail(star, 'Star exports from packages are outside evaluation.')
        const candidate = this.#exported(target, name, star, seen)
        if (match && candidate && match !== candidate) fail(star, `Ambiguous export ${name}.`)
        if (candidate) match = candidate
      }
      return match
    })
  }

  #readExport(source: ts.SourceFile, name: string, node: ts.Node, seen: Set<ts.SourceFile>): Value {
    const get = this.#exported(source, name, node, seen)
    if (!get) fail(node, `The project source has no evaluated export named ${name}.`)
    return get(node)
  }

  #read(scope: Scope, name: string, node: ts.Node): Value {
    const binding = scope.find(name)
    if (!binding) {
      if (this.#builtins.globals.has(name)) return this.#builtins.globals.get(name)
      fail(node, `Identifier ${name} is outside the evaluated declaration graph.`)
    }
    if ('get' in binding) return binding.get(node)
    if (!binding.initialized) fail(node, `Binding ${name} is not initialized.`)
    return binding.value
  }

  #bindingNames(name: ts.BindingName): string[] {
    const names: string[] = []
    const pending = [name]
    for (const item of pending) {
      this.#tick(item)
      if (ts.isIdentifier(item)) {
        names.push(item.text)
        this.#size(names.length, item)
      } else {
        for (const element of item.elements) {
          this.#tick(element)
          if (ts.isBindingElement(element)) pending.push(element.name)
        }
      }
    }
    return names
  }

  #declare(scope: Scope, name: string, writable: boolean, node: ts.Node): void {
    if (scope.bindings.has(name)) fail(node, `Duplicate local binding ${name}.`)
    scope.bindings.set(name, { writable, owner: this.#owner, initialized: false, value: undefined })
  }

  #initialize(scope: Scope, name: string, value: Value, node: ts.Node): void {
    const binding = scope.bindings.get(name)
    if (!binding || 'get' in binding || binding.initialized)
      fail(node, `Cannot initialize binding ${name}.`)
    binding.value = value
    binding.initialized = true
  }

  #write(scope: Scope, name: string, value: Value, node: ts.Node): void {
    const binding = scope.find(name)
    if (
      !binding ||
      'get' in binding ||
      !binding.writable ||
      !binding.initialized ||
      binding.owner !== this.#owner
    ) {
      fail(node, `Binding ${name} is not mutable in this invocation.`)
    }
    binding.value = value
  }

  #trackedName(name: ts.PropertyName, scope: Scope): string {
    if (ts.isComputedPropertyName(name))
      return this.#string(keyOf(this.#value(name.expression, scope), name), name)
    const text = tokenText(name)
    if (text === undefined) fail(name, 'Unsupported property name.')
    return this.#string(text, name)
  }

  #bind(
    name: ts.BindingName,
    value: Value,
    scope: Scope,
    set: (key: string, value: Value) => void,
  ): void {
    this.#within(name, () => {
      if (ts.isIdentifier(name)) {
        set(name.text, value)
        return
      }
      if (ts.isArrayBindingPattern(name)) {
        const list = this.#iterable(value, name)
        for (const [index, item] of name.elements.entries()) {
          if (!ts.isBindingElement(item)) continue
          let entry = item.dotDotDotToken ? this.#create(list.slice(index)) : list[index]
          if (entry === undefined && item.initializer) entry = this.#value(item.initializer, scope)
          this.#bind(item.name, entry, scope, set)
        }
        return
      }
      if (value === null || value === undefined) fail(name, 'Cannot destructure an absent value.')
      const used = new Set<string>()
      for (const item of name.elements) {
        let entry: Value
        if (item.dotDotDotToken) {
          const rest = this.#create(makeRecord())
          this.#copy(rest, value, used, item)
          entry = rest
        } else {
          const key = item.propertyName
            ? this.#trackedName(item.propertyName, scope)
            : tokenText(item.name as ts.Identifier)
          if (key === undefined) fail(item, 'Expected a property name in object destructuring.')
          used.add(key)
          entry = this.#property(value, key, item)
        }
        if (entry === undefined && item.initializer) entry = this.#value(item.initializer, scope)
        this.#bind(item.name, entry, scope, set)
      }
    })
  }

  #function(node: FunctionNode, closure: Scope): Callable {
    const body = node.body
    if (
      !body ||
      modifier(node, ts.SyntaxKind.AsyncKeyword) ||
      ('asteriskToken' in node && node.asteriskToken)
    ) {
      fail(node, 'Only synchronous functions with a body can be evaluated.')
    }
    const scope = ts.isFunctionExpression(node) && node.name ? new Scope(closure) : closure
    const callable = new Callable((args, site, receiver) => {
      const frame = new Scope(scope)
      if (!ts.isArrowFunction(node)) frame.receiver = receiver
      for (const parameter of node.parameters) {
        if (ts.isIdentifier(parameter.name) && parameter.name.text === 'this') continue
        for (const name of this.#bindingNames(parameter.name))
          this.#declare(frame, name, true, parameter)
      }
      let index = 0
      for (const item of node.parameters) {
        if (ts.isIdentifier(item.name) && item.name.text === 'this') continue
        let value = item.dotDotDotToken ? this.#create(args.slice(index)) : args[index]
        if (value === undefined && item.initializer) value = this.#value(item.initializer, frame)
        this.#bind(item.name, value, frame, (name, entry) => this.#initialize(frame, name, entry, site))
        index++
      }
      if (!ts.isBlock(body)) return this.#value(body, frame)
      const completion = this.#block(body.statements, frame)
      if (completion?.kind === 'return') return completion.value
      if (completion) fail(site, 'Loop control escaped its function.')
      return undefined
    })
    if (ts.isFunctionExpression(node) && node.name)
      scope.bindings.set(node.name.text, { get: () => callable })
    return callable
  }

  #declarations(list: ts.VariableDeclarationList, scope: Scope): void {
    const kind = list.flags & ts.NodeFlags.BlockScoped
    if (kind !== ts.NodeFlags.Const && kind !== ts.NodeFlags.Let) {
      fail(list, 'Use let or const in evaluated helpers.')
    }
    const writable = kind === ts.NodeFlags.Let
    for (const item of list.declarations) {
      for (const name of this.#bindingNames(item.name)) this.#declare(scope, name, writable, item)
    }
  }

  #initializeList(list: ts.VariableDeclarationList, scope: Scope): void {
    for (const item of list.declarations) {
      const value = item.initializer ? this.#value(item.initializer, scope) : undefined
      this.#bind(item.name, value, scope, (name, entry) => this.#initialize(scope, name, entry, item))
    }
  }

  #block(statements: ts.NodeArray<ts.Statement>, scope: Scope): Completion | undefined {
    for (const statement of statements) {
      this.#tick(statement)
      if (ts.isVariableStatement(statement)) this.#declarations(statement.declarationList, scope)
      else if (ts.isFunctionDeclaration(statement) && statement.name) {
        const body = this.#lazy(() => this.#function(statement, scope))
        scope.bindings.set(statement.name.text, { get: body })
      }
    }
    for (const statement of statements) {
      const completion = this.#statement(statement, scope)
      if (completion) return completion
    }
  }

  #statement(node: ts.Statement, scope: Scope): Completion | undefined {
    return this.#within(node, () => {
      if (ts.isBlock(node)) return this.#block(node.statements, new Scope(scope))
      if (ts.isVariableStatement(node)) this.#initializeList(node.declarationList, scope)
      else if (ts.isExpressionStatement(node)) this.#value(node.expression, scope)
      else if (ts.isReturnStatement(node)) {
        return {
          kind: 'return',
          value: node.expression ? this.#value(node.expression, scope) : undefined,
        }
      } else if (ts.isIfStatement(node)) {
        if (this.#value(node.expression, scope)) return this.#statement(node.thenStatement, scope)
        if (node.elseStatement) return this.#statement(node.elseStatement, scope)
      } else if (ts.isForOfStatement(node)) return this.#forOf(node, scope)
      else if (ts.isForStatement(node)) return this.#for(node, scope)
      else if (ts.isWhileStatement(node) || ts.isDoStatement(node)) {
        let first = ts.isDoStatement(node)
        while (first || this.#value(node.expression, scope)) {
          first = false
          const completion = this.#statement(node.statement, scope)
          if (completion?.kind === 'return') return completion
          if (completion?.kind === 'break') break
        }
      } else if (ts.isBreakStatement(node) || ts.isContinueStatement(node)) {
        if (node.label) fail(node, 'Labeled loop control is outside evaluation.')
        return { kind: ts.isBreakStatement(node) ? 'break' : 'continue' }
      } else if (
        !ts.isEmptyStatement(node) &&
        !ts.isFunctionDeclaration(node) &&
        !ts.isTypeAliasDeclaration(node) &&
        !ts.isInterfaceDeclaration(node)
      ) {
        fail(node, `Cannot evaluate statement ${ts.SyntaxKind[node.kind]}.`)
      }
    })
  }

  #forOf(node: ts.ForOfStatement, scope: Scope): Completion | undefined {
    if (node.awaitModifier) fail(node, 'Asynchronous iteration is outside evaluation.')
    const list = this.#iterable(this.#value(node.expression, scope), node.expression)
    for (const value of list) {
      this.#tick(node)
      const frame = new Scope(scope)
      if (ts.isVariableDeclarationList(node.initializer)) {
        const declaration = node.initializer.declarations[0]
        this.#declarations(node.initializer, frame)
        this.#bind(declaration.name, value, frame, (name, entry) =>
          this.#initialize(frame, name, entry, declaration),
        )
      } else {
        this.#assign(node.initializer, frame, () => value)
      }
      const completion = this.#statement(node.statement, frame)
      if (completion?.kind === 'return') return completion
      if (completion?.kind === 'break') break
    }
  }

  #for(node: ts.ForStatement, scope: Scope): Completion | undefined {
    let frame = new Scope(scope)
    let lexical = false
    if (node.initializer) {
      if (ts.isVariableDeclarationList(node.initializer)) {
        lexical = true
        this.#declarations(node.initializer, frame)
        this.#initializeList(node.initializer, frame)
      } else this.#value(node.initializer, frame)
    }
    while (!node.condition || this.#value(node.condition, frame)) {
      this.#tick(node)
      const completion = this.#statement(node.statement, frame)
      if (completion?.kind === 'return') return completion
      if (completion?.kind === 'break') break
      if (lexical) frame = frame.iteration()
      if (node.incrementor) this.#value(node.incrementor, frame)
    }
  }

  #iterable(value: Value, node: ts.Node): Value[] {
    if (Array.isArray(value)) {
      this.#size(value.length, node)
      return value
    }
    if (typeof value === 'string') {
      this.#size(value.length, node)
      this.#tick(node, value.length)
      return [...value]
    }
    return fail(node, 'Only evaluated arrays and strings are iterable.')
  }

  #copy(destination: ValueRecord, value: Value, skip: ReadonlySet<string>, node: ts.Node): void {
    if (
      value === null ||
      value === undefined ||
      typeof value === 'boolean' ||
      typeof value === 'number'
    )
      return
    if (!isRecord(value) && !Array.isArray(value) && typeof value !== 'string') {
      fail(node, 'Only evaluated data can be spread into an object.')
    }
    const keys = Object.keys(value)
    this.#size(keys.length, node)
    this.#tick(node, keys.length)
    for (const key of keys) {
      if (!skip.has(key)) {
        this.#putKey(
          destination,
          key,
          typeof value === 'string' ? value[Number(key)] : own(value, key, node),
          node,
        )
      }
    }
  }

  #property(receiver: Value, key: string, node: ts.Node): Value {
    if (receiver === null || receiver === undefined)
      fail(node, 'Cannot access a property of an absent value.')
    if (receiver instanceof Opaque) {
      const namespace = this.#namespaces.get(receiver)
      if (namespace) return this.#readExport(namespace, key, node, new Set())
      fail(node, 'Opaque values do not expose properties.')
    }
    if (isRecord(receiver)) {
      if (!Object.hasOwn(receiver, key) && prototypeNames.has(key)) {
        fail(node, 'Prototype properties are outside evaluation.')
      }
      return own(receiver, key, node)
    }
    if (Array.isArray(receiver) || typeof receiver === 'string') {
      if (key === 'length') return receiver.length
      const index = arrayIndex(key)
      if (index !== undefined)
        return typeof receiver === 'string' ? receiver[index] : own(receiver, key, node)
      const method =
        typeof receiver === 'string'
          ? this.#builtins.stringMethod(key)
          : this.#builtins.arrayMethod(key)
      if (method) return method
    }
    return fail(node, `Property ${key} is outside evaluation.`)
  }

  #access(
    node: ts.PropertyAccessExpression | ts.ElementAccessExpression,
    scope: Scope,
  ): Access | typeof short {
    const raw = this.#raw(node.expression, scope)
    if (raw === short && ts.isOptionalChain(node)) return short
    const receiver = raw === short ? undefined : raw
    if (node.questionDotToken && (receiver === null || receiver === undefined)) return short
    const key = ts.isPropertyAccessExpression(node)
      ? node.name.text
      : this.#string(keyOf(this.#value(node.argumentExpression, scope), node.argumentExpression), node)
    return { receiver, key }
  }

  #putKey(record: ValueRecord, key: string, value: Value, node: ts.Node): void {
    if (!Object.hasOwn(record, key)) {
      const count = this.#recordSizes.get(record)! + 1
      this.#size(count, node)
      this.#recordSizes.set(record, count)
    }
    record[key] = value
  }

  #set(access: Access, value: Value, node: ts.Node): void {
    const { receiver, key } = access
    if (isRecord(receiver)) {
      this.#requireOwned(receiver, node)
      const descriptor = Object.getOwnPropertyDescriptor(receiver, key)
      if (descriptor && (!Object.hasOwn(descriptor, 'value') || !descriptor.writable)) {
        fail(node, 'Only writable own data properties can be changed.')
      }
      if (!descriptor && key === '__proto__') fail(node, 'Prototype assignment is outside evaluation.')
      this.#putKey(receiver, key, value, node)
      return
    }
    if (Array.isArray(receiver)) {
      this.#requireOwned(receiver, node)
      const index = arrayIndex(key)
      if (index !== undefined && index <= receiver.length) {
        this.#size(Math.max(receiver.length, index + 1), node)
        receiver[index] = value
        return
      }
      if (key === 'length') {
        const length = Number(scalar(value, node))
        if (Number.isInteger(length) && length >= 0 && length <= receiver.length) {
          receiver.length = length
          return
        }
      }
    }
    fail(node, 'Only owned objects and dense arrays can be changed.')
  }

  #reference(target: ts.Expression, scope: Scope): { get: () => Value; set: (value: Value) => void } {
    if (
      ts.isParenthesizedExpression(target) ||
      ts.isNonNullExpression(target) ||
      ts.isAsExpression(target)
    ) {
      return this.#reference(target.expression, scope)
    }
    if (ts.isIdentifier(target)) {
      return {
        get: () => this.#read(scope, target.text, target),
        set: (value) => this.#write(scope, target.text, value, target),
      }
    }
    if (ts.isPropertyAccessExpression(target) || ts.isElementAccessExpression(target)) {
      const access = this.#access(target, scope)
      if (access === short) fail(target, 'An optional chain cannot be assigned.')
      return {
        get: () => this.#property(access.receiver, access.key, target),
        set: (value) => this.#set(access, value, target),
      }
    }
    return fail(target, 'The assignment target is outside evaluation.')
  }

  #assign(target: ts.Expression, scope: Scope, value: () => Value): Value {
    const reference = this.#reference(target, scope)
    const result = value()
    reference.set(result)
    return result
  }

  #arguments(nodes: ts.NodeArray<ts.Expression>, scope: Scope, node: ts.Node): Value[] {
    const output: Value[] = []
    for (const item of nodes) {
      this.#tick(item)
      if (ts.isSpreadElement(item)) {
        const values = this.#iterable(this.#value(item.expression, scope), item)
        this.#size(output.length + values.length, item)
        this.#tick(item, values.length)
        for (const value of values) output.push(value)
      } else {
        if (ts.isOmittedExpression(item)) fail(item, 'Sparse arrays are outside evaluation.')
        output.push(this.#value(item, scope))
        this.#size(output.length, node)
      }
    }
    return output
  }

  #object(node: ts.ObjectLiteralExpression, scope: Scope): ValueRecord {
    const result = this.#create(makeRecord())
    this.#size(node.properties.length, node)
    for (const item of node.properties) {
      this.#tick(item)
      if (ts.isPropertyAssignment(item)) {
        const key = this.#trackedName(item.name, scope)
        if (key === '__proto__' && !ts.isComputedPropertyName(item.name))
          fail(item, 'Prototype assignment is outside evaluation.')
        this.#putKey(result, key, this.#value(item.initializer, scope), item)
      } else if (ts.isShorthandPropertyAssignment(item) && !item.objectAssignmentInitializer) {
        this.#putKey(result, item.name.text, this.#read(scope, item.name.text, item.name), item)
      } else if (ts.isSpreadAssignment(item)) {
        this.#copy(result, this.#value(item.expression, scope), new Set(), item)
      } else if (ts.isMethodDeclaration(item)) {
        this.#putKey(result, this.#trackedName(item.name, scope), this.#function(item, scope), item)
      } else fail(item, 'Only data properties and synchronous methods are evaluated.')
    }
    return result
  }

  #value(node: ts.Expression, scope: Scope): Value {
    const result = this.#raw(node, scope)
    return result === short ? undefined : result
  }

  #raw(node: ts.Expression, scope: Scope): RawValue {
    return this.#within(node, () => {
      if (ts.isIdentifier(node)) return this.#read(scope, node.text, node)
      if (ts.isStringLiteralLike(node)) return this.#string(node.text, node)
      if (ts.isNumericLiteral(node)) return Number(node.text)
      if (
        ts.isParenthesizedExpression(node) ||
        ts.isAsExpression(node) ||
        ts.isSatisfiesExpression(node) ||
        ts.isTypeAssertionExpression(node)
      )
        return this.#value(node.expression, scope)
      if (ts.isNonNullExpression(node))
        return ts.isNonNullChain(node)
          ? this.#raw(node.expression, scope)
          : this.#value(node.expression, scope)
      if (ts.isArrayLiteralExpression(node))
        return this.#create(this.#arguments(node.elements, scope, node))
      if (ts.isObjectLiteralExpression(node)) return this.#object(node, scope)
      if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) return this.#function(node, scope)
      if (ts.isConditionalExpression(node)) {
        return this.#value(this.#value(node.condition, scope) ? node.whenTrue : node.whenFalse, scope)
      }
      if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
        const access = this.#access(node, scope)
        return access === short ? short : this.#property(access.receiver, access.key, node)
      }
      if (ts.isCallExpression(node)) {
        const target = this.#callee(node.expression, scope)
        if (target === short && ts.isOptionalChain(node)) return short
        const { value, receiver } =
          target === short ? { value: undefined, receiver: undefined } : target
        if (node.questionDotToken && (value === null || value === undefined)) return short
        return this.#invoke(value, this.#arguments(node.arguments, scope, node), node, receiver)
      }
      if (ts.isBinaryExpression(node)) return this.#binary(node, scope)
      if (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node))
        return this.#unary(node, scope)
      if (ts.isTemplateExpression(node)) {
        let result = this.#string(node.head.text, node.head)
        for (const span of node.templateSpans) {
          result = this.#string(
            result + keyOf(this.#value(span.expression, scope), span.expression) + span.literal.text,
            span,
          )
        }
        return result
      }
      if (ts.isTypeOfExpression(node)) {
        const value = this.#value(node.expression, scope)
        return value instanceof Callable ? 'function' : typeof value
      }
      if (ts.isVoidExpression(node)) {
        this.#value(node.expression, scope)
        return undefined
      }
      if (ts.isDeleteExpression(node)) {
        if (
          !ts.isPropertyAccessExpression(node.expression) &&
          !ts.isElementAccessExpression(node.expression)
        ) {
          fail(node, 'Only own data properties can be deleted.')
        }
        const access = this.#access(node.expression, scope)
        if (access === short) return true
        if (!isRecord(access.receiver)) fail(node, 'Only own object data properties can be deleted.')
        this.#requireOwned(access.receiver, node)
        if (Object.hasOwn(access.receiver, access.key)) {
          delete access.receiver[access.key]
          this.#recordSizes.set(access.receiver, this.#recordSizes.get(access.receiver)! - 1)
        }
        return true
      }
      switch (node.kind) {
        case ts.SyntaxKind.TrueKeyword:
          return true
        case ts.SyntaxKind.FalseKeyword:
          return false
        case ts.SyntaxKind.NullKeyword:
          return null
        case ts.SyntaxKind.ThisKeyword:
          return scope.receiver
      }
      return fail(node, `Cannot evaluate expression ${ts.SyntaxKind[node.kind]}.`)
    })
  }

  #callee(node: ts.Expression, scope: Scope): { value: Value; receiver?: Value } | typeof short {
    if (
      ts.isParenthesizedExpression(node) ||
      ts.isNonNullExpression(node) ||
      ts.isAsExpression(node) ||
      ts.isSatisfiesExpression(node) ||
      ts.isTypeAssertionExpression(node)
    ) {
      const inner = this.#within(node, () => this.#callee(node.expression, scope))
      return inner === short && !ts.isNonNullChain(node) ? { value: undefined } : inner
    }
    if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
      const access = this.#within(node, () => this.#access(node, scope))
      return access === short
        ? short
        : { value: this.#property(access.receiver, access.key, node), receiver: access.receiver }
    }
    const value = this.#raw(node, scope)
    return value === short ? short : { value }
  }

  #unary(node: ts.PrefixUnaryExpression | ts.PostfixUnaryExpression, scope: Scope): Value {
    if (
      node.operator === ts.SyntaxKind.PlusPlusToken ||
      node.operator === ts.SyntaxKind.MinusMinusToken
    ) {
      const target = this.#reference(node.operand, scope)
      const previous = Number(scalar(target.get(), node))
      const value = previous + (node.operator === ts.SyntaxKind.PlusPlusToken ? 1 : -1)
      target.set(value)
      return ts.isPostfixUnaryExpression(node) ? previous : value
    }
    const result = this.#value(node.operand, scope)
    switch (node.operator) {
      case ts.SyntaxKind.ExclamationToken:
        return !result
      case ts.SyntaxKind.PlusToken:
        return Number(scalar(result, node))
      case ts.SyntaxKind.MinusToken:
        return -Number(scalar(result, node))
      case ts.SyntaxKind.TildeToken:
        return ~Number(scalar(result, node))
      default:
        return fail(node, 'Unsupported unary operator.')
    }
  }

  #binary(node: ts.BinaryExpression, scope: Scope): Value {
    const operator = node.operatorToken.kind
    const right = () => this.#value(node.right, scope)
    if (operator === ts.SyntaxKind.EqualsToken) return this.#assign(node.left, scope, right)

    const op = compound.get(operator)
    if (op !== undefined) {
      const reference = this.#reference(node.left, scope)
      const left = reference.get()
      if (
        (op === ts.SyntaxKind.AmpersandAmpersandToken && !left) ||
        (op === ts.SyntaxKind.BarBarToken && left) ||
        (op === ts.SyntaxKind.QuestionQuestionToken && left !== null && left !== undefined)
      )
        return left
      const value = compute(op, left, right(), node, (text) => this.#string(text, node))
      reference.set(value)
      return value
    }

    const left = this.#value(node.left, scope)
    if (operator === ts.SyntaxKind.AmpersandAmpersandToken) return left && right()
    if (operator === ts.SyntaxKind.BarBarToken) return left || right()
    if (operator === ts.SyntaxKind.QuestionQuestionToken) return left ?? right()
    if (operator === ts.SyntaxKind.CommaToken) return right()
    return compute(operator, left, right(), node, (text) => this.#string(text, node))
  }
}

const compound = new Map<ts.SyntaxKind, ts.SyntaxKind>([
  [ts.SyntaxKind.PlusEqualsToken, ts.SyntaxKind.PlusToken],
  [ts.SyntaxKind.MinusEqualsToken, ts.SyntaxKind.MinusToken],
  [ts.SyntaxKind.AsteriskEqualsToken, ts.SyntaxKind.AsteriskToken],
  [ts.SyntaxKind.AsteriskAsteriskEqualsToken, ts.SyntaxKind.AsteriskAsteriskToken],
  [ts.SyntaxKind.SlashEqualsToken, ts.SyntaxKind.SlashToken],
  [ts.SyntaxKind.PercentEqualsToken, ts.SyntaxKind.PercentToken],
  [ts.SyntaxKind.LessThanLessThanEqualsToken, ts.SyntaxKind.LessThanLessThanToken],
  [ts.SyntaxKind.GreaterThanGreaterThanEqualsToken, ts.SyntaxKind.GreaterThanGreaterThanToken],
  [
    ts.SyntaxKind.GreaterThanGreaterThanGreaterThanEqualsToken,
    ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken,
  ],
  [ts.SyntaxKind.AmpersandEqualsToken, ts.SyntaxKind.AmpersandToken],
  [ts.SyntaxKind.BarEqualsToken, ts.SyntaxKind.BarToken],
  [ts.SyntaxKind.CaretEqualsToken, ts.SyntaxKind.CaretToken],
  [ts.SyntaxKind.AmpersandAmpersandEqualsToken, ts.SyntaxKind.AmpersandAmpersandToken],
  [ts.SyntaxKind.BarBarEqualsToken, ts.SyntaxKind.BarBarToken],
  [ts.SyntaxKind.QuestionQuestionEqualsToken, ts.SyntaxKind.QuestionQuestionToken],
])

function compute(
  operator: ts.SyntaxKind,
  left: Value,
  right: Value,
  node: ts.Node,
  string: (value: string) => string,
): Value {
  switch (operator) {
    case ts.SyntaxKind.AmpersandAmpersandToken:
    case ts.SyntaxKind.BarBarToken:
    case ts.SyntaxKind.QuestionQuestionToken:
      return right
    case ts.SyntaxKind.EqualsEqualsEqualsToken:
      return left === right
    case ts.SyntaxKind.ExclamationEqualsEqualsToken:
      return left !== right
    case ts.SyntaxKind.InKeyword: {
      const key = keyOf(left, node)
      if (isRecord(right) || Array.isArray(right)) {
        if (Array.isArray(right) && key !== 'length' && arrayIndex(key) === undefined) {
          fail(node, 'Inherited array properties are outside membership checks.')
        }
        if (!Object.hasOwn(right, key) && prototypeNames.has(key))
          fail(node, 'Prototype properties are outside evaluation.')
        return Object.hasOwn(right, key)
      }
      return fail(node, 'Property membership requires evaluated data.')
    }
  }
  const a = scalar(left, node)
  const b = scalar(right, node)
  const numeric = () => [Number(a), Number(b)] as const
  if (operator === ts.SyntaxKind.PlusToken && (typeof a === 'string' || typeof b === 'string')) {
    return string(String(a) + String(b))
  }
  if (operator === ts.SyntaxKind.EqualsEqualsToken) return a == b
  if (operator === ts.SyntaxKind.ExclamationEqualsToken) return a != b
  const [x, y] = numeric()
  switch (operator) {
    case ts.SyntaxKind.PlusToken:
      return x + y
    case ts.SyntaxKind.MinusToken:
      return x - y
    case ts.SyntaxKind.AsteriskToken:
      return x * y
    case ts.SyntaxKind.AsteriskAsteriskToken:
      return x ** y
    case ts.SyntaxKind.SlashToken:
      return x / y
    case ts.SyntaxKind.PercentToken:
      return x % y
    case ts.SyntaxKind.LessThanToken:
      return typeof a === 'string' && typeof b === 'string' ? a < b : x < y
    case ts.SyntaxKind.LessThanEqualsToken:
      return typeof a === 'string' && typeof b === 'string' ? a <= b : x <= y
    case ts.SyntaxKind.GreaterThanToken:
      return typeof a === 'string' && typeof b === 'string' ? a > b : x > y
    case ts.SyntaxKind.GreaterThanEqualsToken:
      return typeof a === 'string' && typeof b === 'string' ? a >= b : x >= y
    case ts.SyntaxKind.AmpersandToken:
      return x & y
    case ts.SyntaxKind.BarToken:
      return x | y
    case ts.SyntaxKind.CaretToken:
      return x ^ y
    case ts.SyntaxKind.LessThanLessThanToken:
      return x << y
    case ts.SyntaxKind.GreaterThanGreaterThanToken:
      return x >> y
    case ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken:
      return x >>> y
    default:
      return fail(node, `Unsupported operator ${ts.SyntaxKind[operator]}.`)
  }
}
