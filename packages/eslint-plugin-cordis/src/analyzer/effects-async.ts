import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { bindingsAreStable, immediateNodes, literalTruth, unwrap } from './effects-reachability.js'
import { precedingConst, type NativeProvenance } from './native-provenance.js'
import {
  FixedSourceFunctions,
  namedValueBinding,
  nativeEsm,
  staticMember,
  valueSymbol,
} from './lifecycle-value-flow.js'
import { PlainRecordSyntax, type PlainRecord } from './plain-record.js'
import { joinsCallback } from './joined-callback.js'
import {
  localPromiseCompletion,
  type LocalPromiseValue,
  type LocalCompletion,
} from './promise-consumption.js'
import { nativeFileOpen } from './native-file-work.js'
import { directFileDriver, fileReleaseAfter, type FileRelease } from './native-file-release.js'
import { protectedFileHandoff, type FileHandoff } from './native-file-handoff.js'
import { localResourceDelivery } from './resource-delivery-source.js'
import { summarizeSourceJoin } from './source-join.js'
import { settlesAfter, type NativePromiseOperation } from './promise-settlement.js'
import { isAsyncFunction } from './structured-control.js'

export interface AsyncForkAuthority {
  readonly root: ts.ParameterDeclaration
  readonly steps: readonly {
    readonly kind: 'alias' | 'with-scope'
    readonly at: ts.Node
  }[]
}

export type ResolvedAsyncValue = {
  readonly node: ts.Expression
  readonly helpers: readonly ts.CallExpression[]
} & (
  | { readonly kind: 'record'; readonly fields: readonly string[] }
  | {
      readonly kind:
        | 'scope'
        | 'withScope'
        | 'withPublication'
        | 'acquire'
        | 'closure'
        | 'invocation-method'
        | 'literal'
    }
)

export type NativeFileWork = {
  readonly verdict: 'verified' | 'refuted' | 'unknown'
  readonly node: ts.CallExpression
  readonly helpers: readonly ts.CallExpression[]
  readonly nativeFile: {
    readonly completion: 'joined' | 'detached' | 'unresolved'
    readonly at: ts.Node
    readonly promiseIntrinsic?: true
  }
}

export type NativeFileRelease = {
  readonly verdict: 'verified' | 'refuted' | 'unknown'
  readonly node: ts.CallExpression
  readonly helpers: readonly ts.CallExpression[]
  readonly fileRelease: FileRelease
  readonly ownership: 'source' | 'managed-driver'
}

type NativeFileHandoff = {
  readonly verdict: 'verified' | 'unknown' | 'refuted'
  readonly node: ts.CallExpression
  readonly helpers: readonly ts.CallExpression[]
  readonly fileHandoff: FileHandoff
}

export type AsyncOwnership =
  | {
      readonly verdict: 'verified'
      readonly ownership: 'framework-child'
      readonly node: ts.CallExpression
      readonly helpers: readonly ts.CallExpression[]
      readonly authority: AsyncForkAuthority
      readonly child?: Closure
    }
  | {
      readonly verdict: 'verified'
      readonly ownership: 'framework-publication'
      readonly node: ts.CallExpression
      readonly helpers: readonly ts.CallExpression[]
      readonly child?: Closure
    }
  | {
      readonly verdict: 'verified'
      readonly ownership: 'source-joined' | 'framework-resource'
      readonly promiseJoinBoundary?: ts.Node
      readonly node: ts.CallExpression
      readonly helpers: readonly ts.CallExpression[]
    }
  | {
      readonly verdict: 'refuted'
      readonly node: ts.CallExpression
      readonly borrow: ts.Node
      readonly helpers: readonly ts.CallExpression[]
    }
  | NativeFileWork
  | NativeFileRelease
  | NativeFileHandoff
  | {
      readonly verdict: 'unknown'
      readonly node: ts.CallExpression
      readonly helpers: readonly ts.CallExpression[]
      readonly host?: HostContractSite
    }

interface HostContractSite {
  readonly configurationPath: readonly string[]
  readonly completion: Consumption
  readonly borrowed: readonly ts.Expression[]
}

interface ActivationConfig {
  readonly binding: ts.Symbol
  readonly body: ts.ConciseBody
}

type Closure = Extract<Callback, ts.ArrowFunction | ts.FunctionExpression | ts.FunctionDeclaration>
type Authority =
  | { readonly kind: 'scope' | 'withScope'; readonly authority: AsyncForkAuthority }
  | { readonly kind: 'withPublication' | 'acquire' | 'invocation-method' }
  | { readonly kind: 'facade' }
type ResourceOrigin = { readonly kind: 'node-file-open' }
type RecordField =
  | Exclude<Authority, { readonly kind: 'facade' }>
  | ResourceOrigin
  | { readonly kind: 'literal' }
  | InvocationRecord
interface InvocationRecord extends PlainRecord<RecordField> {}
type HostOrigin = { readonly kind: 'host-config'; readonly path: readonly string[] }
type Value =
  | Authority
  | ResourceOrigin
  | HostOrigin
  | InvocationRecord
  | { readonly kind: 'closure'; readonly callback: Closure; readonly environment: Environment }
type Environment = ReadonlyMap<ts.Symbol, Value>
type Consumption = 'awaited' | 'returned' | 'discarded' | 'opaque'

interface Syntax {
  readonly program: ts.Program
  readonly provenance: NativeProvenance
  readonly typedFrameworkWork: (call: ts.CallExpression) => boolean
  readonly providerScope?: boolean
  readonly nativeFiles?: true
  readonly activationConfig?: ActivationConfig
  /** Observe resolved reads or creations; surrounding control and effects remain separate. */
  readonly onResolvedValue?: (fact: ResolvedAsyncValue) => void
}

const invocationMethods = new Set([
  'use',
  'self',
  'acquire',
  'emit',
  'dispatch',
  'withScope',
  'withPublication',
])

function closedBindingName(name: ts.BindingName, value: Value | undefined): boolean {
  if (ts.isIdentifier(name)) return true
  if (value?.kind !== 'scope' || !ts.isObjectBindingPattern(name)) return false
  return name.elements.every((part) => {
    if (part.initializer || part.dotDotDotToken || !ts.isIdentifier(part.name)) return false
    const key = part.propertyName ?? part.name
    return (
      (ts.isIdentifier(key) || ts.isStringLiteral(key)) &&
      (key.text === 'signal' || (key.text !== 'self' && invocationMethods.has(key.text)))
    )
  })
}

function closedParameterEntry(
  parameter: ts.ParameterDeclaration,
  argument: Value | undefined,
): boolean {
  return (
    !parameter.initializer && !parameter.dotDotDotToken && closedBindingName(parameter.name, argument)
  )
}

/** Prefixes that reach the borrow before evaluating any unrelated expression. */
function deferredEntry(callback: ts.ArrowFunction): ts.Expression | undefined {
  if (
    callback.parameters.some(
      ({ name, initializer, dotDotDotToken }) =>
        !ts.isIdentifier(name) || initializer || dotDotDotToken,
    )
  )
    return
  if (!ts.isBlock(callback.body)) return callback.body
  let first = callback.body.statements[0]
  if (first && ts.isTryStatement(first)) first = first.tryBlock.statements[0]
  if (!first) return
  if (ts.isExpressionStatement(first) || ts.isReturnStatement(first)) return first.expression
  if (ts.isVariableStatement(first) && isConst(first.declarationList)) {
    const [declaration] = first.declarationList.declarations
    if (declaration && ts.isIdentifier(declaration.name)) return declaration.initializer
  }
}

function reachesBeforeOtherEvaluation(
  input: ts.Expression | undefined,
  call: ts.CallExpression,
): boolean {
  for (let cursor = input && unwrap(input); cursor;) {
    if (cursor === call) return true
    if (ts.isOptionalChain(cursor)) return false
    if (
      ts.isCallExpression(cursor) ||
      ts.isPropertyAccessExpression(cursor) ||
      ts.isElementAccessExpression(cursor) ||
      ts.isVoidExpression(cursor)
    ) {
      cursor = unwrap(cursor.expression)
    } else return false
  }
  return false
}

function within(node: ts.Node, ancestor: ts.Node): boolean {
  for (let cursor: ts.Node | undefined = node; cursor; cursor = cursor.parent) {
    if (cursor === ancestor) return true
  }
  return false
}

function isConst(list: ts.Node): boolean {
  return (
    ts.isVariableDeclarationList(list) && (list.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const
  )
}

function member(input: ts.Expression) {
  return staticMember(unwrap(input))
}

function inlineOrdinaryCallback(callback: Callback): callback is ts.FunctionExpression {
  if (!ts.isFunctionExpression(callback) || callback.asteriskToken) return false
  let expression: ts.Expression = callback
  while (ts.isExpression(expression.parent) && unwrap(expression.parent) === callback) {
    expression = expression.parent
  }
  return (
    ts.isCallExpression(expression.parent) &&
    expression.parent.arguments.some((argument) => argument === expression)
  )
}

/** The second ordinary parameter of the framework's authenticated activation callback. */
export function activationHostConfig(
  callback: Callback | undefined,
  provenance: NativeProvenance,
): ActivationConfig | undefined {
  if (!callback?.body || (!ts.isArrowFunction(callback) && callback.asteriskToken)) return
  const [scope, config] = callback.parameters
  if (
    !scope ||
    !config ||
    scope.dotDotDotToken ||
    config.dotDotDotToken ||
    config.initializer ||
    !ts.isIdentifier(scope.name) ||
    scope.name.text === 'this' ||
    !ts.isIdentifier(config.name)
  )
    return
  const binding = provenance.symbol(config.name)
  if (binding && bindingsAreStable(callback, new Set([binding]), provenance)) {
    return { binding, body: callback.body }
  }
}

function hostField(origin: HostOrigin, field: string): HostOrigin | undefined {
  if (origin.path.length < 8) return { kind: 'host-config', path: [...origin.path, field] }
}

function step(
  authority: AsyncForkAuthority,
  kind: AsyncForkAuthority['steps'][number]['kind'],
  at: ts.Node,
): AsyncForkAuthority {
  return { root: authority.root, steps: [...authority.steps, { kind, at }] }
}

function carriesInvocation(value: Value | RecordField | undefined): boolean {
  if (value?.kind === 'record') {
    return [...value.fields.values()].some(carriesInvocation)
  }
  return (
    value?.kind === 'scope' ||
    value?.kind === 'withScope' ||
    value?.kind === 'withPublication' ||
    value?.kind === 'acquire' ||
    value?.kind === 'invocation-method' ||
    value?.kind === 'facade'
  )
}

class AnalysisLimit extends Error {}

class OwnershipSites {
  readonly #facts = new Map<string, AsyncOwnership>()
  readonly #active = new Set<Callback>()
  #fuel = 4096
  readonly #records: PlainRecordSyntax
  readonly #functions: FixedSourceFunctions
  #fileBoundary:
    | {
        readonly kind: 'detached' | 'unresolved'
        readonly at: ts.Node
        readonly promiseIntrinsic?: true
      }
    | undefined
  #fileFuel = 768

  constructor(
    readonly syntax: Syntax,
    readonly hasInvocationParameter: boolean,
  ) {
    this.#records = new PlainRecordSyntax(syntax.provenance)
    this.#functions = new FixedSourceFunctions(syntax.provenance, unwrap, () => {
      if (--this.#fuel < 0) throw new AnalysisLimit()
    })
  }

  #identifier(node: ts.Identifier, environment: Environment): Value | undefined {
    const { provenance, program } = this.syntax
    const symbol = valueSymbol(node, provenance)
    const local = symbol && (environment.get(symbol) ?? this.#capturedHostOrigin(node))
    if (local) return local
    if (this.syntax.nativeFiles && nativeFileOpen(node, provenance)) return { kind: 'node-file-open' }
    if (!nativeEsm(node)) return
    const binding = namedValueBinding(node, provenance.checker, new Set())
    const declaration = binding?.valueDeclaration
    // Only hoisted module functions enter through this fallback. Const aliases
    // still require an initialized abstract value in the current environment.
    if (
      binding &&
      declaration &&
      ts.isFunctionDeclaration(declaration) &&
      declaration.body &&
      !declaration.asteriskToken &&
      ts.isSourceFile(declaration.parent) &&
      !declaration.parent.isDeclarationFile &&
      !program.isSourceFileFromExternalLibrary(declaration.parent) &&
      this.#functions.isFixed(binding, declaration)
    ) {
      return { kind: 'closure', callback: declaration, environment: new Map() }
    }
  }

  #capturedHostOrigin(input: ts.Expression, seen = new Set<ts.Symbol>()): HostOrigin | undefined {
    const activation = this.syntax.activationConfig
    if (!activation || !within(input, activation.body) || seen.size >= 12) return
    if (--this.#fuel < 0) throw new AnalysisLimit()
    const node = unwrap(input)
    if (ts.isIdentifier(node)) {
      const symbol = valueSymbol(node, this.syntax.provenance)
      if (symbol === activation.binding) return { kind: 'host-config', path: [] }
      if (!symbol || seen.has(symbol)) return
      const declaration = symbol.valueDeclaration
      if (!declaration || !ts.isVariableDeclaration(declaration)) return
      const prior = precedingConst(declaration, node)
      if (!prior || !within(prior.scope, activation.body)) return
      seen.add(symbol)
      return this.#capturedHostOrigin(prior.initializer, seen)
    }
    const access = member(node)
    if (access) {
      const origin = this.#capturedHostOrigin(access.base, seen)
      if (origin) return hostField(origin, access.key)
    }
  }

  #field(value: Value | undefined, field: string, at: ts.Node): Value | undefined {
    if (value?.kind === 'host-config') return hostField(value, field)
    if (value?.kind === 'record') {
      const projected = value.fields.get(field)
      if (projected && projected.kind !== 'literal') return projected
    }
    if (
      value?.kind === 'scope' &&
      invocationMethods.has(field) &&
      (field !== 'self' || this.syntax.providerScope)
    ) {
      if (field === 'withScope') {
        return { kind: 'withScope', authority: step(value.authority, 'with-scope', at) }
      }
      return { kind: field === 'withPublication' || field === 'acquire' ? field : 'invocation-method' }
    }
  }

  #literalRecord(
    node: ts.ObjectLiteralExpression,
    environment: Environment,
  ): InvocationRecord | undefined {
    return this.#records.value<RecordField>(node, (input) => {
      const initializer = unwrap(input)
      if (--this.#fuel < 0) throw new AnalysisLimit()
      if (literalTruth(initializer) !== undefined) {
        return { kind: 'literal' }
      }
      let authority
      if (
        ts.isIdentifier(initializer) &&
        initializer.text !== 'eval' &&
        initializer.text !== 'arguments'
      ) {
        authority = this.#identifier(initializer, environment)
      } else if (ts.isObjectLiteralExpression(initializer)) {
        authority = this.#literalRecord(initializer, environment)
      } else {
        const access = staticMember(initializer)
        const receiver = access && unwrap(access.base)
        const base = receiver && ts.isIdentifier(receiver) && this.#identifier(receiver, environment)
        if (base && base.kind === 'scope') authority = this.#field(base, access.key, initializer)
      }
      if (
        !authority ||
        (authority.kind === 'record' && !ts.isObjectLiteralExpression(initializer)) ||
        authority.kind === 'closure' ||
        authority.kind === 'host-config' ||
        authority.kind === 'facade'
      )
        return
      return authority
    })
  }

  #value(input: ts.Expression, environment: Environment): Value | undefined {
    const node = unwrap(input)
    if (ts.isIdentifier(node)) return this.#identifier(node, environment)
    if (ts.isObjectLiteralExpression(node)) return this.#literalRecord(node, environment)
    if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) {
      return { kind: 'closure', callback: node, environment }
    }
    const access = member(node)
    if (access) {
      const local = this.#field(this.#value(access.base, environment), access.key, node)
      if (local) return local
      const callback = this.#functions.namespaceFunction(node)
      if (callback && !this.syntax.program.isSourceFileFromExternalLibrary(callback.getSourceFile())) {
        return { kind: 'closure', callback, environment: new Map() }
      }
    }
    if (ts.isCallExpression(node) && !ts.isOptionalChain(node)) {
      const called = member(node.expression)
      if (
        called &&
        (called.key === 'use' || called.key === 'self') &&
        this.#field(this.#value(called.base, environment), called.key, node.expression)?.kind ===
          'invocation-method'
      )
        return { kind: 'facade' }
    }
  }

  #observeResolution(
    node: ts.Expression,
    value: Value | undefined,
    helpers: readonly ts.CallExpression[],
  ): void {
    if (!this.syntax.onResolvedValue) return
    if (value?.kind === 'record') {
      this.syntax.onResolvedValue({ node, kind: 'record', fields: [...value.fields.keys()], helpers })
    } else if (
      value &&
      value.kind !== 'facade' &&
      value.kind !== 'host-config' &&
      value.kind !== 'node-file-open'
    ) {
      this.syntax.onResolvedValue({ node, kind: value.kind, helpers })
    } else if (literalTruth(node) !== undefined) {
      this.syntax.onResolvedValue({ node, kind: 'literal', helpers })
    }
  }

  #bind(name: ts.BindingName, value: Value | undefined, environment: Map<ts.Symbol, Value>): void {
    if (ts.isIdentifier(name)) {
      const symbol = this.syntax.provenance.symbol(name)
      if (!symbol || !value) return
      if (
        (value.kind === 'scope' || value.kind === 'withScope') &&
        value.authority.root.name !== name
      ) {
        value = { ...value, authority: step(value.authority, 'alias', name) }
      }
      environment.set(symbol, value)
    } else if (ts.isObjectBindingPattern(name)) {
      for (const part of name.elements) {
        const property = part.propertyName ?? part.name
        if (
          !part.dotDotDotToken &&
          !part.initializer &&
          (ts.isIdentifier(property) || ts.isStringLiteral(property))
        ) {
          this.#bind(part.name, this.#field(value, property.text, property), environment)
        }
      }
    }
  }

  #global(name: string, input: ts.Expression): boolean {
    const node = unwrap(input)
    if (!ts.isIdentifier(node) || node.text !== name) return false
    const symbol = this.syntax.provenance.symbol(node)
    return (
      !!symbol?.declarations?.length &&
      symbol.declarations.every(
        (declaration) =>
          this.syntax.program.isSourceFileDefaultLibrary(declaration.getSourceFile()) ||
          this.syntax.provenance.fromPackage(declaration, '@types/node'),
      )
    )
  }

  #nativeScheduler(call: ts.CallExpression): 'promise' | 'callback' | undefined {
    const callee = unwrap(call.expression)
    if (this.#global('queueMicrotask', callee) && call.arguments.length === 1) return 'callback'
    if (
      this.#global('setTimeout', callee) &&
      call.arguments.length === 2 &&
      ts.isNumericLiteral(unwrap(call.arguments[1])) &&
      Number.isFinite(Number(unwrap(call.arguments[1]).getText()))
    ) {
      return 'callback'
    }
    const operation = this.#identifyPromise(call)
    if (operation?.kind !== 'then' || call.arguments.length !== 1) return
    const receiver = unwrap(operation.receiver)
    if (
      ts.isCallExpression(receiver) &&
      receiver.arguments.length === 0 &&
      this.#identifyPromise(receiver)?.kind === 'resolve'
    )
      return 'promise'
  }

  #capture(closure: Extract<Value, { kind: 'closure' }>, caller: Environment): ts.Node | undefined {
    const environment = new Map([...caller, ...closure.environment])
    const { callback } = closure
    let depth = 0
    const scan = (node: ts.Node): ts.Node | undefined => {
      if (--this.#fuel < 0 || depth > 128) throw new AnalysisLimit()
      if (ts.isTypeNode(node)) {
        if (ts.isExpressionWithTypeArguments(node)) return scan(node.expression)
        return
      }
      if (ts.isFunctionLike(node) || ts.isClassLike(node)) return
      if (ts.isCallExpression(node)) {
        const value = this.#value(node.expression, environment)
        if (
          value?.kind === 'withScope' ||
          value?.kind === 'withPublication' ||
          value?.kind === 'acquire' ||
          value?.kind === 'invocation-method'
        )
          return node
        for (const input of node.arguments) {
          const argument = this.#value(input, environment)
          if (carriesInvocation(argument)) return input
        }
      }
      depth++
      try {
        return ts.forEachChild(node, scan)
      } finally {
        depth--
      }
    }
    return callback.body && scan(callback.body)
  }

  #closedArgument(input: ts.Expression, environment: Environment, boundaryNode: ts.Node): boolean {
    const node = unwrap(input)
    if (literalTruth(node) !== undefined || ts.isArrowFunction(node) || ts.isFunctionExpression(node)) {
      return true
    }
    if (!ts.isIdentifier(node)) return false
    const value = this.#identifier(node, environment)
    if (value) return value.kind !== 'host-config'
    const declaration = valueSymbol(node, this.syntax.provenance)?.valueDeclaration
    if (
      declaration &&
      ts.isParameter(declaration) &&
      ts.isFunctionLike(declaration.parent) &&
      'body' in declaration.parent &&
      declaration.parent.body &&
      within(node, declaration.parent.body)
    ) {
      return true
    }
    if (
      !declaration ||
      declaration.getSourceFile() !== boundaryNode.getSourceFile() ||
      !ts.isVariableDeclaration(declaration) ||
      !declaration.initializer ||
      !isConst(declaration.parent) ||
      !ts.isVariableStatement(declaration.parent.parent) ||
      ts
        .getModifiers(declaration.parent.parent)
        ?.some(({ kind }) => kind === ts.SyntaxKind.DeclareKeyword) ||
      !ts.isSourceFile(declaration.parent.parent.parent)
    ) {
      return false
    }
    // Inside a later top-level variable initializer, an earlier const in the
    // same module has initialized. A hoisted function can run before that const.
    let boundary = boundaryNode
    while (boundary.parent && !ts.isSourceFile(boundary.parent)) boundary = boundary.parent
    return ts.isVariableStatement(boundary) && declaration.parent.parent.end <= boundary.pos
  }

  #exactDeferredCall(
    call: ts.CallExpression,
    closure: Extract<Value, { kind: 'closure' }>,
    caller: Environment,
  ): boolean {
    if (ts.isOptionalChain(call)) return false
    const environment = new Map([...caller, ...closure.environment])
    const target = this.#value(call.expression, environment)
    if (target?.kind === 'withScope') {
      if (call.arguments.length !== 1) return false
      const body = unwrap(call.arguments[0])
      return ts.isArrowFunction(body) || (ts.isFunctionExpression(body) && !body.asteriskToken)
    }
    return (
      (target?.kind === 'invocation-method' ||
        target?.kind === 'withPublication' ||
        target?.kind === 'acquire') &&
      call.arguments.every((argument) => this.#closedArgument(argument, environment, closure.callback))
    )
  }

  #record(fact: AsyncOwnership): void {
    if (this.#fileBoundary && !('nativeFile' in fact) && !('fileRelease' in fact)) return
    const key = JSON.stringify([
      'fileRelease' in fact ? 'release' : 'fileHandoff' in fact ? 'handoff' : 'work',
      ...[...fact.helpers, fact.node].map((site) => [site.getSourceFile().fileName, site.pos]),
    ])
    const current = this.#facts.get(key)
    if (current?.verdict === 'refuted') return
    if (current && current.verdict !== fact.verdict && fact.verdict !== 'refuted') {
      this.#facts.set(
        key,
        'nativeFile' in fact
          ? {
              ...fact,
              verdict: 'unknown',
              nativeFile: { ...fact.nativeFile, completion: 'unresolved' },
            }
          : 'fileRelease' in fact
            ? {
                ...fact,
                verdict: 'unknown',
                fileRelease: { disposition: 'unresolved', boundary: fact.fileRelease.boundary },
              }
            : 'fileHandoff' in fact
              ? {
                  ...fact,
                  verdict: 'unknown',
                  fileHandoff: { ...fact.fileHandoff, disposition: 'unresolved', boundary: fact.node },
                }
              : { verdict: 'unknown', node: fact.node, helpers: fact.helpers },
      )
    } else this.#facts.set(key, fact)
  }

  #nativeOpenCall(input: ts.Expression, environment: Environment): ts.CallExpression | undefined {
    const call = unwrap(input)
    if (
      ts.isCallExpression(call) &&
      !ts.isOptionalChain(call) &&
      !call.arguments.some(ts.isSpreadElement) &&
      this.#value(call.expression, environment)?.kind === 'node-file-open'
    ) {
      return call
    }
  }

  #openedFile(input: ts.Expression, environment: Environment): ts.CallExpression | undefined {
    const awaited = unwrap(input)
    if (ts.isAwaitExpression(awaited)) return this.#nativeOpenCall(awaited.expression, environment)
  }

  #releaseFact(
    node: ts.CallExpression,
    helpers: readonly ts.CallExpression[],
    fileRelease: FileRelease,
    ownership: NativeFileRelease['ownership'],
  ): void {
    const disposition = fileRelease.disposition
    this.#record({
      verdict:
        disposition === 'unresolved'
          ? 'unknown'
          : disposition === 'joined-close'
            ? 'verified'
            : 'refuted',
      node,
      helpers,
      fileRelease,
      ownership,
    })
  }

  #sourceFileRelease(
    name: ts.Identifier,
    opened: ts.CallExpression,
    statements: readonly ts.Statement[],
    index: number,
    environment: Environment,
    helpers: readonly ts.CallExpression[],
    promiseIntrinsic?: true,
  ): void {
    const release = this.#fileBoundary
      ? ({ disposition: 'unresolved', boundary: this.#fileBoundary.at } as const)
      : fileReleaseAfter(
          name,
          opened,
          statements.slice(0, index),
          { statements: statements.slice(index + 1) },
          {
            provenance: this.syntax.provenance,
            records: this.#records,
            openedFile: (input) => this.#openedFile(input, environment),
            joinsWork: (call, follows) => this.#joinsFormal(call, follows, environment),
            identifyPromise: (call) => this.#identifyPromise(call),
          },
        )
    this.#releaseFact(
      opened,
      helpers,
      { ...release, ...(promiseIntrinsic && { promiseIntrinsic }) },
      'source',
    )
  }

  #fileDriver(
    call: ts.CallExpression,
    environment: Environment,
    helpers: readonly ts.CallExpression[],
  ): void {
    if (!this.syntax.nativeFiles || this.#fileBoundary) return
    const driver = directFileDriver(
      call.arguments[1],
      (input) => this.#nativeOpenCall(input, environment),
      this.syntax.provenance,
    )
    if (!driver) {
      const fileHandoff = protectedFileHandoff(call.arguments[1], {
        provenance: this.syntax.provenance,
        nativeOpen: (input) => this.#nativeOpenCall(input, environment),
        functionAt: (input) => {
          const target = this.#value(input, environment)
          return target?.kind === 'closure' ? target.callback : undefined
        },
        isAggregateError: (input) => this.#global('AggregateError', input),
      })
      if (fileHandoff) {
        this.#record({
          verdict:
            fileHandoff.disposition === 'protected-transfer'
              ? 'verified'
              : fileHandoff.disposition === 'abandoned-before-transfer'
                ? 'refuted'
                : 'unknown',
          node: call,
          helpers,
          fileHandoff,
        })
      }
      return
    }
    const { acquisition, handle, release, ownerKey } = driver
    const result = fileReleaseAfter(
      handle,
      acquisition,
      [],
      ts.isBlock(release) ? { statements: release.statements } : { returned: release },
      {
        provenance: this.syntax.provenance,
        records: this.#records,
        openedFile: (input) => this.#openedFile(input, environment),
        joinsWork: (call, follows) => this.#joinsFormal(call, follows, environment),
        identifyPromise: (call) => this.#identifyPromise(call),
      },
      ownerKey,
    )
    this.#releaseFact(acquisition, [...helpers, call], result, 'managed-driver')
  }

  #nativeFileWork(
    node: ts.CallExpression,
    consumption: Consumption,
    helpers: readonly ts.CallExpression[],
    detachedAt: ts.Node | undefined,
    use: LocalCompletion | undefined,
  ): void {
    const inherited = this.#fileBoundary
    const joined = consumption === 'awaited' || consumption === 'returned'
    const completion =
      inherited?.kind === 'unresolved'
        ? 'unresolved'
        : detachedAt || (inherited?.kind === 'detached' && joined)
          ? 'detached'
          : joined
            ? 'joined'
            : 'unresolved'
    this.#record({
      verdict: completion === 'joined' ? 'verified' : completion === 'detached' ? 'refuted' : 'unknown',
      node,
      helpers,
      nativeFile: {
        completion,
        at: inherited?.at ?? detachedAt ?? use?.at ?? node,
        ...((inherited?.promiseIntrinsic || use?.promiseIntrinsic) && { promiseIntrinsic: true }),
      },
    })
  }

  #inspectFileBoundary(
    kind: 'detached' | 'unresolved',
    at: ts.Node,
    inspect: () => void,
    promiseIntrinsic?: true,
  ): void {
    const prior = this.#fileBoundary
    const remaining = this.#fuel
    const allowance = Math.min(this.#fileFuel, remaining)
    if (allowance < 1) return
    if (!prior || kind === 'unresolved') this.#fileBoundary = { kind, at, promiseIntrinsic }
    this.#fuel = allowance
    try {
      inspect()
    } catch (error) {
      if (!(error instanceof AnalysisLimit)) throw error
    } finally {
      this.#fileFuel -= allowance - this.#fuel
      this.#fuel = remaining
      this.#fileBoundary = prior
    }
  }

  #workInitializer(
    input: ts.Expression,
    environment: Environment,
  ): { readonly task: ts.CallExpression; readonly abstractValue: LocalPromiseValue } | undefined {
    let task: ts.CallExpression | undefined
    const visit = (expression: ts.Expression, depth: number): LocalPromiseValue | undefined => {
      if (depth > 16 || --this.#fuel < 0) return
      const node = unwrap(expression)
      if (literalTruth(node) !== undefined) return 'literal'
      if (ts.isCallExpression(node) && !ts.isOptionalChain(node) && !task) {
        task = node
        const target = this.#value(node.expression, environment)
        const native =
          target?.kind === 'node-file-open' ||
          (target?.kind === 'closure' && isAsyncFunction(target.callback)) ||
          this.#nativeScheduler(node) === 'promise'
        return settlesAfter(node, native)
      }
      if (ts.isObjectLiteralExpression(node)) {
        return this.#records.value(node, (field) => visit(field, depth + 1))
      }
    }
    const abstractValue = visit(input, 0)
    if (task && abstractValue) return { task, abstractValue }
  }

  #joinsFormal(
    call: ts.CallExpression,
    isJob: (expression: ts.Expression) => boolean,
    environment: Environment,
  ): boolean {
    const target = this.#value(call.expression, environment)
    if (target?.kind !== 'closure') return false
    const join = summarizeSourceJoin(target.callback, this.#records)
    if (!join || join.kind === 'callback') return false
    const { formal } = join
    return (
      !!call.arguments[formal] &&
      isJob(call.arguments[formal]) &&
      call.arguments.every((argument) => {
        if (isJob(argument) || literalTruth(argument) !== undefined) return true
        const input = unwrap(argument)
        if (!ts.isIdentifier(input)) return false
        const symbol = valueSymbol(input, this.syntax.provenance)
        const declaration = symbol?.valueDeclaration
        return (
          !!symbol &&
          (environment.has(symbol) ||
            (!!declaration && ts.isParameter(declaration) && within(call, declaration.parent)))
        )
      })
    )
  }

  #identifyPromise(call: ts.CallExpression): NativePromiseOperation | undefined {
    if (ts.isOptionalChain(call)) return
    const access = staticMember(unwrap(call.expression))
    const declaration = this.syntax.provenance.checker.getResolvedSignature(call)?.declaration
    if (
      !access ||
      !declaration ||
      !ts.isMethodSignature(declaration) ||
      !ts.isIdentifier(declaration.name) ||
      declaration.name.text !== access.key ||
      !ts.isInterfaceDeclaration(declaration.parent) ||
      !this.syntax.program.isSourceFileDefaultLibrary(declaration.getSourceFile())
    )
      return
    if (access.key === 'then' && declaration.parent.name.text === 'Promise') {
      return { kind: 'then', receiver: access.base }
    }
    if (
      declaration.parent.name.text === 'PromiseConstructor' &&
      this.#global('Promise', access.base) &&
      (access.key === 'resolve' ||
        access.key === 'reject' ||
        access.key === 'all' ||
        access.key === 'allSettled')
    )
      return { kind: access.key }
  }

  #unresolvedFileArguments(
    call: ts.CallExpression,
    environment: Environment,
    helpers: readonly ts.CallExpression[],
  ): void {
    if (!this.syntax.nativeFiles || ts.isOptionalChain(call)) return
    this.#inspectFileBoundary('unresolved', call, () => {
      for (const argument of call.arguments) {
        if (!ts.isSpreadElement(argument)) this.#expr(argument, environment, 'opaque', helpers, false)
      }
    })
  }

  #expr(
    input: ts.Expression,
    environment: Environment,
    consumption: Consumption,
    helpers: readonly ts.CallExpression[],
    detachedExit: boolean,
    use?: LocalCompletion,
    closedFileEntry = false,
  ): void {
    if (--this.#fuel < 0) throw new AnalysisLimit()
    const node = unwrap(input)
    if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) return
    if (ts.isAwaitExpression(node) || ts.isVoidExpression(node)) {
      this.#expr(
        node.expression,
        environment,
        ts.isAwaitExpression(node) ? 'awaited' : 'discarded',
        helpers,
        detachedExit,
        use,
        closedFileEntry,
      )
      return
    }
    if (ts.isConditionalExpression(node)) {
      const known = literalTruth(node.condition)
      this.#expr(node.condition, environment, 'opaque', helpers, false, undefined, closedFileEntry)
      if (known !== false)
        this.#expr(
          node.whenTrue,
          environment,
          consumption,
          helpers,
          detachedExit && known === true,
          undefined,
          closedFileEntry && known === true,
        )
      if (known !== true)
        this.#expr(
          node.whenFalse,
          environment,
          consumption,
          helpers,
          detachedExit && known === false,
          undefined,
          closedFileEntry && known === false,
        )
      return
    }
    if (ts.isCallExpression(node)) {
      const target = this.#value(node.expression, environment)
      if (!ts.isOptionalChain(node)) this.#observeResolution(node.expression, target, helpers)
      if (target?.kind === 'node-file-open') {
        if (!ts.isOptionalChain(node) && !node.arguments.some(ts.isSpreadElement)) {
          const detachedAt =
            consumption === 'discarded' && (detachedExit || use?.kind === 'discarded')
              ? (use?.at ?? node)
              : undefined
          this.#nativeFileWork(node, consumption, helpers, detachedAt, use)
        }
        return
      }
      if (target?.kind === 'host-config') {
        const borrowed = node.arguments.filter((input) => {
          const argument = this.#value(input, environment)
          return (
            argument?.kind === 'scope' ||
            argument?.kind === 'facade' ||
            argument?.kind === 'withScope' ||
            argument?.kind === 'withPublication' ||
            argument?.kind === 'acquire' ||
            argument?.kind === 'invocation-method'
          )
        })
        this.#record({
          verdict: 'unknown',
          node,
          helpers,
          host: { configurationPath: target.path, completion: consumption, borrowed },
        })
        this.#unresolvedFileArguments(node, environment, helpers)
        return
      }
      if (ts.isOptionalChain(node)) return
      if (
        target?.kind === 'withScope' &&
        node.arguments.length === 1 &&
        !ts.isSpreadElement(node.arguments[0])
      ) {
        const argument = node.arguments[0]
        const child = this.#value(argument, environment)
        this.#observeResolution(argument, child, helpers)
        this.#record({
          verdict: 'verified',
          ownership: 'framework-child',
          node,
          helpers,
          authority: target.authority,
          ...(child?.kind === 'closure' && { child: child.callback }),
        })
      } else if (
        target?.kind === 'withPublication' &&
        node.arguments.length === 2 &&
        !node.arguments.some(ts.isSpreadElement)
      ) {
        const child = this.#value(node.arguments[1], environment)
        this.#record({
          verdict: 'verified',
          ownership: 'framework-publication',
          node,
          helpers,
          ...(child?.kind === 'closure' && { child: child.callback }),
        })
      } else if (
        target?.kind === 'acquire' &&
        node.arguments.length === 2 &&
        !node.arguments.some(ts.isSpreadElement)
      ) {
        this.#record({ verdict: 'verified', ownership: 'framework-resource', node, helpers })
        this.#fileDriver(node, environment, helpers)
      } else {
        const callback =
          this.hasInvocationParameter &&
          (!target || (target.kind === 'closure' && ts.isFunctionDeclaration(target.callback))) &&
          node.arguments.length === 1 &&
          this.#value(node.arguments[0], environment)
        if (
          callback &&
          callback.kind === 'closure' &&
          helpers.length < 12 &&
          joinsCallback(node.expression, this.syntax.program, this.syntax.provenance)
        ) {
          const captured = new Map([...environment, ...callback.environment])
          if (consumption === 'awaited' || consumption === 'returned') {
            this.#body(callback.callback, [], captured, 'returned', [...helpers, node], closedFileEntry)
          } else if (this.#capture(callback, environment)) {
            this.#record({ verdict: 'unknown', node, helpers })
          }
          return
        }
        const native = this.hasInvocationParameter ? this.#nativeScheduler(node) : undefined
        const work = native && this.#value(node.arguments[0], environment)
        if (work && work.kind === 'closure') {
          const borrow = this.#capture(work, environment)
          if (
            borrow &&
            native === 'promise' &&
            (consumption === 'awaited' || consumption === 'returned')
          ) {
            this.#record({
              verdict: 'verified',
              ownership: 'source-joined',
              node,
              helpers,
              ...(use?.promiseIntrinsic && { promiseJoinBoundary: use.at }),
            })
          } else if (
            borrow &&
            consumption === 'discarded' &&
            detachedExit &&
            !isAsyncFunction(work.callback) &&
            ts.isArrowFunction(work.callback) &&
            ts.isCallExpression(borrow) &&
            reachesBeforeOtherEvaluation(deferredEntry(work.callback), borrow) &&
            this.#exactDeferredCall(borrow, work, environment)
          ) {
            this.#record({ verdict: 'refuted', node, borrow, helpers })
          } else if (borrow) {
            this.#record({ verdict: 'unknown', node, helpers })
          }
        } else if (target?.kind === 'closure' && helpers.length < 12) {
          if (!node.arguments.some(ts.isSpreadElement)) {
            const entered =
              closedFileEntry &&
              node.arguments.every((argument) => this.#closedArgument(argument, environment, node))
            const args = node.arguments.map((argument) => {
              const value = this.#value(argument, environment)
              this.#observeResolution(argument, value, helpers)
              return value
            })
            if (
              isAsyncFunction(target.callback) &&
              consumption !== 'awaited' &&
              consumption !== 'returned'
            ) {
              if (args.some(carriesInvocation) || this.#capture(target, environment)) {
                this.#record({ verdict: 'unknown', node, helpers })
              } else if (this.syntax.nativeFiles) {
                const detached =
                  consumption === 'discarded' && (detachedExit || use?.kind === 'discarded')
                this.#inspectFileBoundary(
                  detached ? 'detached' : 'unresolved',
                  use?.at ?? node,
                  () =>
                    this.#body(
                      target.callback,
                      args,
                      target.environment,
                      'returned',
                      [...helpers, node],
                      entered,
                    ),
                  use?.promiseIntrinsic,
                )
              }
            } else {
              this.#body(
                target.callback,
                args,
                new Map([...environment, ...target.environment]),
                consumption,
                [...helpers, node],
                entered,
              )
            }
          }
        }
        if (!target) this.#unresolvedFileArguments(node, environment, helpers)
        if (
          this.hasInvocationParameter &&
          target?.kind !== 'closure' &&
          this.syntax.typedFrameworkWork(node)
        ) {
          this.#record({ verdict: 'unknown', node, helpers })
        }
      }
    }
  }

  #block(
    block: ts.Block,
    incoming: Environment,
    result: Consumption,
    helpers: readonly ts.CallExpression[],
    knownSyncExit: boolean,
    closedFileEntry = false,
  ): void {
    let environment = new Map(incoming)
    let simplePrefix = knownSyncExit
    let closedFilePrefix = closedFileEntry
    const expression = (
      input: ts.Expression,
      use: Consumption,
      detachedExit: boolean,
      local?: LocalCompletion,
    ) => {
      const inspect = () =>
        this.#expr(input, environment, use, helpers, detachedExit, local, closedFilePrefix)
      if (!closedFilePrefix && this.#fileBoundary?.kind === 'detached') {
        this.#inspectFileBoundary('unresolved', this.#fileBoundary.at, inspect)
      } else inspect()
    }
    for (const [index, statement] of block.statements.entries()) {
      if (--this.#fuel < 0) throw new AnalysisLimit()
      if (ts.isVariableStatement(statement) && isConst(statement.declarationList)) {
        for (const item of statement.declarationList.declarations) {
          if (!item.initializer) continue
          if (
            this.syntax.nativeFiles &&
            statement.declarationList.declarations.length === 1 &&
            ts.isIdentifier(item.name)
          ) {
            const opened = this.#openedFile(item.initializer, environment)
            if (opened) {
              this.#sourceFileRelease(item.name, opened, block.statements, index, environment, helpers)
            } else if (!this.#fileBoundary) {
              const pending = this.#nativeOpenCall(item.initializer, environment)
              const delivery =
                pending &&
                localResourceDelivery(
                  item,
                  block.statements.slice(index + 1),
                  this.#records,
                  (call) => {
                    const target = this.#value(call.expression, environment)
                    return target?.kind === 'closure' ? target.callback : undefined
                  },
                )
              if (pending && delivery?.kind === 'delivered') {
                const { name, parent } = delivery.binding
                const statement = parent.parent
                if (ts.isIdentifier(name) && ts.isVariableStatement(statement)) {
                  const deliveredAt = block.statements.indexOf(statement, index + 1)
                  this.#sourceFileRelease(
                    name,
                    pending,
                    block.statements,
                    deliveredAt,
                    environment,
                    helpers,
                    true,
                  )
                }
              } else if (pending && delivery && delivery.kind !== 'delivered') {
                this.#releaseFact(
                  pending,
                  helpers,
                  {
                    disposition:
                      delivery.kind === 'lost' && closedFilePrefix ? 'missing-close' : 'unresolved',
                    boundary: delivery.at,
                    ...(delivery.kind === 'lost' && closedFilePrefix && { promiseIntrinsic: true }),
                  },
                  'source',
                )
              }
            }
          }
          const initialized =
            this.syntax.nativeFiles && statement.declarationList.declarations.length === 1
              ? this.#workInitializer(item.initializer, environment)
              : undefined
          const use =
            initialized &&
            localPromiseCompletion(
              item,
              initialized.task,
              initialized.abstractValue,
              block.statements.slice(index + 1),
              this.#records,
              (call, isJob) => this.#joinsFormal(call, isJob, environment),
              (call) => this.#identifyPromise(call),
            )
          const definite = use?.kind === 'discarded' && !closedFilePrefix ? undefined : use
          expression(
            initialized?.task ?? item.initializer,
            definite?.kind === 'returned' ? result : (definite?.kind ?? 'opaque'),
            false,
            definite,
          )
          const value = this.#value(item.initializer, environment)
          const input = unwrap(item.initializer)
          if (
            !closedBindingName(item.name, value) ||
            (literalTruth(input) === undefined &&
              (!value || value.kind === 'host-config' || ts.isCallExpression(input)))
          ) {
            closedFilePrefix = false
          }
          this.#observeResolution(item.initializer, value, helpers)
          if (
            !closedBindingName(item.name, value) ||
            !value ||
            value.kind === 'host-config' ||
            ts.isCallExpression(unwrap(item.initializer))
          ) {
            simplePrefix = false
          }
          const next = new Map(environment)
          this.#bind(item.name, value, next)
          environment = next
        }
      } else if (ts.isReturnStatement(statement)) {
        if (statement.expression) expression(statement.expression, result, false)
        break
      } else if (ts.isThrowStatement(statement)) {
        expression(statement.expression, 'opaque', false)
        break
      } else if (ts.isExpressionStatement(statement)) {
        const tail = block.statements.slice(index + 1)
        const closes =
          tail.length === 0 ||
          (tail.length === 1 &&
            ts.isReturnStatement(tail[0]) &&
            (!tail[0].expression || literalTruth(tail[0].expression) !== undefined))
        expression(
          statement.expression,
          'discarded',
          simplePrefix && closes,
          this.syntax.nativeFiles && closedFilePrefix && closes
            ? { kind: 'discarded', at: tail[0] ?? statement }
            : undefined,
        )
        simplePrefix = false
        closedFilePrefix = false
      } else if (ts.isIfStatement(statement)) {
        const known = literalTruth(statement.expression)
        expression(statement.expression, 'opaque', false)
        if (known !== false && ts.isBlock(statement.thenStatement)) {
          this.#block(statement.thenStatement, environment, result, helpers, false)
        }
        if (known !== true && statement.elseStatement && ts.isBlock(statement.elseStatement)) {
          this.#block(statement.elseStatement, environment, result, helpers, false)
        }
        simplePrefix = false
        closedFilePrefix = false
      } else if (ts.isBlock(statement)) {
        this.#block(statement, environment, result, helpers, false)
        simplePrefix = false
        closedFilePrefix = false
      } else {
        simplePrefix = false
        closedFilePrefix = false
      }
    }
  }

  #unknownFrameworkSites(body: ts.ConciseBody, helpers: readonly ts.CallExpression[]): void {
    if (!this.hasInvocationParameter) return
    immediateNodes(body, (node) => {
      if (ts.isCallExpression(node) && this.syntax.typedFrameworkWork(node)) {
        this.#record({ verdict: 'unknown', node, helpers })
      }
    })
  }

  #body(
    callback: Callback,
    args: readonly (Value | undefined)[],
    initial: Environment,
    result: Consumption,
    helpers: readonly ts.CallExpression[],
    entered = helpers.length === 0,
  ): void {
    if (!callback.body || this.#active.has(callback)) return
    const arrow = ts.isArrowFunction(callback)
    const ordinary = helpers.length === 0 && inlineOrdinaryCallback(callback) ? callback : undefined
    const named =
      helpers.length > 0 && ts.isFunctionDeclaration(callback) && ts.isSourceFile(callback.parent)
    if (!arrow && !ordinary && !named) {
      if (helpers.length === 0) this.#unknownFrameworkSites(callback.body, helpers)
      return
    }
    if (
      callback.parameters.some(
        ({ name, initializer, dotDotDotToken }) =>
          initializer || dotDotDotToken || (ts.isIdentifier(name) && name.text === 'this'),
      )
    ) {
      if (ordinary) this.#unknownFrameworkSites(callback.body, helpers)
      return
    }
    const environment = new Map(initial)
    for (const [index, parameter] of callback.parameters.entries()) {
      this.#bind(parameter.name, args[index], environment)
    }
    if (!bindingsAreStable(callback, new Set(environment.keys()), this.syntax.provenance, ordinary)) {
      this.#unknownFrameworkSites(callback.body, helpers)
      return
    }
    const closedFileEntry =
      entered &&
      (arrow || !!named || !!ordinary) &&
      callback.parameters.every((parameter, index) => closedParameterEntry(parameter, args[index]))
    this.#active.add(callback)
    try {
      if (ts.isBlock(callback.body)) {
        this.#block(
          callback.body,
          environment,
          result,
          helpers,
          arrow &&
            helpers.length === 0 &&
            !isAsyncFunction(callback) &&
            callback.parameters.every((parameter, index) =>
              closedParameterEntry(parameter, args[index]),
            ),
          closedFileEntry,
        )
      } else this.#expr(callback.body, environment, result, helpers, false, undefined, closedFileEntry)
    } finally {
      this.#active.delete(callback)
    }
  }

  inspect(
    callback: Callback,
    parameter: ts.ParameterDeclaration | undefined,
  ): readonly AsyncOwnership[] {
    const args = callback.parameters.map((item): Value | undefined =>
      item === parameter ? { kind: 'scope', authority: { root: item, steps: [] } } : undefined,
    )
    try {
      this.#body(callback, args, new Map(), 'returned', [])
      return [...this.#facts.values()]
    } catch (error) {
      if (error instanceof AnalysisLimit) return []
      throw error
    }
  }
}

export function asyncOwnershipSites(
  callback: Callback,
  parameter: ts.ParameterDeclaration | undefined,
  syntax: Syntax,
): readonly AsyncOwnership[] {
  return new OwnershipSites(syntax, parameter !== undefined).inspect(callback, parameter)
}
