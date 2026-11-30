import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { bindingsAreStable, immediateNodes, unwrap } from './effects-reachability.js'
import type { effectDeclarations } from './effects-source.js'
import {
  type FixedSourceFunctions,
  namedValueBinding,
  runtimeClassBase,
  staticMember,
  valueSymbol,
} from './lifecycle-value-flow.js'
import { ordinaryParameters } from './native-file-release.js'
import type { NativeProvenance } from './native-provenance.js'
import { propertyName } from './resource-driver-source.js'

type Syntax = ReturnType<typeof effectDeclarations>

export function visitTree(node: ts.Node, visit: (node: ts.Node) => void): void {
  if (ts.isTypeNode(node)) {
    const base = runtimeClassBase(node)
    if (base) visitTree(base, visit)
    return
  }
  visit(node)
  ts.forEachChild(node, (child) => visitTree(child, visit))
}

export function plainCall(call: ts.CallExpression): boolean {
  return !ts.isOptionalChain(call) && !call.arguments.some(ts.isSpreadElement)
}

export function directCall(input: ts.Expression): ts.CallExpression | undefined {
  const value = unwrap(input)
  if (ts.isCallExpression(value) && plainCall(value)) return value
}

export function dataFields(
  input: ts.Expression | undefined,
): ReadonlyMap<string, ts.Expression> | undefined {
  const record = input && unwrap(input)
  if (!record || !ts.isObjectLiteralExpression(record)) return
  const fields = new Map<string, ts.Expression>()
  for (const field of record.properties) {
    const name = propertyName(field.name)
    if (
      !ts.isPropertyAssignment(field) ||
      name === undefined ||
      name === '__proto__' ||
      fields.has(name)
    )
      return
    fields.set(name, field.initializer)
  }
  return fields
}

export function declaresService(
  component: ts.CallExpression,
  reference: ts.CallExpression,
  syntax: Syntax,
  fields: readonly string[] = ['requires', 'optional'],
): boolean {
  const metadata = dataFields(component.arguments[0])
  return fields.some((name) => {
    const value = metadata?.get(name)
    const list = value && unwrap(value)
    return (
      !!list &&
      ts.isArrayLiteralExpression(list) &&
      list.elements.some((item) => syntax.singleton(item) === reference)
    )
  })
}

function fixedHelper(
  call: ts.CallExpression,
  functions: FixedSourceFunctions,
): ts.FunctionDeclaration | undefined {
  const input = unwrap(call.expression)
  if (!ts.isIdentifier(input)) return functions.namespaceFunction(input)
  const symbol = namedValueBinding(input, functions.provenance.checker, new Set())
  const declaration = symbol?.valueDeclaration
  if (
    symbol &&
    declaration &&
    ts.isFunctionDeclaration(declaration) &&
    !!declaration.body &&
    !declaration.asteriskToken &&
    functions.isFixed(symbol, declaration)
  )
    return declaration
}

function ownMethods(record: ts.ObjectLiteralExpression): Map<string, Callback> | undefined {
  const result = new Map<string, Callback>()
  for (const property of record.properties) {
    const name = propertyName(property.name)
    if (name === undefined || name === '__proto__' || result.has(name)) return
    const value = ts.isPropertyAssignment(property) ? unwrap(property.initializer) : property
    if (!ts.isMethodDeclaration(value) && !ts.isArrowFunction(value) && !ts.isFunctionExpression(value))
      return
    if (
      !value.body ||
      ('asteriskToken' in value && value.asteriskToken) ||
      !ordinaryParameters(value.parameters)
    )
      return
    result.set(name, value)
  }
  return result
}

function ownCalledMethods(
  helper: ts.FunctionDeclaration,
  parameter: ts.ParameterDeclaration,
  methods: ReadonlyMap<string, Callback>,
  provenance: NativeProvenance,
): readonly { callback: Callback; site: ts.CallExpression }[] {
  const body = helper.body
  if (!body || !ts.isIdentifier(parameter.name) || !ordinaryParameters([parameter])) return []
  const binding = valueSymbol(parameter.name, provenance)
  if (
    !binding ||
    binding.valueDeclaration !== parameter ||
    binding.declarations?.length !== 1 ||
    !bindingsAreStable(body, new Set([binding]), provenance)
  )
    return []
  const immediate = new Set<ts.Node>()
  immediateNodes(body, (node) => immediate.add(node))
  const selected: { callback: Callback; site: ts.CallExpression }[] = []
  let escaped = false
  visitTree(body, (node) => {
    if (escaped || !ts.isIdentifier(node) || valueSymbol(node, provenance) !== binding) return
    const property = node.parent
    const member = ts.isExpression(property) && staticMember(property)
    const call = property.parent
    const method = member && member.base === node && methods.get(member.key)
    if (
      !method ||
      !ts.isCallExpression(call) ||
      call.expression !== property ||
      !plainCall(call) ||
      !immediate.has(call)
    )
      escaped = true
    else selected.push({ callback: method, site: call })
  })
  return escaped ? [] : selected
}

interface SourcePortPath {
  readonly call: ts.CallExpression
  readonly helper: ts.FunctionDeclaration
  readonly methodCall: ts.CallExpression
  readonly callback: Callback
}

/** A helper port is carried only through immediate calls on an ordinary own record. */
export function childDispatchPaths(
  body: ts.ConciseBody,
  functions: FixedSourceFunctions,
): ReadonlyMap<ts.Node, readonly SourcePortPath[]> {
  const immediate = new Set<ts.Node>()
  immediateNodes(body, (node) => immediate.add(node))
  const supported = new Map<ts.Node, SourcePortPath[]>([...immediate].map((node) => [node, []]))
  for (const node of immediate) {
    if (
      !ts.isCallExpression(node) ||
      !plainCall(node) ||
      !node.arguments.some(ts.isObjectLiteralExpression)
    )
      continue
    const helper = fixedHelper(node, functions)
    if (!helper) continue
    for (const [index, argument] of node.arguments.entries()) {
      const parameter = helper.parameters[index]
      if (!parameter || !ts.isObjectLiteralExpression(argument)) continue
      const methods = ownMethods(argument)
      if (!methods) continue
      for (const { callback, site: methodCall } of ownCalledMethods(
        helper,
        parameter,
        methods,
        functions.provenance,
      )) {
        if (!callback.body) continue
        const path = { call: node, helper, methodCall, callback }
        immediateNodes(callback.body, (site) => {
          const paths = supported.get(site)
          if (paths) paths.push(path)
          else supported.set(site, [path])
        })
      }
    }
  }
  return supported
}

/** Follow authored loading edges within the same TypeScript Program. */
export function moduleClosure(
  root: ts.SourceFile,
  checker: ts.TypeChecker,
  authored: ReadonlySet<ts.SourceFile>,
): ReadonlySet<ts.SourceFile> {
  const selected = new Set<ts.SourceFile>()
  const pending = [root]
  while (pending.length) {
    const source = pending.pop()
    if (!source || selected.has(source)) continue
    selected.add(source)
    for (const statement of source.statements) {
      const reference =
        ts.isImportDeclaration(statement) && !statement.importClause?.isTypeOnly
          ? statement.moduleSpecifier
          : ts.isExportDeclaration(statement) && !statement.isTypeOnly
            ? statement.moduleSpecifier
            : undefined
      if (!reference) continue
      const module = checker.getSymbolAtLocation(reference)
      const imported = module?.valueDeclaration
      if (imported && ts.isSourceFile(imported) && authored.has(imported)) pending.push(imported)
    }
  }
  return selected
}
