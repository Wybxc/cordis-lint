import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { bindingsAreStable } from './effects-reachability.js'
import {
  FixedSourceFunctions,
  immutableDeclaration,
  namedValueBinding,
  nativeEsm,
  runtimeClassBase,
  valueSymbol,
} from './lifecycle-value-flow.js'
import {
  type NativeProvenance,
  precedingConst,
  unwrapNativeExpression as unwrap,
} from './native-provenance.js'
import { isAsyncFunction, singleSuccessfulReturn } from './structured-control.js'

function within(node: ts.Node, parent: ts.Node): boolean {
  for (let current: ts.Node | undefined = node; current; current = current.parent) {
    if (current === parent) return true
  }
  return false
}

function returnedCall(input: ts.Expression): ts.CallExpression | undefined {
  const value = unwrap(input)
  const result = ts.isAwaitExpression(value) ? unwrap(value.expression) : value
  if (
    ts.isCallExpression(result) &&
    !ts.isOptionalChain(result) &&
    !result.arguments.some(ts.isSpreadElement)
  )
    return result
}

function acquisitionCall(
  acquire: Callback,
  returned: ts.Expression,
  provenance: NativeProvenance,
  tick: () => void,
) {
  const direct = returnedCall(returned)
  if (direct) return direct

  const expression = unwrap(returned)
  if (!ts.isIdentifier(expression)) return
  const symbol = valueSymbol(expression, provenance)
  const declaration = symbol?.valueDeclaration
  if (
    !symbol ||
    symbol.declarations?.length !== 1 ||
    !immutableDeclaration(declaration) ||
    !ts.isIdentifier(declaration.name) ||
    !within(declaration, acquire)
  )
    return
  const initialized = precedingConst(declaration, expression)
  if (!initialized) return
  const binding = declaration.name

  function isolated(node: ts.Node, depth: number): boolean {
    tick()
    if (depth > 128 || ts.isWithStatement(node)) return false
    if (ts.isTypeNode(node)) {
      const base = runtimeClassBase(node)
      return !base || isolated(base, depth + 1)
    }
    if (
      ts.isIdentifier(node) &&
      (node.text === 'eval' ||
        (valueSymbol(node, provenance) === symbol && node !== expression && node !== binding))
    ) {
      return false
    }
    return !ts.forEachChild(node, (child) => (!isolated(child, depth + 1) ? true : undefined))
  }
  if (isolated(acquire, 0)) return returnedCall(initialized.initializer)
}

function authoredFactory(input: ts.Expression, functions: FixedSourceFunctions): Callback | undefined {
  const value = unwrap(input)
  if (!ts.isIdentifier(value)) return functions.namespaceFunction(value)
  const symbol = namedValueBinding(value, functions.provenance.checker, new Set())
  const declaration = symbol?.valueDeclaration
  if (
    !symbol ||
    !declaration ||
    symbol.declarations?.length !== 1 ||
    declaration.getSourceFile().isDeclarationFile ||
    !nativeEsm(declaration)
  )
    return
  if (
    ts.isFunctionDeclaration(declaration) &&
    declaration.body &&
    functions.isFixed(symbol, declaration)
  ) {
    return declaration
  }
  if (immutableDeclaration(declaration) && declaration.initializer) {
    const expression = unwrap(declaration.initializer)
    if (ts.isArrowFunction(expression) || ts.isFunctionExpression(expression)) return expression
  }
}

function localShorthand(
  member: ts.ShorthandPropertyAssignment,
  factory: Callback,
  provenance: NativeProvenance,
): Callback | undefined {
  const symbol = valueSymbol(member.name, provenance)
  const declaration = symbol?.valueDeclaration
  if (
    !symbol ||
    !declaration ||
    symbol.declarations?.length !== 1 ||
    !within(declaration, factory) ||
    !bindingsAreStable(factory, new Set([symbol]), provenance)
  )
    return
  if (ts.isFunctionDeclaration(declaration)) return declaration
  if (immutableDeclaration(declaration) && declaration.initializer) {
    const value = unwrap(declaration.initializer)
    if (ts.isArrowFunction(value) || ts.isFunctionExpression(value)) return value
  }
}

function ownMethod(
  returned: ts.Expression,
  key: string,
  factory: Callback,
  provenance: NativeProvenance,
): Callback | undefined {
  const object = unwrap(returned)
  if (!ts.isObjectLiteralExpression(object) || object.properties.length > 32) return
  const keys = new Set<string>()
  let selected: Callback | undefined
  for (const member of object.properties) {
    if (!member.name || !(ts.isIdentifier(member.name) || ts.isStringLiteral(member.name))) return
    const name = member.name.text
    if (name === 'then' || name === '__proto__' || keys.has(name)) return
    keys.add(name)
    if (ts.isMethodDeclaration(member)) {
      if (name === key) selected = member
    } else if (ts.isPropertyAssignment(member)) {
      const value = unwrap(member.initializer)
      if (name === key && (ts.isArrowFunction(value) || ts.isFunctionExpression(value)))
        selected = value
    } else if (ts.isShorthandPropertyAssignment(member) && !member.objectAssignmentInitializer) {
      if (name === key) selected = localShorthand(member, factory, provenance)
    } else return
  }
  if (
    selected?.body &&
    !('asteriskToken' in selected && selected.asteriskToken) &&
    isAsyncFunction(selected)
  )
    return selected
}

/** Recover the authored own operation on the exact lease returned by a driver.
 * Successful exits are considered separately from acquisition or release failure. */
export function exactAcquiredMethod(
  acquire: Callback,
  key: string,
  provenance: NativeProvenance,
): { readonly factory: Callback; readonly operation: Callback } | undefined {
  let remaining = 32768
  const refused = Symbol()
  const unsupported = (): never => {
    throw refused
  }
  const tick = () => {
    if (--remaining < 0) unsupported()
  }
  try {
    const returned = singleSuccessfulReturn(acquire, tick, unsupported)
    const call = returned && acquisitionCall(acquire, returned, provenance, tick)
    if (!call) return
    const factory = authoredFactory(call.expression, new FixedSourceFunctions(provenance, unwrap, tick))
    if (!factory) return
    const lease = singleSuccessfulReturn(factory, tick, unsupported)
    const operation = lease && ownMethod(lease, key, factory, provenance)
    if (operation) return { factory, operation }
  } catch (cause) {
    if (cause !== refused) throw cause
  }
}
