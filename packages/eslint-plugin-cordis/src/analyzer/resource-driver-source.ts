import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { bindingsAreStable, unwrap } from './effects-reachability.js'
import { immutableDeclaration, valueSymbol } from './lifecycle-value-flow.js'
import { ordinaryParameters } from './native-file-release.js'
import { precedingConst, type NativeProvenance } from './native-provenance.js'

export function propertyName(name: ts.PropertyName | undefined): string | undefined {
  if (name && (ts.isIdentifier(name) || ts.isStringLiteralLike(name))) return name.text
}

export function blockIn(node: ts.Node, body: ts.Block): boolean {
  for (let current: ts.Node | undefined = node; current; current = current.parent) {
    if (current === body) return true
    if (ts.isFunctionLike(current) || ts.isClassLike(current)) return false
  }
  return false
}

function ownedCallable(
  input: ts.Expression,
  region: ts.Block,
  provenance: NativeProvenance,
): Callback | undefined {
  const value = unwrap(input)
  if (ts.isArrowFunction(value) || ts.isFunctionExpression(value)) return value
  if (!ts.isIdentifier(value)) return
  const binding = valueSymbol(value, provenance)
  const declaration = binding?.valueDeclaration
  if (
    !binding ||
    binding.declarations?.length !== 1 ||
    !declaration ||
    !bindingsAreStable(region, new Set([binding]), provenance)
  )
    return
  if (ts.isFunctionDeclaration(declaration) && declaration.parent === region && declaration.body) {
    return declaration
  }
  if (!immutableDeclaration(declaration) || !blockIn(declaration, region)) return
  const defined = precedingConst(declaration, value)?.initializer
  const callable = defined && unwrap(defined)
  if (callable && (ts.isArrowFunction(callable) || ts.isFunctionExpression(callable))) return callable
}

export function ownDriver(
  input: ts.Expression,
  activation: ts.Block | undefined,
  startup: ts.Block | undefined,
  provenance: NativeProvenance,
): { readonly acquire: Callback; readonly release: Callback } | undefined {
  const object = unwrap(input)
  if (!ts.isObjectLiteralExpression(object) || object.properties.length !== 2) return
  const pair = new Map<string, Callback>()
  for (const member of object.properties) {
    const name = propertyName(member.name)
    if ((name !== 'acquire' && name !== 'release') || pair.has(name)) return
    const expression = ts.isPropertyAssignment(member)
      ? member.initializer
      : ts.isShorthandPropertyAssignment(member) && !member.objectAssignmentInitializer
        ? member.name
        : undefined
    const callback = ts.isMethodDeclaration(member)
      ? member
      : expression &&
        ((startup && ownedCallable(expression, startup, provenance)) ??
          (activation && ownedCallable(expression, activation, provenance)))
    if (
      !callback?.body ||
      ('asteriskToken' in callback && callback.asteriskToken) ||
      (name === 'acquire' &&
        (callback.parameters.length > 1 || !ordinaryParameters(callback.parameters))) ||
      (name === 'release' &&
        (callback.parameters.length !== 1 ||
          callback.parameters[0].dotDotDotToken ||
          callback.parameters[0].initializer ||
          callback.parameters[0].name.getText() === 'this'))
    )
      return
    pair.set(name, callback)
  }
  const acquire = pair.get('acquire')
  const release = pair.get('release')
  if (acquire && release && acquire !== release) return { acquire, release }
}

export function sameRelease(
  candidate: ts.Expression,
  release: Callback,
  provenance: NativeProvenance,
): boolean {
  const value = unwrap(candidate)
  if (!ts.isIdentifier(value)) return false
  const binding = valueSymbol(value, provenance)
  const declaration = binding?.valueDeclaration
  return (
    declaration === release ||
    (immutableDeclaration(declaration) &&
      !!declaration.initializer &&
      unwrap(declaration.initializer) === release)
  )
}
