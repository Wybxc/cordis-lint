import ts from 'typescript'
import { bindingsAreStable, literalTruth, unwrap } from './effects-reachability.js'
import { literalPrimitive } from './effects-primitives.js'
import { immutableDeclaration, staticMember, valueSymbol } from './lifecycle-value-flow.js'
import {
  nativeRange,
  precedingConst,
  type NativeProvenance,
  type NativeSourceRange,
} from './native-provenance.js'

const premises = Object.freeze([
  'native-setup-and-effect-semantics',
  'selected-prefix-reached',
  'same-set-and-fresh-entry',
  'synchronous-effect-interruption',
  'entry-not-removed-by-other-work',
] as const)

export interface NativeRollbackEvidence {
  readonly kind: 'late-cleanup-enrollment'
  readonly setup: NativeSourceRange
  readonly insertion: NativeSourceRange
  readonly interruption: NativeSourceRange
  readonly effectBody: NativeSourceRange
  readonly enrollment: NativeSourceRange
  readonly deletion: NativeSourceRange
  readonly guard?: { readonly site: NativeSourceRange; readonly truth: boolean }
  readonly premises: typeof premises
}

type Callable = ts.ArrowFunction | ts.FunctionExpression
type Guard = {
  readonly identifier: ts.Identifier
  readonly binding: ts.Symbol
  readonly truth: boolean
}
type Path = { readonly binding: ts.Symbol; readonly fields: readonly string[] }
type Update = { readonly call: ts.CallExpression; readonly storage: Path; readonly entry: ts.Symbol }
type Effect = { readonly site: ts.CallExpression; readonly body: Callable }

function callOf(input: ts.Node): ts.CallExpression | undefined {
  const expression = ts.isExpressionStatement(input)
    ? unwrap(input.expression)
    : ts.isExpression(input) && unwrap(input)
  if (expression && ts.isCallExpression(expression) && !ts.isOptionalChain(expression)) {
    return expression
  }
}

function simpleFunction(input: ts.Expression): Callable | undefined {
  const fn = unwrap(input)
  if (
    (ts.isArrowFunction(fn) || ts.isFunctionExpression(fn)) &&
    !fn.asteriskToken &&
    fn.parameters.length === 0 &&
    !ts.getModifiers(fn)?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword)
  )
    return fn
}

function returned(fn: Callable): ts.Expression | undefined {
  if (!ts.isBlock(fn.body)) return fn.body
  const [statement] = fn.body.statements
  if (fn.body.statements.length === 1 && statement && ts.isReturnStatement(statement))
    return statement.expression
}

function blockEntry(node: ts.Statement): ts.Statement | undefined {
  if (!ts.isBlock(node)) return node
  return node.statements.length === 1 ? node.statements[0] : undefined
}

function guardOf(input: ts.Expression, provenance: NativeProvenance): Guard | undefined {
  let expression = unwrap(input)
  let truth = true
  while (
    ts.isPrefixUnaryExpression(expression) &&
    expression.operator === ts.SyntaxKind.ExclamationToken
  ) {
    truth = !truth
    expression = unwrap(expression.operand)
  }
  if (!ts.isIdentifier(expression)) return
  const binding = valueSymbol(expression, provenance)
  const declaration = binding?.valueDeclaration
  if (!binding || binding.declarations?.length !== 1 || !declaration) return
  if (immutableDeclaration(declaration) && precedingConst(declaration, expression))
    return { identifier: expression, binding, truth }
  if (
    ts.isParameter(declaration) &&
    ts.isIdentifier(declaration.name) &&
    bindingsAreStable(declaration.parent, new Set([binding]), provenance)
  )
    return { identifier: expression, binding, truth }
}

function chosen(input: ts.Expression, guard: Guard | undefined, provenance: NativeProvenance) {
  const known = literalTruth(input)
  if (known !== undefined) return known
  const condition = guardOf(input, provenance)
  if (!condition) return
  const declaration = condition.binding.valueDeclaration
  const initializer = declaration && immutableDeclaration(declaration) && declaration.initializer
  const value = initializer ? literalTruth(initializer) : undefined
  if (value !== undefined) return value === condition.truth
  if (guard && condition.binding === guard.binding) return condition.truth === guard.truth
}

/** A successful read of an already initialized const retains its primitive value shape. */
function primitiveValue(input: ts.Expression, provenance: NativeProvenance, depth = 0): boolean {
  if (depth > 32) return false
  const node = unwrap(input)
  if (literalPrimitive(node)) return true
  if (ts.isIdentifier(node)) {
    const declaration = valueSymbol(node, provenance)?.valueDeclaration
    const origin = declaration && immutableDeclaration(declaration) && precedingConst(declaration, node)
    return !!origin && primitiveValue(origin.initializer, provenance, depth + 1)
  }
  if (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) {
    return (
      node.operator === ts.SyntaxKind.ExclamationToken ||
      node.operator === ts.SyntaxKind.PlusPlusToken ||
      node.operator === ts.SyntaxKind.MinusMinusToken
    )
  }
  return (
    ts.isBinaryExpression(node) &&
    node.operatorToken.kind === ts.SyntaxKind.PlusToken &&
    primitiveValue(node.left, provenance, depth + 1) &&
    primitiveValue(node.right, provenance, depth + 1)
  )
}

/** Prefix initializers in the supported profile cannot call setup or the host. */
function localValue(
  input: ts.Expression,
  guard: Guard | undefined,
  provenance: NativeProvenance,
  depth = 0,
): boolean {
  if (depth > 64) return false
  const node = unwrap(input)
  if (
    ts.isIdentifier(node) ||
    literalPrimitive(node) ||
    ts.isArrowFunction(node) ||
    ts.isFunctionExpression(node)
  )
    return true
  if (ts.isConditionalExpression(node)) {
    if (!localValue(node.condition, guard, provenance, depth + 1)) return false
    const outcome = chosen(node.condition, guard, provenance)
    return (
      (outcome === false || localValue(node.whenTrue, guard, provenance, depth + 1)) &&
      (outcome === true || localValue(node.whenFalse, guard, provenance, depth + 1))
    )
  }
  if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken)
    return localValue(node.operand, guard, provenance, depth + 1)
  if (ts.isBinaryExpression(node)) {
    const operator = node.operatorToken.kind
    return (
      (operator === ts.SyntaxKind.EqualsEqualsEqualsToken ||
        operator === ts.SyntaxKind.ExclamationEqualsEqualsToken ||
        (operator === ts.SyntaxKind.PlusToken &&
          primitiveValue(node.left, provenance) &&
          primitiveValue(node.right, provenance))) &&
      localValue(node.left, guard, provenance, depth + 1) &&
      localValue(node.right, guard, provenance, depth + 1)
    )
  }
  return false
}

function storagePath(input: ts.Expression, provenance: NativeProvenance): Path | undefined {
  let value = unwrap(input)
  const fields: string[] = []
  for (let member = staticMember(value); member && fields.length < 8; member = staticMember(value)) {
    fields.unshift(member.key)
    value = unwrap(member.base)
  }
  if (!ts.isIdentifier(value)) return
  const binding = valueSymbol(value, provenance)
  if (
    binding?.valueDeclaration &&
    immutableDeclaration(binding.valueDeclaration) &&
    precedingConst(binding.valueDeclaration, value)
  )
    return { binding, fields }
}

function update(
  input: ts.Node,
  method: 'add' | 'delete',
  provenance: NativeProvenance,
): Update | undefined {
  const call = callOf(input)
  if (!call || call.arguments.length !== 1) return
  const access = staticMember(unwrap(call.expression))
  const argument = unwrap(call.arguments[0])
  if (access?.key !== method || !ts.isIdentifier(argument)) return
  const storage = storagePath(access.base, provenance)
  const entry = valueSymbol(argument, provenance)
  const declaration = entry?.valueDeclaration
  if (!storage || !entry || !declaration || !immutableDeclaration(declaration)) return
  const origin = precedingConst(declaration, argument)
  const initializer = origin && unwrap(origin.initializer)
  if (
    initializer &&
    ts.isObjectLiteralExpression(initializer) &&
    initializer.properties.every(
      (property) =>
        ts.isPropertyAssignment(property) &&
        (ts.isIdentifier(property.name) || ts.isStringLiteral(property.name)) &&
        property.name.text !== '__proto__' &&
        localValue(property.initializer, undefined, provenance),
    )
  )
    return { call, storage, entry }
}

function cleanup(effect: Effect, provenance: NativeProvenance): Update | undefined {
  const input = returned(effect.body)
  if (!input) return
  let action = unwrap(input)
  if (ts.isIdentifier(action)) {
    const declaration = valueSymbol(action, provenance)?.valueDeclaration
    const origin =
      declaration && immutableDeclaration(declaration) && precedingConst(declaration, action)
    if (!origin) return
    action = origin.initializer
  }
  const release = simpleFunction(action)
  if (!release) return
  let entry: ts.Node | undefined = release.body
  if (ts.isBlock(release.body)) {
    entry = release.body.statements[0]
    if (entry && ts.isIfStatement(entry)) {
      let condition = unwrap(entry.expression)
      while (
        ts.isBinaryExpression(condition) &&
        condition.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken
      )
        condition = unwrap(condition.left)
      entry = condition
    }
  }
  return entry && update(entry, 'delete', provenance)
}

function sameUpdate(left: Update, right: Update): boolean {
  return (
    left.entry === right.entry &&
    left.storage.binding === right.storage.binding &&
    left.storage.fields.length === right.storage.fields.length &&
    left.storage.fields.every((key, index) => key === right.storage.fields[index])
  )
}

export function nativeRollbackCandidates(
  body: ts.Block,
  context: ts.Symbol,
  provenance: NativeProvenance,
): readonly NativeRollbackEvidence[] {
  if (
    body.statements.length > 64 ||
    context.declarations?.length !== 1 ||
    !bindingsAreStable(body, new Set([context]), provenance)
  )
    return []

  const source = body.getSourceFile()
  const at = (node: ts.Node) => Object.freeze(nativeRange(source, node))
  const evidence: NativeRollbackEvidence[] = []
  function effectOf(statement: ts.Statement): Effect | undefined {
    const call = callOf(statement)
    if (!call || call.arguments.length !== 1) return
    const access = staticMember(unwrap(call.expression))
    const receiver = access && unwrap(access.base)
    if (
      access?.key !== 'effect' ||
      !receiver ||
      !ts.isIdentifier(receiver) ||
      valueSymbol(receiver, provenance) !== context
    )
      return
    const callback = simpleFunction(call.arguments[0])
    if (callback) return { site: call, body: callback }
  }

  for (const [end, statement] of body.statements.entries()) {
    let arms: readonly (readonly [ts.Statement | undefined, Guard | undefined])[] = [
      [statement, undefined],
    ]
    if (ts.isIfStatement(statement)) {
      const known = chosen(statement.expression, undefined, provenance)
      if (known !== undefined) {
        arms = [[known ? statement.thenStatement : statement.elseStatement, undefined]]
      } else {
        const condition = guardOf(statement.expression, provenance)
        if (!condition) continue
        arms = [
          [statement.thenStatement, condition],
          [statement.elseStatement, { ...condition, truth: !condition.truth }],
        ]
      }
    }
    for (const [arm, guard] of arms) {
      const target = arm && blockEntry(arm)
      const enrollment = target && effectOf(target)
      const deletion = enrollment && cleanup(enrollment, provenance)
      if (!enrollment || !deletion) continue

      for (let start = end - 1; start >= 0; start--) {
        const insertion = update(body.statements[start], 'add', provenance)
        if (!insertion || !sameUpdate(insertion, deletion)) continue
        const previouslyEnrolled = body.statements.slice(0, start).some((statement) => {
          let arm: ts.Statement | undefined = statement
          if (ts.isIfStatement(statement)) {
            const outcome = chosen(statement.expression, guard, provenance)
            if (outcome === undefined) return false
            arm = outcome ? statement.thenStatement : statement.elseStatement
          }
          const step = arm && blockEntry(arm)
          const prior = step && effectOf(step)
          const undo = prior && cleanup(prior, provenance)
          return !!undo && sameUpdate(insertion, undo)
        })
        if (previouslyEnrolled) break
        let interruption: Effect | undefined
        let effectBody: ts.Node | undefined
        let unresolved = false
        for (let index = start + 1; index < end; index++) {
          let step: ts.Statement | undefined = body.statements[index]
          if (ts.isIfStatement(step)) {
            const outcome = chosen(step.expression, guard, provenance)
            if (outcome === undefined) {
              unresolved = true
              break
            }
            step = outcome ? step.thenStatement : step.elseStatement
            if (!step) continue
          }
          step = blockEntry(step)
          if (!step) {
            unresolved = true
            break
          }
          if (ts.isEmptyStatement(step)) continue
          if (
            ts.isVariableStatement(step) &&
            (step.declarationList.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const &&
            step.declarationList.declarations.every(
              ({ name, initializer }) =>
                ts.isIdentifier(name) && !!initializer && localValue(initializer, guard, provenance),
            )
          )
            continue
          const effect = effectOf(step)
          const result = effect && returned(effect.body)
          const hostCall = result && callOf(result)
          if (!effect || !hostCall || interruption) {
            unresolved = true
            break
          }
          interruption = effect
          effectBody = hostCall
        }
        if (!unresolved && interruption && effectBody) {
          evidence.push(
            Object.freeze({
              kind: 'late-cleanup-enrollment',
              setup: at(body),
              insertion: at(insertion.call),
              interruption: at(interruption.site),
              effectBody: at(effectBody),
              enrollment: at(enrollment.site),
              deletion: at(deletion.call),
              ...(guard && {
                guard: Object.freeze({ site: at(guard.identifier), truth: guard.truth }),
              }),
              premises,
            }),
          )
        }
        // The nearest exact insertion determines this cleanup's source prefix.
        break
      }
    }
  }
  return Object.freeze(evidence)
}
