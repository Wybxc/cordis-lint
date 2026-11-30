import ts from 'typescript'
import type { Callback } from './effects-fragment.js'
import { immediateNodes, literalTruth } from './effects-reachability.js'

export type CompletionKind = 'continue' | 'return' | 'throw'

type Completion = { readonly exit: CompletionKind }

export function isAsyncFunction(node: ts.FunctionLikeDeclaration): boolean {
  return !!ts.getModifiers(node)?.some(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword)
}

export function advanceNormal<Path extends Completion>(
  paths: readonly Path[],
  step: (path: Path) => readonly Path[],
): Path[] {
  return paths.flatMap((path) => (path.exit === 'continue' ? step(path) : [path]))
}

export function completeProtected<Path extends Completion & { readonly state: unknown }>(
  incoming: readonly Path[],
  handlers: {
    readonly catch?: (thrown: Path) => readonly Path[]
    readonly finally?: (state: Path['state']) => readonly Path[]
  },
): Path[] {
  const { catch: recover, finally: finalize } = handlers
  const pending = incoming.flatMap((path) =>
    path.exit === 'throw' && recover ? recover(path) : [path],
  )
  if (!finalize) return pending
  return pending.flatMap((path) =>
    finalize(path.state).map((finalizer) =>
      finalizer.exit === 'continue' ? { ...path, state: finalizer.state } : finalizer,
    ),
  )
}

/** Undefined means no binding, while null marks unsupported destructuring. */
export function simpleCatchBinding(clause: ts.CatchClause): ts.Identifier | null | undefined {
  const binding = clause.variableDeclaration?.name
  return !binding || ts.isIdentifier(binding) ? binding : null
}

/**
 * Certify the completion of a finite source prefix. The caller must establish
 * that each admitted expression finishes normally, without escaping its tracked
 * effects. A missing result supplies no path or termination evidence.
 */
export function finiteCompletion(
  statement: ts.Statement,
  evaluates: (expression: ts.Expression) => boolean,
): CompletionKind | undefined {
  return finiteEvaluator(evaluates).statement(statement)?.exit
}

/** A particular throw is reachable along a closed finite path. */
export function finiteThrow(
  statement: ts.Statement | undefined,
  evaluates: (expression: ts.Expression) => boolean,
): ts.ThrowStatement | undefined {
  const outcome = statement && finiteEvaluator(evaluates).statement(statement)
  if (outcome?.exit === 'throw') return outcome.at
}

export function preservesPendingReturn(
  finalizer: ts.Block | undefined,
  evaluates: (expression: ts.Expression) => boolean,
): boolean {
  return !finalizer || finiteCompletion(finalizer, evaluates) === 'continue'
}

/** Check entry to the finalizer, including any selected catch handler. */
export function finiteProtectedCompletion(
  statement: ts.TryStatement,
  evaluates: (expression: ts.Expression) => boolean,
): CompletionKind | undefined {
  return finiteEvaluator(evaluates).protectedBody(statement, false)?.exit
}

function finiteEvaluator(evaluates: (expression: ts.Expression) => boolean) {
  let remaining = 64
  type Result = { readonly state: undefined } & (
    | { readonly exit: 'continue' | 'return'; readonly at: ts.Statement }
    | { readonly exit: 'throw'; readonly at: ts.ThrowStatement }
  )
  const path = (result: Result | undefined): Result[] => (result ? [result] : [])

  function protectedBody(statement: ts.TryStatement, includeFinalizer: boolean) {
    const body = inspect(statement.tryBlock)
    if (body === undefined) return
    const { catchClause, finallyBlock } = statement
    return completeProtected(path(body), {
      ...(catchClause && {
        catch: () =>
          path(simpleCatchBinding(catchClause) !== null ? inspect(catchClause.block) : undefined),
      }),
      ...(includeFinalizer && finallyBlock && { finally: () => path(inspect(finallyBlock)) }),
    })[0]
  }

  function inspect(statement: ts.Statement): Result | undefined {
    if (--remaining < 0) return
    const normal: Result = { exit: 'continue', at: statement, state: undefined }
    if (ts.isBlock(statement)) {
      for (const child of statement.statements) {
        const completion = inspect(child)
        if (completion?.exit !== 'continue') return completion
      }
      return normal
    }
    if (ts.isEmptyStatement(statement)) return normal
    if (ts.isExpressionStatement(statement)) {
      return evaluates(statement.expression) ? normal : undefined
    }
    if (ts.isIfStatement(statement)) {
      const known = literalTruth(statement.expression)
      if (known === undefined) return
      const selected = known ? statement.thenStatement : statement.elseStatement
      return selected ? inspect(selected) : normal
    }
    if (ts.isReturnStatement(statement)) {
      if (!statement.expression || evaluates(statement.expression))
        return { exit: 'return', at: statement, state: undefined }
      return
    }
    if (ts.isThrowStatement(statement)) {
      if (evaluates(statement.expression)) return { exit: 'throw', at: statement, state: undefined }
      return
    }
    if (ts.isTryStatement(statement)) return protectedBody(statement, true)
  }

  return { statement: inspect, protectedBody }
}

type Exit =
  | { readonly exit: 'continue' | 'throw'; readonly state: undefined }
  | { readonly exit: 'return'; readonly state: undefined; readonly value?: ts.Expression }

const normal: Exit = { exit: 'continue', state: undefined }
const thrown: Exit = { exit: 'throw', state: undefined }

function uniqueExits(paths: readonly Exit[]): Exit[] {
  const unique = new Map<'continue' | 'throw' | ts.Expression | undefined, Exit>()
  for (const path of paths) unique.set(path.exit === 'return' ? path.value : path.exit, path)
  return [...unique.values()]
}

/** An upper bound on successful exits. An opaque operation in the protected
 * body may select the catch, even if its normal path reaches a return. */
export function singleSuccessfulReturn(callback: Callback, tick: () => void, unsupported: () => never) {
  const { body } = callback
  if (!body || ('asteriskToken' in callback && callback.asteriskToken)) return
  if (!ts.isBlock(body)) return body

  function exits(statement: ts.Statement, depth = 0): Exit[] {
    tick()
    if (depth > 128) unsupported()
    if (ts.isBlock(statement)) {
      let paths: Exit[] = [normal]
      for (const child of statement.statements) {
        if (!paths.some(({ exit }) => exit === 'continue')) break
        paths = uniqueExits(advanceNormal(paths, () => exits(child, depth + 1)))
      }
      return paths
    }
    if (ts.isReturnStatement(statement)) {
      return [
        {
          exit: 'return',
          state: undefined,
          ...(statement.expression && { value: statement.expression }),
        },
      ]
    }
    if (ts.isThrowStatement(statement)) return [thrown]
    if (ts.isIfStatement(statement)) {
      return uniqueExits([
        ...exits(statement.thenStatement, depth + 1),
        ...(statement.elseStatement ? exits(statement.elseStatement, depth + 1) : [normal]),
      ])
    }
    if (ts.isTryStatement(statement)) {
      const { tryBlock, catchClause, finallyBlock } = statement
      if (catchClause && simpleCatchBinding(catchClause) === null) unsupported()
      const recovered = catchClause && exits(catchClause.block, depth + 1)
      const finalized = finallyBlock && exits(finallyBlock, depth + 1)
      // Use the shared protected-completion rules to compute saved exits.
      const pending = exits(tryBlock, depth + 1)
      if (recovered && !pending.some(({ exit }) => exit === 'throw')) pending.push(thrown)
      return uniqueExits(
        completeProtected(pending, {
          ...(recovered && { catch: () => recovered }),
          ...(finalized && {
            finally: () => {
              // Charge each propagated exit before constructing the result paths.
              for (let i = 0; i < finalized.length; i++) tick()
              return finalized
            },
          }),
        }),
      )
    }
    // Setup can do arbitrary work. Refuse hidden function exits in statement
    // forms this slice does not model.
    immediateNodes(statement, (node) => {
      tick()
      if (ts.isReturnStatement(node) || ts.isWithStatement(node)) unsupported()
    })
    return [normal]
  }

  const possible = exits(body).filter((path) => path.exit !== 'throw')
  const [first] = possible
  if (
    first?.exit === 'return' &&
    first.value &&
    possible.every((path) => path.exit === 'return' && path.value === first.value)
  )
    return first.value
}
