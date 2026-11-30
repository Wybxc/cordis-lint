import ts from 'typescript'
import { literalTruth } from './effects-reachability.js'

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
