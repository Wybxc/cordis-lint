import ts from 'typescript'
import { literalTruth } from './effects-reachability.js'

export type CompletionKind = 'continue' | 'return' | 'throw'

type Completion = { readonly exit: CompletionKind }

export function advanceNormal<Path extends Completion>(
  paths: readonly Path[],
  step: (path: Path) => readonly Path[],
): Path[] {
  return paths.flatMap((path) => (path.exit === 'continue' ? step(path) : [path]))
}

export function throughFinally<Path extends Completion & { readonly state: unknown }>(
  incoming: readonly Path[],
  run: (state: Path['state']) => readonly Path[],
): Path[] {
  return incoming.flatMap((pending) =>
    run(pending.state).map((finalizer) =>
      finalizer.exit === 'continue' ? { ...pending, state: finalizer.state } : finalizer,
    ),
  )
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
  let remaining = 64

  const inspect = (statement: ts.Statement): CompletionKind | undefined => {
    if (--remaining < 0) return
    if (ts.isBlock(statement)) {
      for (const child of statement.statements) {
        const completion = inspect(child)
        if (completion !== 'continue') return completion
      }
      return 'continue'
    }
    if (ts.isEmptyStatement(statement)) return 'continue'
    if (ts.isIfStatement(statement)) {
      const known = literalTruth(statement.expression)
      if (known === undefined) return
      const selected = known ? statement.thenStatement : statement.elseStatement
      return selected ? inspect(selected) : 'continue'
    }
    if (ts.isReturnStatement(statement)) {
      return !statement.expression || evaluates(statement.expression) ? 'return' : undefined
    }
    if (ts.isThrowStatement(statement)) {
      return evaluates(statement.expression) ? 'throw' : undefined
    }
  }

  return inspect(statement)
}
