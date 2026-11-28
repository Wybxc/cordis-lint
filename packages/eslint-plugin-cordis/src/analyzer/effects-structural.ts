import type ts from 'typescript'

export interface StructuralStep {
  readonly op: 'provide' | 'provideAsync' | 'spawn'
  readonly identity: ts.CallExpression
  readonly site: ts.Node
}

export type StructuralWord =
  | { readonly kind: 'word'; readonly steps: readonly StructuralStep[] }
  | { readonly kind: 'unknown'; readonly node: ts.Node; readonly reason: string }

export interface StructuralFlow {
  readonly continuing?: StructuralWord
  readonly returning?: StructuralWord
}

export const emptyWord: StructuralWord = { kind: 'word', steps: [] }

export function unknownWord(node: ts.Node, reason: string): StructuralWord {
  return { kind: 'unknown', node, reason }
}

/** Undefined is an absent exit, distinct from a reachable empty word. */
export function appendWord(
  prefix: StructuralWord | undefined,
  suffix: StructuralWord | undefined,
): StructuralWord | undefined {
  if (!prefix || !suffix) return
  if (prefix.kind === 'unknown') return prefix
  if (suffix.kind === 'unknown') return suffix
  if (!prefix.steps.length) return suffix
  if (!suffix.steps.length) return prefix
  return { kind: 'word', steps: [...prefix.steps, ...suffix.steps] }
}

export function joinWord(
  left: StructuralWord | undefined,
  right: StructuralWord | undefined,
  site: ts.Node,
): StructuralWord | undefined {
  if (!left || !right) return left ?? right
  if (left.kind === 'unknown') return left
  if (right.kind === 'unknown') return right
  if (
    left.steps.length === right.steps.length &&
    left.steps.every(
      (step, i) => step.op === right.steps[i].op && step.identity === right.steps[i].identity,
    )
  )
    return left
  return unknownWord(site, 'Control paths disagree on structural effect order or reference identity.')
}

export function prependWord(prefix: StructuralWord, flow: StructuralFlow): StructuralFlow {
  return {
    continuing: appendWord(prefix, flow.continuing),
    returning: appendWord(prefix, flow.returning),
  }
}
