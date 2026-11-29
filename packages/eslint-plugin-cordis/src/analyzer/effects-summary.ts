import type ts from 'typescript'
import { appendWord, emptyWord, joinWord, type StructuralWord } from './effects-structural.js'

/** A bound on charged activation operations and an independent assembly projection. */
export interface EffectSummary {
  readonly upperBound: number
  readonly structural: StructuralWord
}

export interface EffectExits {
  readonly continuing?: EffectSummary
  readonly returning?: EffectSummary
}

export const noEffects: EffectSummary = { upperBound: 0, structural: emptyWord }

export function sequenceEffects(left: EffectSummary, right: EffectSummary): EffectSummary {
  return {
    upperBound: left.upperBound + right.upperBound,
    structural: appendWord(left.structural, right.structural),
  }
}

/** Undefined means the path does not reach this kind of exit. */
export function joinEffects(
  left: EffectSummary | undefined,
  right: EffectSummary | undefined,
  site: ts.Node,
): EffectSummary | undefined {
  if (!left || !right) return left ?? right
  return {
    upperBound: Math.max(left.upperBound, right.upperBound),
    structural: joinWord(left.structural, right.structural, site),
  }
}

export function prefixEffects(prefix: EffectSummary, flow: EffectExits): EffectExits {
  return {
    continuing: flow.continuing && sequenceEffects(prefix, flow.continuing),
    returning: flow.returning && sequenceEffects(prefix, flow.returning),
  }
}
