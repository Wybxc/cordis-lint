import type { Instruction } from './program.js'

export interface ProgramVariant {
  readonly when: readonly string[]
  readonly program: readonly Instruction[]
}

export type Reaction = string | { readonly cases: Readonly<Record<string, string>> }

export interface Component {
  readonly requires: readonly string[]
  readonly provides: readonly string[]
  readonly program: readonly Instruction[]
  readonly optional?: readonly string[]
  readonly variants?: readonly ProgramVariant[]
  readonly reactions?: Readonly<Record<string, Reaction>>
}

export interface PlanDeclaration {
  readonly components: Readonly<Record<string, Component>>
}
