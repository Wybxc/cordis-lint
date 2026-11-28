import type { DeclarationInstruction, Instruction, PreparedReadAnswer } from './program.js'

export interface ProgramVariant<I extends DeclarationInstruction = Instruction> {
  readonly when: readonly string[]
  readonly program: readonly I[]
}

export type Reaction = string | { readonly cases: Readonly<Record<string, string>> }

export interface Component<I extends DeclarationInstruction = Instruction> {
  readonly requires: readonly string[]
  readonly provides: readonly string[]
  readonly program: readonly I[]
  readonly optional?: readonly string[]
  readonly variants?: readonly ProgramVariant<I>[]
  readonly reactions?: Readonly<Record<string, Reaction>>
}

export interface ComponentDeclaration extends Component<DeclarationInstruction> {
  readonly world?: Readonly<Record<string, PreparedReadAnswer>>
}

export interface PlanDeclaration {
  readonly components: Readonly<Record<string, ComponentDeclaration>>
}
