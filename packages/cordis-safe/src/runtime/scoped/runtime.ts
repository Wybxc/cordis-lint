import type { ScopedPlan } from '../../model/scoped.js'
import { LifecycleRuntime } from '../lifecycle/runtime.js'
import type { FiberId, Inspection, Runtime } from '../lifecycle/types.js'
import type { ExportSelection, ScopePath } from './keys.js'

export interface ScopedInspection extends Inspection {
  readonly fibers: readonly (Inspection['fibers'][number] & { readonly scope: ScopePath })[]
  readonly bindings: readonly (Inspection['bindings'][number] & {
    readonly name: string
    readonly scope: ScopePath
  })[]
}

export interface ScopedRuntime extends Runtime {
  install(component: string, instance?: number): FiberId
  selectExport(name: string): ExportSelection
  inspect(): ScopedInspection
}

class ScopedLifecycleRuntime extends LifecycleRuntime implements ScopedRuntime {
  constructor(plan: ScopedPlan) {
    super({ scopedPlan: plan })
  }

  selectExport(name: string): ExportSelection {
    return this.scopedSelection(name)
  }

  override inspect(): ScopedInspection {
    const core = super.inspect()
    return {
      ...core,
      fibers: core.fibers.map((fiber) => ({ ...fiber, scope: this.scopePath(fiber.id) })),
      bindings: core.bindings.map((binding) => {
        const [scope, name] = JSON.parse(binding.key) as [ScopePath, string]
        return { ...binding, name, scope }
      }),
    }
  }
}

export function createScopedRuntime(plan: ScopedPlan): ScopedRuntime {
  return new ScopedLifecycleRuntime(plan)
}
