import {
  callback,
  defineComponent,
  defineService,
  type CallbackIngress,
  type InvocationResourceDriver,
  type LifecycleRuntime,
} from 'cordis-safe'
import { ProcessResource, type ProcessOperations } from 'cordis-safe/process'

export type ToolInput = { readonly hold?: boolean }

type WorkerOptions = {
  readonly label: string
  readonly driver: InvocationResourceDriver<ProcessOperations>
  entered?(label: string, input: ToolInput): void
  started(pid: number, signal: AbortSignal): void
}

export const ToolRoute = defineService('owned tool execution', {
  run: callback<[], ToolInput, string>(),
})

export const ToolProvider = defineComponent(
  { name: 'native tool route', exports: [ToolRoute] },
  (ctx) => {
    ctx.provide(ToolRoute)
  },
)

export const ToolWorker = defineComponent(
  { name: 'managed tool generation', requires: [ToolRoute], resources: [ProcessResource] },
  (ctx, config: WorkerOptions) => {
    ctx.use(ToolRoute).run((input, scope) => {
      config.entered?.(config.label, input)
      if (!input.hold) return config.label
      return scope.withScope(async (child) => {
        const worker = await child.acquire(ProcessResource, config.driver)
        const ready = await worker.read('stdout', child.signal)
        if (ready === null) throw new Error('The tool process did not start.')
        config.started(worker.pid(), child.signal)
        await worker.read('stdout', child.signal)
        throw new Error('The held tool process replied unexpectedly.')
      })
    })
  },
)

export function captureTool(runtime: LifecycleRuntime): CallbackIngress<ToolInput, string> {
  const selected = runtime.captureCallback(ToolRoute, 'run', [])
  if (selected.kind !== 'value') throw new Error('The native tool route is unavailable.')
  return selected.value
}

export function forwardManagedTool(binding: CallbackIngress<ToolInput, string>) {
  return function execute(args: ToolInput, execution: { readonly signal: AbortSignal }) {
    return binding.invoke(args, execution.signal)
  }
}

export function observeManagedTool<Execution extends { readonly signal: AbortSignal }>(
  adapter: ReturnType<typeof forwardManagedTool>,
  observe: (
    definition: object,
    adapter: ReturnType<typeof forwardManagedTool>,
    args: ToolInput,
    execution: Execution,
  ) => void,
) {
  return function execute(this: object, args: ToolInput, execution: Execution) {
    const result = adapter(args, execution)
    observe(this, adapter, args, execution)
    return result
  }
}
