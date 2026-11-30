import { callback, createLifecycleRuntime, defineComponent, defineService } from 'cordis-safe'
import { ProcessResource, processDriver } from 'cordis-safe/process'

interface Mirror {
  readonly id: string
  readonly answer?: 'finish' | 'succeed'
}

interface UpdaterHost {
  readonly workerPath: string
  probe(signal: AbortSignal): Promise<readonly Mirror[]>
  started(mirror: string, pid: number): void
  publish(version: string, mirror: string): void
}

type InstallResult =
  { readonly kind: 'installed'; readonly mirror: string } | { readonly kind: 'failed' | 'busy' }

const Updates = defineService('Windows MCP installation', {
  install: callback<[], string, InstallResult>(),
})

const UpdatesProvider = defineComponent({ name: 'update endpoint', exports: [Updates] }, (ctx) => {
  ctx.provide(Updates)
})

const Installer = defineComponent(
  { name: 'Windows MCP installer', requires: [Updates], resources: [ProcessResource] },
  (ctx, host: UpdaterHost) => {
    let busy = false
    ctx.use(Updates).install(async (version, scope) => {
      if (busy) return { kind: 'busy' }
      busy = true
      try {
        const mirrors = await host.probe(scope.signal)
        scope.signal.throwIfAborted()
        for (const mirror of mirrors) {
          const exit = await scope.withScope(async (attempt) => {
            const worker = await attempt.acquire(
              ProcessResource,
              processDriver(process.execPath, [host.workerPath, mirror.id]),
            )
            // The fixture worker announces readiness before taking its stdin command.
            const ready = await worker.read('stdout', attempt.signal)
            if (ready === null) throw new Error('Installer exited before readiness.')
            host.started(mirror.id, worker.pid())
            if (mirror.answer !== undefined) {
              await worker.write(mirror.answer + '\n', attempt.signal)
              await worker.end(attempt.signal)
            }
            return await worker.wait(attempt.signal)
          })
          scope.signal.throwIfAborted()
          if (exit.code === 0) {
            host.publish(version, mirror.id)
            return { kind: 'installed', mirror: mirror.id }
          }
        }
        return { kind: 'failed' }
      } finally {
        busy = false
      }
    })
  },
)

export async function openManagedUpdater(host: UpdaterHost) {
  const runtime = createLifecycleRuntime({ roots: [UpdatesProvider, Installer], traceLifecycle: true })
  const provider = runtime.install(UpdatesProvider, undefined)
  const installer = runtime.install(Installer, host)
  try {
    await runtime.settle()
  } catch (error) {
    await runtime.dispose(installer)
    await runtime.dispose(provider)
    throw error
  }

  return {
    install(version: string, signal: AbortSignal) {
      return runtime.bind(Updates, { signal }).install(version)
    },
    async close() {
      await runtime.dispose(installer)
      await runtime.dispose(provider)
      if (runtime.inspect().cleanupFailures.length) {
        throw new Error('The installer has failed cleanup.')
      }
    },
    takeTrace: () => runtime.takeLifecycleTrace(),
  }
}
