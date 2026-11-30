import { resolve } from 'node:path'
import { pathToFileURL } from 'node:url'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  type LifecycleTraceEvent,
} from 'cordis-safe'
import { processDriver, ProcessResource } from 'cordis-safe/process'

const Routes = defineService('managed process routes', {
  transform: callback<[], string, string>(),
})

const Router = defineComponent({ name: 'router', exports: [Routes] }, (ctx) => {
  ctx.provide(Routes)
})

const toUpperCase = `
  process.stdin.setEncoding('utf8')
  let text = ''
  process.stdin.on('data', (chunk) => { text += chunk })
  process.stdin.on('end', () => process.stdout.write(text.toUpperCase()))
`

const Transform = defineComponent(
  { name: 'process transform', requires: [Routes], resources: [ProcessResource] },
  (ctx) => {
    ctx.use(Routes).transform((text, scope) =>
      scope.withScope(async (child) => {
        const worker = await child.acquire(
          ProcessResource,
          processDriver(process.execPath, ['-e', toUpperCase]),
        )
        await worker.write(text, child.signal)
        await worker.end(child.signal)

        const chunks: Uint8Array[] = []
        for (;;) {
          const chunk = await worker.read('stdout', child.signal)
          if (chunk === null) break
          chunks.push(chunk)
        }
        const exit = await worker.wait(child.signal)
        if (exit.code !== 0) throw new Error('The text transform failed.')
        return Buffer.concat(chunks).toString('utf8')
      }),
    )
  },
)

export async function transformText(
  text: string,
  options: {
    signal?: AbortSignal
    onTrace?: (trace: readonly LifecycleTraceEvent[]) => void
  } = {},
): Promise<string> {
  const runtime = createLifecycleRuntime({
    roots: [Router, Transform],
    traceLifecycle: options.onTrace !== undefined,
  })
  const router = runtime.install(Router, undefined)
  const transform = runtime.install(Transform, undefined)
  try {
    await runtime.settle()
    const result = await runtime.bind(Routes, { signal: options.signal }).transform(text)
    if (result.kind !== 'value') throw new Error('The transform route is unavailable.')
    return result.value
  } finally {
    await runtime.dispose(transform)
    await runtime.dispose(router)
    options.onTrace?.(runtime.takeLifecycleTrace())
  }
}

if (process.argv[1] && pathToFileURL(resolve(process.argv[1])).href === import.meta.url) {
  console.log(await transformText(process.argv[2] ?? 'Cordis'))
}
