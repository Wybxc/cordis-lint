import { callback, createLifecycleRuntime, defineComponent, defineService } from 'cordis-safe'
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

const runtime = createLifecycleRuntime({ roots: [Router, Transform] })
const router = runtime.install(Router, undefined)
const transform = runtime.install(Transform, undefined)
try {
  await runtime.settle()
  const result = await runtime.bind(Routes).transform(process.argv[2] ?? 'Cordis')
  if (result.kind !== 'value') throw new Error('The transform route is unavailable.')
  console.log(result.value)
} finally {
  await runtime.dispose(transform)
  await runtime.dispose(router)
}
