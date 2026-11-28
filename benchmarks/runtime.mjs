import { performance } from 'node:perf_hooks'
import { createRuntime, definePlan } from '@cordis-lint/runtime'

const count = Number(process.argv[2] ?? '1000')
if (!Number.isSafeInteger(count) || count < 1) throw new RangeError('Pass a positive iteration count.')

const plan = definePlan({
  components: {
    provider: {
      requires: [],
      provides: ['catalog'],
      program: [{ op: 'provide', key: 'catalog', initial: { health: 'ready' } }],
    },
    client: {
      requires: ['catalog'],
      provides: [],
      program: [{ op: 'put', key: 'catalog', slot: 'entry', value: { message: 'configured' } }],
    },
  },
})

const runtime = createRuntime(plan)
runtime.install('provider')
runtime.settle()
const samples = []
for (let index = 0; index < count + 100; index++) {
  const before = performance.now()
  const client = runtime.install('client')
  runtime.settle()
  runtime.read('catalog', 'entry')
  runtime.dispose(client)
  runtime.settle()
  if (index >= 100) samples.push(performance.now() - before)
}
samples.sort((a, b) => a - b)
console.log(
  JSON.stringify(
    {
      sample: 'install, settle, read, dispose, settle',
      node: process.version,
      count,
      medianMs: samples[Math.floor(count * 0.5)],
      p95Ms: samples[Math.floor(count * 0.95)],
    },
    null,
    2,
  ),
)
