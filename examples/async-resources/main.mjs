import { setTimeout } from 'node:timers/promises'
import { createRuntime, definePlan } from '@cordis-lint/runtime'

const runtime = createRuntime(
  definePlan({
    components: {
      host: {
        requires: [],
        provides: ['jobs'],
        program: [{ op: 'provide', key: 'jobs' }],
      },
      reporter: {
        requires: ['jobs'],
        provides: [],
        program: [{ op: 'put', key: 'jobs', slot: 'periodic', value: { period: 8 } }],
      },
    },
  }),
)

runtime.install('host')
const reporter = runtime.install('reporter')
runtime.settle()
const job = runtime.read('jobs', 'periodic')
if (job.kind !== 'value') throw new Error('The job is unavailable.')
const controller = new AbortController()

async function report() {
  while (!controller.signal.aborted) {
    await setTimeout(job.value.period, undefined, { signal: controller.signal })
    console.log('reporter tick')
  }
}

const done = report().catch((error) => {
  if (error.name !== 'AbortError') throw error
})
try {
  await setTimeout(24)
} finally {
  controller.abort()
  try {
    await done
  } finally {
    runtime.dispose(reporter)
    runtime.settle()
  }
}
console.log(runtime.read('jobs', 'periodic'))
