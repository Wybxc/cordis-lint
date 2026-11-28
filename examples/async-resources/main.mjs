import { setTimeout } from 'node:timers/promises'
import { createResourceRuntime, definePlan } from 'cordis-safe'

const driver = 'periodic-reporter'

function startReporter({ value }) {
  const period = value?.period
  if (!Number.isSafeInteger(period) || period < 1 || period > 1_000) {
    throw new RangeError('The reporter requires a period between 1 and 1000 milliseconds.')
  }
  const controller = new AbortController()
  let failure

  async function report() {
    while (!controller.signal.aborted) {
      await setTimeout(period, undefined, { signal: controller.signal })
      console.log('reporter tick')
    }
  }

  const done = report().catch((error) => {
    if (!controller.signal.aborted || error.name !== 'AbortError') failure = error
  })
  return async () => {
    controller.abort()
    await done
    if (failure) throw failure
  }
}

const runtime = createResourceRuntime(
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
        program: [{ op: 'acquire', key: 'jobs', slot: 'periodic', driver, value: { period: 8 } }],
      },
    },
  }),
  { [driver]: startReporter },
)

const host = await runtime.install('host')
const reporter = await runtime.install('reporter')
try {
  await runtime.settle()
  if (runtime.read('jobs', 'periodic').kind !== 'value') throw new Error('The job is unavailable.')
  await setTimeout(24)
} finally {
  await runtime.dispose(reporter)
  await runtime.dispose(host)
  await runtime.settle()
}
const { held, released, leaked } = runtime.inspect()
console.log(JSON.stringify({ job: runtime.read('jobs', 'periodic'), held, released, leaked }))
if (leaked.length) process.exitCode = 1
