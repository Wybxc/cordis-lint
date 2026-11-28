import { createQueuedRuntime, definePlan } from '@cordis-lint/runtime'

const provider = (revision) => ({
  requires: [],
  provides: ['feature'],
  program: [{ op: 'provide', key: 'feature', initial: { revision } }],
})

const runtime = createQueuedRuntime(
  definePlan({
    components: {
      old: provider(1),
      replacement: provider(2),
      client: {
        requires: ['feature'],
        provides: [],
        program: [{ op: 'put', key: 'feature', slot: 'ready', value: true }],
      },
    },
  }),
)

const old = runtime.enqueue('old')
runtime.enqueue('client')
const original = runtime.settle().find(({ event }) => event.kind === 'admitted' && event.ticket === old)
console.log(runtime.read('feature', 'revision'))
runtime.dispose(original.event.fiber)
runtime.enqueue('replacement')
runtime.settle()
console.log(runtime.read('feature', 'revision'), runtime.read('feature', 'ready'))
