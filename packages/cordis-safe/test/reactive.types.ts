import {
  defineComponent,
  defineService,
  multicast,
  operation,
  priorityRegister,
  select,
} from 'cordis-safe'

interface Prompt {
  rows: { value: string }[]
}
const Input = defineService('input', {
  prompt: priorityRegister<[string], Prompt>(),
  other: priorityRegister<[], number>(),
})
const Read = select(Input, { invoke: ['prompt'] })
const Write = select(Input, { activate: ['prompt'] })
const Output = defineService('derived', { read: operation<() => Promise<string>>() })
const SyncOutput = defineService('derived', { read: operation<() => string>() })
const Mixed = defineService('derived', {
  read: operation<() => Promise<string>>(),
  changed: multicast<string>(),
})

void defineComponent(
  { name: 'derive', requires: [Read, Write], exports: [Output, SyncOutput, Mixed] },
  (ctx) => {
    ctx.derive({ service: Read, member: 'prompt', keys: ['key'] }, Output, async (input, scope) => {
      const revision: number = input.revision
      void revision
      const lease = await scope.acquire({
        acquire: () => ({ timestamp: 1 }),
        release(value) {
          const timestamp: number = value.timestamp
          void timestamp
        },
      })
      if (input.observation.kind === 'value') {
        const value: string = input.observation.value.rows[0].value
        void value
        // @ts-expect-error published observation is recursively readonly
        input.observation.value.rows[0].value = ''
      }
      // @ts-expect-error this scope only owns the attempt resource lease
      scope.use(Input)
      return {
        async read() {
          return String(lease.timestamp)
        },
      }
    })
    // @ts-expect-error a different member is outside the selected read grant
    ctx.derive({ service: Read, member: 'other', keys: [] }, Output, () => ({
      async read() {
        return ''
      },
    }))
    // @ts-expect-error writes cannot observe data
    ctx.derive({ service: Write, member: 'prompt', keys: ['key'] }, Output, () => ({
      async read() {
        return ''
      },
    }))
    // @ts-expect-error the full source identity is undeclared
    ctx.derive({ service: Input, member: 'prompt', keys: ['key'] }, Output, () => ({
      async read() {
        return ''
      },
    }))
    // @ts-expect-error member key is a string tuple
    ctx.derive({ service: Read, member: 'prompt', keys: [12] }, Output, () => ({
      async read() {
        return ''
      },
    }))
    // @ts-expect-error the output must declare asynchronous operations
    ctx.derive({ service: Read, member: 'prompt', keys: ['key'] }, SyncOutput, () => ({
      read() {
        return ''
      },
    }))
    // @ts-expect-error a mixed protocol is not an operational-only output
    ctx.derive({ service: Read, member: 'prompt', keys: ['key'] }, Mixed, () => ({
      async read() {
        return ''
      },
    }))
  },
)
