import {
  callback,
  defineComponent,
  defineService,
  multicast,
  operation,
  priorityRegister,
  select,
  type ImmutableData,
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

const Policies = defineService('policies', {
  mode: priorityRegister<[], 'allow' | 'deny'>(),
  prompt: priorityRegister<[number], number>(),
})
const Mode = select(Policies, { invoke: ['mode'] })
const OtherMode = select(Policies, { startup: [], invoke: ['mode', 'prompt'] })
void defineComponent(
  { name: 'group', requires: [Read, Write, Input, Mode, Policies], exports: [Output] },
  (ctx) => {
    ctx.derive(
      [
        { service: Read, member: 'prompt', keys: ['key'] },
        { service: Mode, member: 'mode', keys: [] },
        { service: Input, member: 'other', keys: [] },
      ],
      Output,
      async ({ revision, observations: [items, mode, count] }, attempt) => {
        const first = await attempt.acquire({ acquire: () => new Set<string>(), release() {} })
        const second = await attempt.acquire({ acquire: () => 1, release() {} })
        first.add(String(second))
        if (items.kind === 'value') {
          first.add(items.value.rows[0].value)
          // @ts-expect-error observations remain recursively readonly
          items.value.rows.push({ value: 'mutable' })
        }
        if (mode.kind === 'value') {
          const access: 'allow' | 'deny' = mode.value
          first.add(access)
        }
        if (count.kind === 'value') {
          const entries: number = count.value
          first.add(String(entries))
        }
        return {
          async read() {
            return String(revision)
          },
        }
      },
    )
    const build = () => ({
      async read() {
        return 'ok'
      },
    })
    // @ts-expect-error groups are nonempty
    ctx.derive([], Output, build)
    // @ts-expect-error second coordinate has the wrong tuple key
    ctx.derive(
      [
        { service: Read, member: 'prompt', keys: ['key'] },
        { service: Mode, member: 'mode', keys: [1] },
      ],
      Output,
      build,
    )
    // @ts-expect-error second coordinate has no read right
    ctx.derive(
      [
        { service: Read, member: 'prompt', keys: ['key'] },
        { service: Write, member: 'prompt', keys: ['key'] },
      ],
      Output,
      build,
    )
    // @ts-expect-error second coordinate is outside the declared capture
    ctx.derive(
      [
        { service: Read, member: 'prompt', keys: ['key'] },
        { service: OtherMode, member: 'mode', keys: [] },
      ],
      Output,
      build,
    )
    const ambiguous = Math.random() < 0.5 ? Input : Policies
    // @ts-expect-error same-named members have incompatible keys on the two possible sources
    ctx.derive([{ service: ambiguous, member: 'prompt', keys: [1] }], Output, build)
    const correlated =
      Math.random() < 0.5
        ? ({ service: Input, member: 'prompt', keys: ['key'] } as const)
        : ({ service: Policies, member: 'prompt', keys: [1] } as const)
    ctx.derive([correlated], Output, ({ observations: [item] }) => {
      if (item.kind === 'value') {
        const value: number | ImmutableData<Prompt> = item.value
        void value
      }
      return build()
    })
  },
)

const Published = defineService('versioned publication', {
  summary: operation<(query: string) => Promise<number>>(),
  details: operation<() => Promise<string>>(),
})
const SummaryOnly = select(Published, { invoke: ['summary'] })
const DetailsOnly = select(Published, { invoke: ['details'] })
const NoInvoke = select(Published, { invoke: [] })
const Reader = defineService('publication reader', { run: callback<[], string, number>() })
void defineComponent(
  { name: 'reader', requires: [SummaryOnly, NoInvoke, SyncOutput, Mixed], exports: [Reader] },
  (ctx) => {
    ctx.provide(Reader)
    // @ts-expect-error publication leases belong to invocation, rather than activation
    void ctx.withPublication(SummaryOnly, () => 0)
    ctx.use(Reader).run((query, scope) => {
      const answer: Promise<number> = scope.withPublication(SummaryOnly, async (methods) => {
        const result: number = await methods.summary(query)
        // @ts-expect-error no invocation permission for details
        void methods.details()
        // @ts-expect-error operation argument types survive the publication lease
        void methods.summary(1)
        // @ts-expect-error publication facade cannot acquire other capabilities
        methods.use(DetailsOnly)
        // @ts-expect-error projected publication methods are readonly
        methods.summary = async () => 0
        return result
      })
      // @ts-expect-error the base service is outside this reader's declared grant
      void scope.withPublication(Published, () => 0)
      // @ts-expect-error this projection was never declared by the reader
      void scope.withPublication(DetailsOnly, () => 0)
      // @ts-expect-error a declared projection must authorize an invocation member
      void scope.withPublication(NoInvoke, () => 0)
      // @ts-expect-error synchronous methods cannot supply a derived publication
      void scope.withPublication(SyncOutput, () => 0)
      // @ts-expect-error mixed effect members cannot supply a derived publication
      void scope.withPublication(Mixed, () => 0)
      return answer
    })
  },
)
