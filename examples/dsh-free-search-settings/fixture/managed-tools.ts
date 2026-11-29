import type { ToolSchema } from '@deepseek-ai/dsh-llm'
import {
  projectToolSchema,
  type ToolDefinition,
  type ToolExecutionResult,
} from '@deepseek-ai/dsh-tools'
import {
  callback,
  defineComponent,
  defineService,
  operation,
  priorityRegister,
} from '../../../packages/cordis-safe/lib/index.js'

export type LanguageSnapshot = { revision: number; promptLanguage: 'en' | 'zh' }
type Invocation = { id: string; query: string; signal: AbortSignal }
type Hold = { entered(): void; resume: Promise<void> }
type Call = { id: string; query: string; hold?: Hold }
type Turn = { before: ToolSchema; result: ToolExecutionResult; after: ToolSchema }

const Settings = defineService('committed native profile observation', {
  language: priorityRegister<[], LanguageSnapshot>(),
})
const CacheSearch = defineService('cache_search publication', {
  schema: operation<() => Promise<ToolSchema>>(),
  query: operation<(call: Invocation) => Promise<ToolExecutionResult>>(),
})
export const Client = defineService('cache_search model and invocation', {
  turn: callback<[], Call, Turn>(),
})

export const ProfileFeed = defineComponent(
  { name: 'committed profile feed', exports: [Settings] },
  (ctx) => {
    ctx.provide(Settings)
  },
)
export const ProfileUpdate = defineComponent(
  { name: 'observed settings revision', requires: [Settings] },
  (ctx, snapshot: LanguageSnapshot) => {
    ctx.use(Settings).language({ value: snapshot, priority: snapshot.revision })
  },
)

type Source = {
  build(snapshot: LanguageSnapshot): ToolDefinition
  assemble(schema: ToolSchema): Promise<ToolSchema>
  run(tool: ToolDefinition, input: Invocation): Promise<ToolExecutionResult>
}
export const LocalizedTool = defineComponent(
  { name: 'reactive Free Search tool', requires: [Settings], exports: [CacheSearch] },
  (ctx, source: Source) => {
    ctx.derive({ service: Settings, member: 'language', keys: [] }, CacheSearch, ({ observation }) => {
      if (observation.kind !== 'value') throw new Error('Expected a committed DSH settings revision')
      const tool = source.build(observation.value)
      return {
        async schema() {
          return source.assemble(projectToolSchema(tool, true))
        },
        query: (invocation) => source.run(tool, invocation),
      }
    })
  },
)

export const ToolClient = defineComponent(
  { name: 'Free Search turn', requires: [CacheSearch], exports: [Client] },
  (ctx) => {
    ctx.provide(Client)
    ctx.use(Client).turn(({ id, query, hold }, scope) =>
      scope.withPublication(CacheSearch, async (selected) => {
        const before = await selected.schema()
        hold?.entered()
        if (hold) await hold.resume
        const result = await selected.query({ id, query, signal: scope.signal })
        const after = await selected.schema()
        return { before, result, after }
      }),
    )
  },
)
