import assert from 'node:assert/strict'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  executable,
  multicast,
  multiset,
  operation,
  orderedContinuations,
  priorityRegister,
  select,
  type ComponentRef,
} from 'cordis-safe'
import {
  choose,
  createConversation,
  denied,
  executeTool,
  fileLease,
  missing,
  performTurn,
  value,
  withWorkspaceOutcome,
  type Agent,
  type AgentConfig,
  type CatalogEntry,
  type FileLease,
  type Job,
  type Outcome,
  type Policy,
  type Tool,
  type Transcript,
  type TurnInput,
} from './domain.ts'

export const Tools = defineService('agent tool environment', {
  directory: multiset<[slot: 'tools'], CatalogEntry>(),
  policy: priorityRegister<[tool: string], Policy>(),
  tool: callback<[tool: string, priority: number], Job, Outcome>({
    key: (tool, priority) => ({ key: tool, priority }),
  }),
  pipeline: executable<[entry: 'tool'], Job, Outcome>(orderedContinuations()),
  completed: multicast<Transcript>(),
})
const Model = defineService('local deterministic model', {
  infer: operation<(prompt: string, catalog: readonly CatalogEntry[]) => Omit<Job, 'session'> | null>(),
})
const Conversation = defineService('SQLite conversation', {
  append: operation<(record: Transcript) => void>(),
  history: operation<(session: string) => Transcript[]>(),
})
const InputFile = defineService('workspace read lease', {
  read: operation<(limit: number) => Promise<Buffer>>(),
})
const Client = defineService('agent host', {
  run: callback<[], TurnInput, Outcome>(),
  history: callback<[], string, Transcript[]>(),
})

export const CatalogRead = select(Tools, { invoke: ['directory'] })
const PolicyRead = select(Tools, { invoke: ['policy'] })
const PolicyWrite = select(Tools, { activate: ['policy'] })
const PipelineRun = select(Tools, { invoke: ['pipeline'] })
const PipelineRegister = select(Tools, { activate: ['pipeline'] })
const ToolRun = select(Tools, { invoke: ['tool'] })
const ToolRegister = select(Tools, { activate: ['directory', 'tool'] })
const ModelRead = select(Model, { invoke: ['infer'] })
const JournalAccess = select(Conversation, { invoke: ['append', 'history'] })
const SessionPublish = select(Tools, { invoke: ['completed'] })
export const SessionSubscribe = select(Tools, { activate: ['completed'] })

const Toolbox = defineComponent({ name: 'tool environment', exports: [Tools] }, (ctx) => {
  ctx.provide(Tools)
})
const LocalModel = defineComponent({ name: 'local model', exports: [Model] }, (ctx) => {
  ctx.provide(Model, { infer: choose })
})
const SQLite = defineComponent(
  { name: 'session journal', exports: [Conversation] },
  (ctx, file: string) => {
    const journal = ctx.acquire({
      acquire: () => createConversation(file),
      release: (journal) => journal.close(),
    })
    ctx.provide(Conversation, {
      append: journal.append,
      history: journal.history,
    })
  },
)
const Rules = defineComponent(
  { name: 'independent tool permission', requires: [PolicyWrite] },
  (
    ctx,
    config: {
      name: string
      policy: Policy
      priority: number
    },
  ) => {
    ctx.use(PolicyWrite).policy(config.name, { value: config.policy, priority: config.priority })
  },
)
const Authorize = defineComponent(
  { name: 'authorization middleware', requires: [PipelineRegister, PolicyRead] },
  (ctx) => {
    ctx
      .use(PipelineRegister)
      .pipeline('tool', { key: 'permission', priority: 100 }, async (job, next, scope) => {
        const rule = await scope.use(PolicyRead).policy(job.name)
        if (rule.kind === 'conflict') return value({ kind: 'conflict', detail: 'tool permission' })
        if (rule.kind !== 'value' || !rule.value.allow) return value(denied('tool permission'))
        return next({ ...job, byteLimit: rule.value.byteLimit })
      })
  },
)
const Audit = defineComponent(
  { name: 'audit middleware', requires: [PipelineRegister] },
  (ctx, actions: string[]) => {
    ctx.use(PipelineRegister).pipeline('tool', { key: 'audit', priority: 10 }, async (job, next) => {
      actions.push('audit-start:' + job.session + ':' + job.name)
      try {
        return await next()
      } finally {
        actions.push('audit-end:' + job.session + ':' + job.name)
      }
    })
  },
)
const Invoke = defineComponent(
  { name: 'tool-selection terminal', requires: [PipelineRegister, ToolRun] },
  (ctx) => {
    ctx
      .use(PipelineRegister)
      .pipeline('tool', { key: 'invoke', priority: 0 }, async (job, _, scope) => {
        const picked = await scope.use(ToolRun).tool(job.name, 0, job)
        if (picked.kind === 'absent') return value(missing('tool callback'))
        if (picked.kind === 'conflict') return value({ kind: 'conflict', detail: 'tool callback' })
        return picked
      })
  },
)
const Plugin = defineComponent(
  { name: 'workspace tool plugin', requires: [ToolRegister], resources: [InputFile] },
  (ctx, { tool, config }: { tool: Tool; config: AgentConfig }) => {
    const toolbox = ctx.use(ToolRegister)
    toolbox.directory('tools', {
      name: tool.name,
      description: tool.description,
    })
    toolbox.tool(tool.name, tool.priority, (job, scope) =>
      withWorkspaceOutcome(async () => {
        let lease: FileLease
        const file = await scope.acquire(InputFile, {
          async acquire(signal) {
            lease = await fileLease(config, tool, job, signal)
            return { read: lease.read }
          },
          release: () => lease.close(),
        })
        return executeTool(tool, job, file.read)
      }),
    )
  },
)
const JournalObserver = defineComponent(
  { name: 'session completion observer', requires: [SessionSubscribe] },
  (ctx, notices?: Transcript[]) => {
    ctx.use(SessionSubscribe).completed((record) => {
      notices?.push(record)
    })
  },
)
const Driver = defineComponent(
  {
    name: 'session commands',
    exports: [Client],
    requires: [CatalogRead, PipelineRun, ModelRead, JournalAccess, SessionPublish],
  },
  (ctx) => {
    ctx.provide(Client)
    ctx.use(Client).run(async (input, scope) =>
      scope.withScope((turn) =>
        performTurn(input, {
          async discover() {
            const directory = unwrap(await turn.use(CatalogRead).directory('tools'))
            return directory.map(({ value }) => value)
          },
          infer: (prompt, catalog) => turn.use(ModelRead).infer(prompt, catalog),
          async invoke(job) {
            return unwrap(await turn.use(PipelineRun).pipeline('tool', job))
          },
          append: (record) => turn.use(JournalAccess).append(record),
          async complete(record) {
            await turn.use(SessionPublish).completed(record)
          },
        }),
      ),
    )
    ctx.use(Client).history((session, scope) => scope.use(JournalAccess).history(session))
  },
)

function unwrap<T>(selection: { kind: 'value'; value: T } | { kind: 'absent' | 'conflict' }): T {
  assert.equal(selection.kind, 'value')
  return selection.value
}

export async function createManagedHarness(
  config: AgentConfig,
  options: { traceLifecycle?: boolean; extensions?: readonly ComponentRef<never>[] } = {},
) {
  const runtime = createLifecycleRuntime({
    roots: [
      Toolbox,
      LocalModel,
      SQLite,
      Authorize,
      Audit,
      Invoke,
      Rules,
      Plugin,
      JournalObserver,
      Driver,
      ...(options.extensions ?? []),
    ],
    traceLifecycle: options.traceLifecycle,
  })
  const base = [
    runtime.install(Toolbox, undefined),
    runtime.install(LocalModel, undefined),
    runtime.install(SQLite, config.database),
    runtime.install(Invoke, undefined),
    runtime.install(Audit, config.actions),
    runtime.install(Authorize, undefined),
    runtime.install(JournalObserver, config.notices),
    runtime.install(Driver, undefined),
  ]
  await runtime.settle()
  const agent: Agent = {
    async mount(tool) {
      const handle = runtime.install(Plugin, { tool, config })
      await runtime.settle()
      return () => runtime.dispose(handle)
    },
    async rule(name, policy, priority) {
      const handle = runtime.install(Rules, { name, policy, priority })
      await runtime.settle()
      return () => runtime.dispose(handle)
    },
    async catalog() {
      return unwrap(await runtime.bind(CatalogRead).directory('tools'))
    },
    async run(session, prompt, hold) {
      return unwrap(await runtime.bind(Client).run({ session, prompt, hold }))
    },
    async history(session) {
      return unwrap(await runtime.bind(Client).history(session))
    },
    async close() {
      for (const handle of base.reverse()) await runtime.dispose(handle)
      assert.deepEqual(runtime.inspect().cleanupFailures, [])
    },
    trace: () => runtime.takeLifecycleTrace(),
  }
  return { ...agent, runtime }
}
