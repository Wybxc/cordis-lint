import assert from 'node:assert/strict'
import {
  callback,
  catalogedCallback,
  createLifecycleRuntime,
  defineComponent,
  defineRealm,
  defineService,
  executable,
  multicast,
  operation,
  orderedContinuations,
  priorityRegister,
  select,
  type ComponentRef,
  type LifecycleRuntime,
  type Realm,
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
  type Job,
  type Outcome,
  type Policy,
  type Tool,
  type Transcript,
  type TurnInput,
} from './domain.ts'

const ToolCatalog = catalogedCallback<[tool: string, priority: number], Job, Outcome, CatalogEntry>({
  key: (tool, priority) => ({ key: tool, priority }),
})
export const Tools = defineService('agent tool environment', {
  directory: ToolCatalog.entries,
  policy: priorityRegister<[tool: string], Policy>(),
  tool: ToolCatalog.callback,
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
// The invocation facade exposes the workspace read operation.
const InputFile = defineService('workspace read lease', {
  read: operation<(limit: number) => Promise<Buffer>>(),
})
export const Client = defineService('agent host', {
  run: callback<[], TurnInput, Outcome>(),
  history: callback<[], string, Transcript[]>(),
})

export const CatalogRead = select(Tools, { invoke: ['directory'] })
const PolicyRead = select(Tools, { invoke: ['policy'] })
const PolicyWrite = select(Tools, { activate: ['policy'] })
const PipelineRun = select(Tools, { invoke: ['pipeline'] })
const PipelineRegister = select(Tools, { activate: ['pipeline'] })
const ToolRun = select(Tools, { invoke: ['tool'] })
const ToolRegister = select(Tools, { activate: ['tool'] })
const ModelRead = select(Model, { invoke: ['infer'] })
const JournalAccess = select(Conversation, { invoke: ['append', 'history'] })
const SessionPublish = select(Tools, { invoke: ['completed'] })
export const SessionSubscribe = select(Tools, { activate: ['completed'] })

const Toolbox = defineComponent({ name: 'tool environment', exports: [Tools] }, (ctx) => {
  ctx.provide(Tools)
})
const SharedModel = defineComponent(
  { name: 'local model', exports: [Model] },
  (ctx, infer: typeof choose) => {
    ctx.provide(Model, { infer })
  },
)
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
function defineTool(name: string) {
  return defineComponent(
    { name, requires: [ToolRegister], resources: [InputFile] },
    (ctx, { tool, config }: { tool: Tool; config: AgentConfig }) => {
      const toolbox = ctx.use(ToolRegister)
      toolbox.tool(tool.name, tool.priority, {
        value: { name: tool.name, description: tool.description },
        handle: (job, scope) =>
          withWorkspaceOutcome(async () => {
            // Return the lease itself so release receives this exact acquisition.
            const file = await scope.acquire(InputFile, {
              acquire(signal) {
                return fileLease(config, tool, job, signal)
              },
              release: (lease) => lease.close(),
            })

            return executeTool(tool, job, file.read)
          }),
      })
    },
  )
}

const Plugin = defineTool('workspace tool plugin')
const LatePlugin = defineTool('late-mounted workspace tool plugin')
const LookalikeModelRead = select(Model, { invoke: ['infer'] })
const UnauthorizedModelPlugin = defineComponent(
  { name: 'plugin with ungranted model view', requires: [LookalikeModelRead] },
  () => {},
)

const JournalObserver = defineComponent(
  { name: 'session completion observer', requires: [SessionSubscribe] },
  (ctx, notices?: Transcript[]) => {
    ctx.use(SessionSubscribe).completed((record) => {
      notices?.push(record)
    })
  },
)
export const Driver = defineComponent(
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
            const directory = unwrap(await turn.use(CatalogRead).directory())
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

const harnessRoots = [Toolbox, SQLite, Authorize, Audit, Invoke, Rules, Plugin, JournalObserver, Driver]

function installHarness(
  runtime: LifecycleRuntime,
  config: AgentConfig,
  options: { realm?: Realm; installModel?: boolean } = {},
): Agent {
  const placement = { realm: options.realm }
  const base = [
    runtime.install(Toolbox, undefined, placement),
    ...(options.installModel ? [runtime.install(SharedModel, choose, placement)] : []),
    runtime.install(SQLite, config.database, placement),
    runtime.install(Invoke, undefined, placement),
    runtime.install(Audit, config.actions, placement),
    runtime.install(Authorize, undefined, placement),
    runtime.install(JournalObserver, config.notices, placement),
    runtime.install(Driver, undefined, placement),
  ]
  return {
    async mount(tool) {
      const handle = runtime.install(Plugin, { tool, config }, placement)
      await runtime.settle()
      return () => runtime.dispose(handle)
    },
    async rule(name, policy, priority) {
      const handle = runtime.install(Rules, { name, policy, priority }, placement)
      await runtime.settle()
      return () => runtime.dispose(handle)
    },
    async catalog() {
      return unwrap(await runtime.bind(CatalogRead, placement).directory())
    },
    async run(session, prompt, hold) {
      return unwrap(await runtime.bind(Client, placement).run({ session, prompt, hold }))
    },
    async history(session) {
      return unwrap(await runtime.bind(Client, placement).history(session))
    },
    async close() {
      for (const handle of base.reverse()) await runtime.dispose(handle)
      assert.deepEqual(runtime.inspect().cleanupFailures, [])
    },
    trace: () => runtime.takeLifecycleTrace(),
  }
}

export async function createManagedHarness(
  config: AgentConfig,
  options: { traceLifecycle?: boolean; extensions?: readonly ComponentRef<never>[] } = {},
) {
  const runtime = createLifecycleRuntime({
    roots: [SharedModel, ...harnessRoots, ...(options.extensions ?? [])],
    traceLifecycle: options.traceLifecycle,
  })
  const agent = installHarness(runtime, config, { installModel: true })
  await runtime.settle()
  return { ...agent, runtime }
}

export async function createManagedTenantHarnesses(
  configs: Readonly<Record<'alpha' | 'beta', AgentConfig>>,
  infer: typeof choose,
  options: { traceLifecycle?: boolean } = {},
) {
  const shared = defineRealm('shared model')
  const modelImport = { service: Model, from: shared, allow: [ModelRead] }
  const realms = {
    alpha: defineRealm('alpha workspace', { imports: [modelImport] }),
    beta: defineRealm('beta workspace', { imports: [modelImport] }),
  }
  const runtime = createLifecycleRuntime({
    roots: [
      { realm: shared, component: SharedModel },
      ...Object.values(realms).flatMap((realm) =>
        harnessRoots.map((component) => ({ realm, component })),
      ),
    ],
    traceLifecycle: options.traceLifecycle ?? true,
  })
  const model = runtime.install(SharedModel, infer, { realm: shared })
  const alpha = installHarness(runtime, configs.alpha, { realm: realms.alpha })
  const initialAlpha = runtime.takeLifecycleTrace()
  const beta = installHarness(runtime, configs.beta, { realm: realms.beta })
  await runtime.settle()
  const initialBeta = runtime.takeLifecycleTrace()
  const betaRoot = initialBeta.find((event) => event.kind === 'root')
  const betaRealm = betaRoot?.kind === 'root' ? betaRoot.realm : undefined
  const trace = [...initialAlpha, ...initialBeta]
  function takeTrace() {
    trace.push(...runtime.takeLifecycleTrace())
    return trace
  }
  return {
    alpha,
    beta,
    runtime,
    realms,
    discardInvalidAlphaBatch() {
      assert.throws(() =>
        runtime.admit({
          realm: realms.alpha,
          roots: [LatePlugin, UnauthorizedModelPlugin],
        }),
      )
    },
    admitAlpha() {
      runtime.admit({ realm: realms.alpha, roots: [LatePlugin] })
    },
    async mountLate(tenant: 'alpha' | 'beta', tool: Tool) {
      const handle = runtime.install(
        LatePlugin,
        { tool, config: configs[tenant] },
        { realm: realms[tenant] },
      )
      await runtime.settle()
      return () => runtime.dispose(handle)
    },
    assertBetaStable() {
      assert.notEqual(betaRealm, undefined, 'Realm stability requires tracing')
      const events = takeTrace()
      const instances = new Set(
        events.flatMap((event) =>
          event.kind === 'root' && event.realm === betaRealm ? [event.instance] : [],
        ),
      )
      const generations = new Set(
        events.flatMap((event) =>
          event.kind === 'begin' && instances.has(event.instance) ? [event.generation] : [],
        ),
      )
      assert.equal(generations.size, instances.size)
      assert.ok(!events.some((event) => event.kind === 'close' && generations.has(event.generation)))
    },
    trace: takeTrace,
    async close() {
      await alpha.close()
      await beta.close()
      await runtime.dispose(model)
      assert.deepEqual(runtime.inspect().cleanupFailures, [])
    },
  }
}
