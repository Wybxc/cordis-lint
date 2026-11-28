import assert from 'node:assert/strict'
import { Context } from 'cordis'
import {
  choose,
  createConversation,
  denied,
  executeTool,
  fileLease,
  missing,
  performTurn,
  withWorkspaceOutcome,
  type Agent,
  type AgentConfig,
  type CatalogEntry,
  type Job,
  type Outcome,
  type Policy,
  type Tool,
  type Transcript,
} from './domain.ts'

type NativeTool = {
  tool: Tool
  run(job: Job): Promise<Outcome>
  pending: Set<Promise<Outcome>>
}
type NativeRule = { name: string; policy: Policy; priority: number }
type NativeLayer = {
  priority: number
  key: string
  apply(job: Job, next: (updated?: Job) => Promise<Outcome>): Promise<Outcome>
}
type NativeEnvironment = {
  callbacks: Set<NativeTool>
  catalog: Set<CatalogEntry>
  policies: Set<NativeRule>
  layers: Set<NativeLayer>
  notices: Set<(record: Transcript) => void>
}
function addNative<T>(destination: Set<T>, entry: T) {
  destination.add(entry)
  return () => {
    destination.delete(entry)
  }
}

export async function createNativeHarness(config: AgentConfig, borrowedContext?: Context) {
  const host = borrowedContext ?? new Context()
  const environment: NativeEnvironment = {
    callbacks: new Set(),
    catalog: new Set(),
    policies: new Set(),
    layers: new Set(),
    notices: new Set(),
  }
  const toolbox = host.use((ctx) => ctx.provide('harnessToolbox', environment))
  const model = borrowedContext
    ? []
    : [host.use((ctx) => ctx.provide('harnessModel', { infer: choose }))]
  const store = host.use((ctx) => {
    const journal = createConversation(config.database)
    ctx.effect(() => journal.close)
    ctx.provide('harnessJournal', journal)
  })

  function pickRule(env: NativeEnvironment, name: string): Policy | 'conflict' | undefined {
    const entries = [...env.policies].filter((rule) => rule.name === name)
    const highest = Math.max(...entries.map((rule) => rule.priority))
    const winners = entries.filter((rule) => rule.priority === highest).map(({ policy }) => policy)
    const [first] = winners
    if (
      first &&
      winners.some((rule) => rule.allow !== first.allow || rule.byteLimit !== first.byteLimit)
    ) {
      return 'conflict'
    }
    return first
  }

  function observeCatalog(env: NativeEnvironment) {
    const byValue = new Map<string, { value: CatalogEntry; count: number }>()
    for (const value of env.catalog) {
      const key = JSON.stringify([value.name, value.description])
      const existing = byValue.get(key)
      if (existing) existing.count++
      else byValue.set(key, { value, count: 1 })
    }
    return [...byValue.values()]
  }

  const adopt = (make: (env: NativeEnvironment) => NativeLayer) =>
    host.use({
      inject: ['harnessToolbox'],
      apply(ctx) {
        const env = ctx.get('harnessToolbox') as NativeEnvironment
        const layer = make(env)
        ctx.effect(() => addNative(env.layers, layer))
      },
    })

  const terminal = adopt((env) => ({
    priority: 0,
    key: 'invoke',
    async apply(job) {
      const eligible = [...env.callbacks].filter(({ tool }) => tool.name === job.name)
      const highest = Math.max(...eligible.map(({ tool }) => tool.priority))
      const hits = eligible.filter(({ tool }) => tool.priority === highest)
      if (!hits.length) return missing('tool callback')
      if (hits.length > 1) return { kind: 'conflict', detail: 'tool callback' }
      const [selected] = hits
      const call = selected.run(job)
      selected.pending.add(call)
      try {
        return await call
      } finally {
        selected.pending.delete(call)
      }
    },
  }))
  const audit = adopt(() => ({
    priority: 10,
    key: 'audit',
    async apply(job, next) {
      config.actions.push('audit-start:' + job.session + ':' + job.name)
      try {
        return await next()
      } finally {
        config.actions.push('audit-end:' + job.session + ':' + job.name)
      }
    },
  }))
  const authorize = adopt((env) => ({
    priority: 100,
    key: 'permission',
    async apply(job, next) {
      const rule = pickRule(env, job.name)
      if (rule === 'conflict') return { kind: 'conflict', detail: 'tool permission' }
      if (!rule || !rule.allow) return denied('tool permission')
      return next({ ...job, byteLimit: rule.byteLimit })
    },
  }))

  function runPipeline(env: NativeEnvironment, job: Job): Promise<Outcome> {
    const vector = [...env.layers].sort(
      (a, b) => b.priority - a.priority || (a.key < b.key ? -1 : Number(a.key > b.key)),
    )
    function go(index: number, input: Job): Promise<Outcome> {
      const layer = vector[index]
      if (!layer) throw new Error('native middleware is missing a terminal')
      let advanced = false
      let open = true
      const done = layer.apply(input, (updated = input) => {
        if (!open || advanced) throw new Error('native continuation is closed')
        advanced = true
        return go(index + 1, updated)
      })
      return done.finally(() => {
        open = false
      })
    }
    return go(0, job)
  }

  const observer = host.use({
    inject: ['harnessToolbox'],
    apply(ctx) {
      const env = ctx.get('harnessToolbox') as NativeEnvironment
      const listen = (record: Transcript) => {
        config.notices?.push(record)
      }
      ctx.effect(() => addNative(env.notices, listen))
    },
  })

  let commands!: Pick<Agent, 'catalog' | 'history' | 'run'>
  const turns = new Set<Promise<Outcome>>()
  const driver = host.use({
    inject: ['harnessToolbox', 'harnessModel', 'harnessJournal'],
    apply(ctx) {
      const env = ctx.get('harnessToolbox') as NativeEnvironment
      const model = ctx.get('harnessModel') as { infer: typeof choose }
      const journal = ctx.get('harnessJournal') as ReturnType<typeof createConversation>
      commands = {
        async catalog() {
          return observeCatalog(env)
        },
        async history(session) {
          return journal.history(session)
        },
        async run(session, prompt, hold) {
          const task = performTurn(
            { session, prompt, hold },
            {
              discover: async () => observeCatalog(env).map(({ value }) => value),
              infer: model.infer,
              invoke: (job) => runPipeline(env, job),
              append: journal.append,
              async complete(record) {
                for (const observer of [...env.notices]) observer(record)
              },
            },
          )
          turns.add(task)
          try {
            return await task
          } finally {
            turns.delete(task)
          }
        },
      }
    },
  })
  const roots = [toolbox, ...model, store, terminal, audit, authorize, observer, driver]
  await Promise.all(roots)

  const agent: Agent = {
    ...commands,
    async rule(name, policy, priority) {
      const fiber = host.use({
        inject: ['harnessToolbox'],
        apply(ctx) {
          const env = ctx.get('harnessToolbox') as NativeEnvironment
          ctx.effect(() => addNative(env.policies, { name, policy, priority }))
        },
      })
      await fiber
      return async () => {
        await fiber.dispose()
      }
    },
    async mount(tool) {
      const signal = new AbortController().signal
      const entry: NativeTool = {
        tool,
        pending: new Set(),
        run(job) {
          return withWorkspaceOutcome(async () => {
            const lease = await fileLease(config, tool, job, signal)
            try {
              return await executeTool(tool, job, lease.read)
            } finally {
              await lease.close()
            }
          })
        },
      }
      let withdrawCatalog = () => {}
      let withdrawTool = () => {}
      const fiber = host.use({
        inject: ['harnessToolbox'],
        apply(ctx) {
          const env = ctx.get('harnessToolbox') as NativeEnvironment
          ctx.effect(() => {
            withdrawCatalog = addNative(env.catalog, {
              name: tool.name,
              description: tool.description,
            })
            return withdrawCatalog
          })
          ctx.effect(() => {
            withdrawTool = addNative(env.callbacks, entry)
            return withdrawTool
          })
        },
      })
      await fiber
      return async () => {
        // Retire visible entries before joining already accepted work.
        withdrawCatalog()
        withdrawTool()
        await fiber.dispose()
        // Ordinary Cordis effects own the two registrations. Explicitly join
        // this plugin's accepted work to reproduce the same stop contract.
        await Promise.allSettled(entry.pending)
      }
    },
    async close() {
      await Promise.allSettled(turns)
      for (const root of roots.reverse()) await root.dispose()
      assert.equal(environment.callbacks.size, 0)
      assert.equal(environment.catalog.size, 0)
      assert.equal(environment.policies.size, 0)
      assert.equal(environment.layers.size, 0)
      assert.equal(environment.notices.size, 0)
    },
    trace: () => [],
  }
  return {
    ...agent,
    context: host,
    async mountLayer(layer: NativeLayer) {
      const fiber = adopt(() => layer)
      await fiber
      return async () => {
        await fiber.dispose()
      }
    },
  }
}
