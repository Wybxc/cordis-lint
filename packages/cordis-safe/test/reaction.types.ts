import {
  createLifecycleRuntime,
  defineComponent,
  defineService,
  priorityRegister,
  select,
} from 'cordis-safe'

const Tools = defineService('tools', {
  rule: priorityRegister<[name: string], boolean>(),
  hidden: priorityRegister<[name: string], boolean>(),
})
const Subject = select(Tools, { activate: ['rule'] })
const Agent = defineComponent({ name: 'agent', exports: [Tools] }, (ctx) => ctx.provide(Tools))
const Descendant = defineComponent({ name: 'descendant', requires: [Subject] }, (ctx) => {
  ctx.use(Subject).rule('files', { value: true })
  // @ts-expect-error a captured projection cannot access another member
  ctx.use(Subject).hidden('files', { value: true })
  // @ts-expect-error a captured projection grants no full-service authority
  ctx.use(Tools)
})
const Effect = defineComponent(
  { name: 'effect', requires: [Subject], children: [Descendant] },
  (ctx, config: { name: string }) => {
    ctx.spawn(Descendant, undefined)
    ctx.use(Subject).rule(config.name, { value: true })
  },
)
const Plugin = defineComponent(
  { name: 'plugin', reactions: [{ component: Effect, subject: Subject }] },
  (ctx) => {
    // @ts-expect-error a declared reaction is distinct from an activation child
    ctx.spawn(Effect, { name: 'files' })
  },
)
const runtime = createLifecycleRuntime({ roots: [Plugin, Agent] })
const owner = runtime.install(Plugin, undefined)
const target = runtime.install(Agent, undefined)
const effect = runtime.react(owner, Effect, target, { name: 'files' })
void runtime.dispose(effect)
// @ts-expect-error the exact component configuration is required
runtime.react(owner, Effect, target, { name: 42 })
// @ts-expect-error endpoint handles are opaque
runtime.react(owner, Effect, {}, { name: 'files' })
