import { createLifecycleRuntime, defineComponent, defineService, priorityRegister } from 'cordis-safe'
import { CommandHost, Commands, Help, MemoryNotes, Notes, show } from './notebook.ts'

const Limits = defineService('notebook policy', {
  maxLength: priorityRegister<[], number>(),
})

const PolicyHost = defineComponent({ name: 'policy host', exports: [Limits] }, (ctx) => {
  ctx.provide(Limits)
})

const Limit = defineComponent(
  { name: 'length policy', requires: [Limits] },
  (ctx, { value, priority }: { value: number; priority: number }) => {
    ctx.use(Limits).maxLength({ value, priority })
  },
)

const EnforceLimit = defineComponent(
  { name: 'limited add command', requires: [Commands, Notes, Limits] },
  (ctx) => {
    ctx.use(Commands).run('add', async (text, scope) => {
      const maximum = await scope.use(Limits).maxLength()
      if (maximum.kind !== 'value') return 'No unique length policy.'
      if (text.length > maximum.value) return 'Maximum note length is ' + maximum.value + '.'
      scope.use(Notes).add(text)
      return 'Note added.'
    })
  },
)

const runtime = createLifecycleRuntime({
  roots: [CommandHost, Help, MemoryNotes, PolicyHost, Limit, EnforceLimit],
})
const handles = [
  runtime.install(CommandHost, undefined),
  runtime.install(Help, undefined),
  runtime.install(MemoryNotes, undefined),
  runtime.install(PolicyHost, undefined),
  runtime.install(Limit, { value: 20, priority: 0 }),
  runtime.install(EnforceLimit, undefined),
]

try {
  const commands = runtime.bind(Commands)
  const policy = runtime.bind(Limits)
  const secondHelp = runtime.install(Help, undefined)
  handles.push(secondHelp)
  await runtime.settle()
  show('Two help plugins', await commands.run('help', ''))

  await runtime.dispose(secondHelp)
  show('One help plugin', await commands.run('help', ''))

  const override = runtime.install(Limit, { value: 5, priority: 1 })
  handles.push(override)
  await runtime.settle()
  show('Limit with override', await policy.maxLength())
  show('Add with override', await commands.run('add', 'Learn Cordis'))

  await runtime.dispose(override)
  show('Limit after unloading override', await policy.maxLength())
  show('Add after unloading override', await commands.run('add', 'Learn Cordis'))
} finally {
  for (const handle of handles.reverse()) await runtime.dispose(handle)
}
