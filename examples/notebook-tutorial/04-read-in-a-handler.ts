import { setImmediate as nextTurn } from 'node:timers/promises'
import { createLifecycleRuntime, defineComponent } from 'cordis-safe'
import { CommandHost, Commands, MemoryNotes, Notebook, Notes, show } from './notebook.ts'

const Preview = defineComponent({ name: 'preview', requires: [Commands, Notes] }, (ctx) => {
  ctx.use(Commands).run('preview', async (heading, scope) => {
    await nextTurn()
    const notes = scope.use(Notes).list()
    return heading + '\n' + notes.map((note) => '- ' + note).join('\n')
  })
})

const runtime = createLifecycleRuntime({ roots: [CommandHost, Notebook, MemoryNotes, Preview] })
const handles = [
  runtime.install(CommandHost, undefined),
  runtime.install(MemoryNotes, undefined),
  runtime.install(Notebook, undefined),
  runtime.install(Preview, undefined),
]

try {
  await runtime.settle()
  const commands = runtime.bind(Commands)
  await commands.run('add', 'Learn Cordis')
  show('First preview', await commands.run('preview', 'Notebook'))
  await commands.run('add', 'Write a plugin')
  show('Second preview', await commands.run('preview', 'Notebook'))
} finally {
  for (const handle of handles.reverse()) await runtime.dispose(handle)
}
