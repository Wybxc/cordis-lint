import { readFile } from 'node:fs/promises'
import { createLifecycleRuntime, defineComponent } from 'cordis-safe'
import { CommandHost, Commands, MemoryNotes, Notes, show } from '../notebook.ts'

const ImportNote = defineComponent(
  { name: 'import a text file', requires: [Commands, Notes] },
  (ctx) => {
    ctx.use(Commands).run('import', async (_, scope) => {
      const text = (await readFile(new URL('./sample-note.txt', import.meta.url), 'utf8')).trim()
      scope.use(Notes).add(text)
      return scope.use(Notes).list().join('\n')
    })
  },
)

const runtime = createLifecycleRuntime({ roots: [CommandHost, MemoryNotes, ImportNote] })
const handles = [
  runtime.install(CommandHost, undefined),
  runtime.install(MemoryNotes, undefined),
  runtime.install(ImportNote, undefined),
]
try {
  await runtime.settle()
  show('Imported', await runtime.bind(Commands).run('import', ''))
} finally {
  for (const handle of handles.reverse()) await runtime.dispose(handle)
}
