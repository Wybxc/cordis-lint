import { mkdtemp, rm } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { setImmediate as nextTurn } from 'node:timers/promises'
import { createLifecycleRuntime, defineComponent } from 'cordis-safe'
import { CommandHost, Commands, Notebook, Notes, show } from './notebook.ts'
import { PreparedNotes } from './sqlite.ts'

const entered = Promise.withResolvers<void>()
const resume = Promise.withResolvers<void>()
const Preview = defineComponent({ name: 'held preview', requires: [Commands, Notes] }, (ctx) => {
  ctx.use(Commands).run('preview', async (_, scope) => {
    const notes = scope.use(Notes)
    const before = notes.list()
    entered.resolve()
    await resume.promise
    const after = notes.list()
    return before.join(', ') + ' -> ' + after.join(', ')
  })
})

const directory = await mkdtemp(join(tmpdir(), 'cordis-notebook-'))
const options = { filename: join(directory, 'data', 'notes.sqlite'), events: [], opened: 0 }
const runtime = createLifecycleRuntime({ roots: [CommandHost, Notebook, PreparedNotes, Preview] })
const host = runtime.install(CommandHost, undefined)
const storage = runtime.install(PreparedNotes, options)
const notebook = runtime.install(Notebook, undefined)
const preview = runtime.install(Preview, undefined)
const commands = runtime.bind(Commands)
let held: ReturnType<typeof commands.run> | undefined

try {
  await runtime.settle()
  await commands.run('add', 'Before restart')
  held = commands.run('preview', '')
  await Promise.race([entered.promise, held])

  const restarting = runtime.restart(storage)
  let drained = false
  const drain = runtime.drainRetired().then(() => {
    drained = true
  })
  show('New request during restart', await commands.run('list', ''))
  await nextTurn()
  show('While the old preview waits', { drained, connections: options.events })

  resume.resolve()
  show('Admitted preview', await held)
  await restarting
  await drain
  show('After restart', await commands.run('list', ''))
  show('Connections', options.events)
} finally {
  resume.resolve()
  await Promise.allSettled([held])
  for (const handle of [preview, notebook, storage, host]) await runtime.dispose(handle)
  await rm(directory, { recursive: true, force: true })
}
