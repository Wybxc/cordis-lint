import { mkdtemp, rm } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { createLifecycleRuntime } from 'cordis-safe'
import { CommandHost, Commands, Notebook, show } from './notebook.ts'
import { SQLiteNotes } from './sqlite.ts'

const directory = await mkdtemp(join(tmpdir(), 'cordis-notebook-'))
const options = { filename: join(directory, 'notes.sqlite'), events: [], opened: 0 }
const runtime = createLifecycleRuntime({ roots: [CommandHost, Notebook, SQLiteNotes] })
const host = runtime.install(CommandHost, undefined)
const notebook = runtime.install(Notebook, undefined)
let storage = runtime.install(SQLiteNotes, options)

try {
  await runtime.settle()
  const commands = runtime.bind(Commands)
  await commands.run('add', 'Saved to SQLite')
  await runtime.dispose(storage)
  show('With storage removed', await commands.run('list', ''))

  storage = runtime.install(SQLiteNotes, options)
  await runtime.settle()
  show('After reopening the file', await commands.run('list', ''))
} finally {
  await runtime.dispose(storage)
  await runtime.dispose(notebook)
  await runtime.dispose(host)
  await rm(directory, { recursive: true, force: true })
}
show('Connections', options.events)
