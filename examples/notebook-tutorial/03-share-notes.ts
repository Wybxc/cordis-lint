import { createLifecycleRuntime } from 'cordis-safe'
import { CommandHost, Commands, MemoryNotes, Notebook, show } from './notebook.ts'

const runtime = createLifecycleRuntime({ roots: [CommandHost, Notebook, MemoryNotes] })
const host = runtime.install(CommandHost, undefined)
const notebook = runtime.install(Notebook, undefined)
const commands = runtime.bind(Commands)

try {
  await runtime.settle()
  show('Before storage', await commands.run('list', ''))

  const storage = runtime.install(MemoryNotes, undefined)
  try {
    await runtime.settle()
    await commands.run('add', 'Learn Cordis')
    await commands.run('add', 'Write a plugin')
    show('List', await commands.run('list', ''))
  } finally {
    await runtime.dispose(storage)
  }
} finally {
  await runtime.dispose(notebook)
  await runtime.dispose(host)
}
