import { mkdtemp, rm } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { createLifecycleRuntime } from 'cordis-safe'
import { CommandHost, Commands, Notebook, show } from './notebook.ts'
import { PreparedNotes } from './sqlite.ts'

const directory = await mkdtemp(join(tmpdir(), 'cordis-notebook-'))
const entered = Promise.withResolvers<void>()
const resume = Promise.withResolvers<void>()
const options = {
  filename: join(directory, 'data', 'notes.sqlite'),
  events: [],
  opened: 0,
  startupGate: { entered, resume: resume.promise },
}
const runtime = createLifecycleRuntime({ roots: [CommandHost, Notebook, PreparedNotes] })
const handles = [
  runtime.install(CommandHost, undefined),
  runtime.install(Notebook, undefined),
  runtime.install(PreparedNotes, options),
]

try {
  const commands = runtime.bind(Commands)
  await entered.promise
  show('While opening storage', await commands.run('list', ''))

  resume.resolve()
  await runtime.settle()
  await commands.run('add', 'Ready after startup')
  show('After startup', await commands.run('list', ''))
} finally {
  resume.resolve()
  for (const handle of handles.reverse()) await runtime.dispose(handle)
  await rm(directory, { recursive: true, force: true })
}
show('Connections', options.events)
