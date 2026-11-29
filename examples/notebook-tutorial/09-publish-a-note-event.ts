import { createLifecycleRuntime, defineComponent, defineService, multicast, select } from 'cordis-safe'
import { CommandHost, Commands, MemoryNotes, Notes, show } from './notebook.ts'

const NoteEvents = defineService('note events', {
  created: multicast<string>(),
})
const Listen = select(NoteEvents, { activate: ['created'] })
const Publish = select(NoteEvents, { invoke: ['created'] })

const EventHost = defineComponent({ name: 'event host', exports: [NoteEvents] }, (ctx) => {
  ctx.provide(NoteEvents)
})

const AnnouncingNotebook = defineComponent(
  { name: 'announcing add command', requires: [Commands, Notes, Publish] },
  (ctx) => {
    ctx.use(Commands).run('add', async (text, scope) => {
      scope.use(Notes).add(text)
      const emission = await scope.use(Publish).created(text)
      return emission.kind === 'delivered'
        ? 'Notified ' + emission.fulfilled + ' listeners.'
        : 'No listeners.'
    })
  },
)

const Observer = defineComponent(
  { name: 'note observer', requires: [Listen] },
  (ctx, { label, notices }: { label: string; notices: string[] }) => {
    ctx.use(Listen).created((note) => {
      notices.push(label + ': ' + note)
    })
  },
)

const notices: string[] = []
const runtime = createLifecycleRuntime({
  roots: [CommandHost, MemoryNotes, EventHost, AnnouncingNotebook, Observer],
})
const handles = [
  runtime.install(CommandHost, undefined),
  runtime.install(MemoryNotes, undefined),
  runtime.install(EventHost, undefined),
  runtime.install(AnnouncingNotebook, undefined),
]
const first = runtime.install(Observer, { label: 'first', notices })
handles.push(first, runtime.install(Observer, { label: 'second', notices }))

try {
  await runtime.settle()
  const commands = runtime.bind(Commands)
  show('First add', await commands.run('add', 'Learn Cordis'))
  await runtime.dispose(first)
  show('Second add', await commands.run('add', 'Write a plugin'))
  show('Delivered notes', notices)
} finally {
  for (const handle of handles.reverse()) await runtime.dispose(handle)
}
