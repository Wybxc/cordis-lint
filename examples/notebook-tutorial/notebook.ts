import { callback, defineComponent, defineService, operation } from 'cordis-safe'

export const Commands = defineService('commands', {
  run: callback<[name: string], string, string>(),
})

export const CommandHost = defineComponent({ name: 'command host', exports: [Commands] }, (ctx) => {
  ctx.provide(Commands)
})

export const Help = defineComponent({ name: 'help', requires: [Commands] }, (ctx) => {
  ctx.use(Commands).run('help', () => 'Available commands: help')
})

export const Notes = defineService('notes', {
  add: operation<(text: string) => void>(),
  list: operation<() => string[]>(),
})

export const MemoryNotes = defineComponent({ name: 'memory notes', exports: [Notes] }, (ctx) => {
  const notes: string[] = []
  ctx.provide(Notes, {
    add(text) {
      notes.push(text)
    },
    list() {
      return [...notes]
    },
  })
})

export const Notebook = defineComponent(
  { name: 'notebook commands', requires: [Commands, Notes] },
  (ctx) => {
    const commands = ctx.use(Commands)
    commands.run('add', (text, scope) => {
      scope.use(Notes).add(text)
      return 'Note added.'
    })
    commands.run('list', (_, scope) => scope.use(Notes).list().join('\n'))
  },
)

export function show(label: string, value: unknown): void {
  console.log(label, JSON.stringify(value))
}
