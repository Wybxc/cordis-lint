import { callback, createLifecycleRuntime, defineComponent, defineService } from 'cordis-safe'

const Commands = defineService('commands', {
  run: callback<[name: string], string, string>(),
})

const CommandHost = defineComponent({ name: 'command host', exports: [Commands] }, (ctx) => {
  ctx.provide(Commands)
})

const Help = defineComponent({ name: 'help', requires: [Commands] }, (ctx) => {
  ctx.use(Commands).run('help', () => 'Available commands: help')
})

const runtime = createLifecycleRuntime({ roots: [CommandHost, Help] })
const host = runtime.install(CommandHost, undefined)
const help = runtime.install(Help, undefined)

try {
  await runtime.settle()
  const commands = runtime.bind(Commands)
  console.log(JSON.stringify(await commands.run('help', '')))
  await runtime.dispose(help)
  console.log(JSON.stringify(await commands.run('help', '')))
} finally {
  await runtime.dispose(help)
  await runtime.dispose(host)
}
