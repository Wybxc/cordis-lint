import { realpath } from 'node:fs/promises'
import { basename, dirname, isAbsolute, join, relative, resolve, sep } from 'node:path'
import { parseArgs } from 'node:util'
import { createManagedHarness } from './app.ts'
import { digester, reader } from './domain.ts'

async function main() {
  const { values, positionals } = parseArgs({
    allowPositionals: true,
    options: {
      workspace: { type: 'string' },
      database: { type: 'string' },
      session: { type: 'string', default: 'default' },
      native: { type: 'boolean' },
      history: { type: 'boolean' },
      catalog: { type: 'boolean' },
      help: { type: 'boolean', short: 'h' },
    },
  })
  if (values.help) {
    console.log(
      'Usage: start --workspace DIRECTORY [--database FILE] [--session NAME] [--native] ' +
        '(read FILE | digest FILE | --catalog | --history)',
    )
    return
  }
  if (!values.workspace) throw new Error('Supply a workspace directory with --workspace.')
  if ((values.history || values.catalog) && positionals.length > 0) {
    throw new Error('Choose either a tool prompt or an inspection flag.')
  }
  if (
    (values.history && values.catalog) ||
    (!values.history && !values.catalog && !positionals.length)
  ) {
    throw new Error('Choose a tool prompt, --history, or --catalog.')
  }

  const filesystem = await realpath(values.workspace)
  let database = ':memory:'
  if (values.database) {
    const requested = resolve(values.database)
    database = join(await realpath(dirname(requested)), basename(requested))
    const databaseRelative = relative(filesystem, database)
    if (
      !isAbsolute(databaseRelative) &&
      databaseRelative !== '..' &&
      !databaseRelative.startsWith('..' + sep)
    ) {
      throw new Error('Keep the SQLite session database outside the tool workspace.')
    }
  }
  const create = values.native
    ? (await import('./native.ts')).createNativeHarness
    : createManagedHarness
  const agent = await create({ filesystem, database, actions: [] })
  const unmount: (() => Promise<void>)[] = []
  try {
    if (values.history) {
      console.log(JSON.stringify(await agent.history(values.session), null, 2))
      return
    }
    for (const tool of [reader, digester]) {
      unmount.push(await agent.mount(tool))
      unmount.push(await agent.rule(tool.name, { allow: true, byteLimit: 64 * 1024 }, 1))
    }
    if (values.catalog) console.log(JSON.stringify(await agent.catalog(), null, 2))
    else console.log(JSON.stringify(await agent.run(values.session, positionals.join(' ')), null, 2))
  } finally {
    try {
      for (const dispose of unmount.reverse()) await dispose()
    } finally {
      await agent.close()
    }
  }
}

try {
  await main()
} catch (error) {
  console.error(error instanceof Error ? error.message : String(error))
  process.exitCode = 1
}
