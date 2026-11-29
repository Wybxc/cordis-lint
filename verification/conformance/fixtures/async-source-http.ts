import { DatabaseSync } from 'node:sqlite'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineRealm,
  defineService,
  operation,
} from 'cordis-safe'

export { createLifecycleRuntime as runtimeIdentity }

export const Tenant = defineRealm('source work witness')
export const Http = defineService('http', {
  get: callback<[path: string], null, string>(),
})
export const Notes = defineService('notes', { read: operation<() => string>() })
export const entered = Promise.withResolvers<string>()
export const release = Promise.withResolvers<void>()
export const healthEntered = Promise.withResolvers<void>()
export const healthRelease = Promise.withResolvers<void>()

export const Router = defineComponent({ name: 'http router', exports: [Http] }, (ctx) => {
  ctx.provide(Http)
})

export const Store = defineComponent(
  { name: 'sqlite source', exports: [Notes] },
  (ctx, { filename, closed }: { filename: string; closed(): void }) => {
    const db = ctx.acquire({
      acquire() {
        const database = new DatabaseSync(filename)
        database.exec('CREATE TABLE IF NOT EXISTS notes (body TEXT NOT NULL)')
        database.exec('DELETE FROM notes')
        database.prepare('INSERT INTO notes VALUES (?)').run('sealed SQLite export')
        return database
      },
      release(database) {
        database.close()
        closed()
      },
    })
    const read = db.prepare('SELECT body FROM notes')
    ctx.provide(Notes, { read: () => String(read.get()?.body) })
  },
)

export const Exporter = defineComponent({ name: 'http export', requires: [Http, Notes] }, (ctx) => {
  ctx.use(Http).get('/report', (_, scope) => {
    const borrowed = scope
    const fork = borrowed.withScope
    const execute = fork
    return execute(async (child) => {
      const notes = child.use(Notes)
      entered.resolve(notes.read())
      await release.promise
      return notes.read()
    })
  })
})

export const Health = defineComponent({ name: 'http health', requires: [Http] }, (ctx) => {
  ctx.use(Http).get('/health', (_, scope) => {
    const fork = scope.withScope
    return fork(async () => {
      healthEntered.resolve()
      await healthRelease.promise
      return 'healthy'
    })
  })
})
