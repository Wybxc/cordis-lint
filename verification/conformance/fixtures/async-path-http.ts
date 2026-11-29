import { DatabaseSync } from 'node:sqlite'
import { callback, defineComponent, defineRealm, defineService, operation } from 'cordis-safe'

export const Realm = defineRealm('branching export witness')
export const Http = defineService('branching export HTTP', {
  get: callback<[path: string], boolean, string>(),
})
export const Notes = defineService('branching export SQLite', {
  read: operation<(full: boolean) => string>(),
})
export const enteredTrue = Promise.withResolvers<string>()
export const enteredFalse = Promise.withResolvers<string>()
export const releaseTrue = Promise.withResolvers<void>()
export const releaseFalse = Promise.withResolvers<void>()

export const Router = defineComponent(
  { name: 'branching export router', exports: [Http], maxEffects: 1 },
  (ctx) => {
    ctx.provide(Http)
  },
)

export const Store = defineComponent(
  { name: 'branching export SQLite store', exports: [Notes], maxEffects: 2 },
  (ctx, { filename, closed }: { filename: string; closed(): void }) => {
    const db = ctx.acquire({
      acquire() {
        const database = new DatabaseSync(filename)
        database.exec(
          'CREATE TABLE IF NOT EXISTS report (full INTEGER PRIMARY KEY, body TEXT NOT NULL)',
        )
        database.exec('DELETE FROM report')
        const insert = database.prepare('INSERT INTO report VALUES (?, ?)')
        insert.run(1, 'full SQLite report')
        insert.run(0, 'summary SQLite report')
        return database
      },
      release(database) {
        database.close()
        closed()
      },
    })
    const report = db.prepare('SELECT body FROM report WHERE full = ?')
    ctx.provide(Notes, { read: (full) => String(report.get(full ? 1 : 0)?.body) })
  },
)

export const Exporter = defineComponent(
  { name: 'branching HTTP export', requires: [Http, Notes], maxEffects: 1 },
  (ctx) => {
    ctx.use(Http).get('/report', (full, scope) => {
      const borrowed = scope
      const methods = { fork: borrowed.withScope }
      const { fork: execute } = methods
      const relay = async (begin: typeof execute, body: (child: typeof scope) => Promise<string>) =>
        await begin(body)
      const render = async (child: typeof scope) => {
        const notes = child.use(Notes)
        if (full) {
          enteredTrue.resolve(notes.read(true))
          await releaseTrue.promise
          return notes.read(true)
        }
        enteredFalse.resolve(notes.read(false))
        await releaseFalse.promise
        return notes.read(false)
      }
      if (full) {
        return relay(execute, render)
      }
      return relay(execute, render)
    })
  },
)
