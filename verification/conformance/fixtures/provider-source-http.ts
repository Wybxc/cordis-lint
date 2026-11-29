import { DatabaseSync } from 'node:sqlite'
import { callback, defineComponent, defineRealm, defineService, operation } from 'cordis-safe'

export const Realm = defineRealm('provider scope source witness')
export const Http = defineService('provider source HTTP', {
  get: callback<[path: string], boolean, string>(),
})
export const Storage = defineService('provider source SQLite storage', {
  read: operation<() => string>(),
})
export const Notes = defineService('provider source notes', {
  read: operation<(hold: boolean) => Promise<string>>(),
})
export const enteredOld = Promise.withResolvers<string>()
export const releaseOld = Promise.withResolvers<void>()

export const Router = defineComponent(
  { name: 'provider source router', exports: [Http], maxEffects: 1 },
  (ctx) => {
    ctx.provide(Http)
  },
)

export const SQLite = defineComponent(
  { name: 'provider source SQLite', exports: [Storage], maxEffects: 2 },
  (ctx, { filename, label, closed }: { filename: string; label: string; closed(): void }) => {
    const db = ctx.acquire({
      acquire() {
        const database = new DatabaseSync(filename)
        database.exec('CREATE TABLE report (body TEXT NOT NULL)')
        database.prepare('INSERT INTO report VALUES (?)').run(label)
        return database
      },
      release(database) {
        database.close()
        closed()
      },
    })
    const report = db.prepare('SELECT body FROM report')
    ctx.provide(Storage, { read: () => String(report.get()?.body) })
  },
)

export const Store = defineComponent(
  { name: 'provider source store', requires: [Storage], exports: [Notes], maxEffects: 1 },
  (ctx) => {
    ctx.provide(Notes, {
      read: ctx.implement(async (scope, hold) => {
        const borrowed = scope
        const methods = { fork: borrowed.withScope }
        const { fork: execute } = methods
        const relay = async (begin: typeof execute, body: (child: typeof scope) => Promise<string>) =>
          await begin(body)
        const render = async (child: typeof scope) => {
          const storage = child.use(Storage)
          const before = storage.read()
          if (hold) {
            enteredOld.resolve(before)
            await releaseOld.promise
          }
          return before + ' / ' + storage.read()
        }
        if (hold) {
          return await relay(execute, render)
        }
        return await relay(execute, render)
      }),
    })
  },
)

export const Exporter = defineComponent(
  { name: 'provider source exporter', requires: [Http, Notes], maxEffects: 1 },
  (ctx) => {
    ctx.use(Http).get('/report', (hold, scope) => scope.use(Notes).read(hold))
  },
)
