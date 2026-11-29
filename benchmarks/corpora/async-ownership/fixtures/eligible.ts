import { DatabaseSync } from 'node:sqlite'
import { callback, defineComponent, defineService, operation } from 'cordis-safe'
export const Routes = defineService('source eligible routes', {
  get: callback<[string], null, string>(),
})
const Notes = defineService('source eligible notes', { read: operation<() => string>() })
export const Router = defineComponent({ name: 'eligible router', exports: [Routes] }, (ctx) => {
  ctx.provide(Routes)
})
export const Store = defineComponent(
  { name: 'eligible SQLite', exports: [Notes] },
  (ctx, state: { events: string[] }) => {
    const database = ctx.acquire({
      acquire() {
        const db = new DatabaseSync(':memory:')
        db.exec("CREATE TABLE note (body TEXT); INSERT INTO note VALUES ('hello archive')")
        return db
      },
      release(db) {
        db.close()
        state.events.push('sqlite closed')
      },
    })
    const query = database.prepare('SELECT body FROM note')
    ctx.provide(Notes, { read: () => String(query.get()?.body) })
  },
)
export const Exporter = defineComponent(
  { name: 'source eligible archive', requires: [Routes, Notes], maxEffects: 1 },
  (ctx) => {
    ctx.use(Routes).get('/eligible-record-helper', async (_, scope) => {
      const methods = { fork: scope.withScope }
      const { fork: launch } = methods
      const submit = async (run: typeof launch) => await run((child) => child.use(Notes).read())
      return await submit(launch)
    })
  },
)
