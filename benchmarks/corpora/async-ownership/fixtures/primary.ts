import { open, type FileHandle } from 'node:fs/promises'
import { DatabaseSync } from 'node:sqlite'
import { callback, defineComponent, defineService, operation, type CallScope } from 'cordis-safe'

export const Routes = defineService('archive routing', { get: callback<[string], null, string>() })
const Notes = defineService('archive notes', { read: operation<() => string>() })
const Artifact = defineService('archive file', { write: operation<(text: string) => Promise<void>>() })
type OwnerScope = CallScope<typeof Routes | typeof Notes, typeof Artifact>
type Deferred<T> = { promise: Promise<T>; resolve(value: T): void }
type Gate = Deferred<void>

export interface RunState {
  path: string
  body: Gate
  acquired: Gate
  releasing: Gate
  release: Gate
  lateDone: Deferred<unknown>
  invokeLate?: () => void
  file?: FileHandle
  events: string[]
}

export const Router = defineComponent({ name: 'archive router', exports: [Routes] }, (ctx) => {
  ctx.provide(Routes)
})

export const Store = defineComponent(
  { name: 'archive sqlite', exports: [Notes] },
  (ctx, state: RunState) => {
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

async function archive(leaf: OwnerScope, state: RunState) {
  const text = leaf.use(Notes).read()
  const file = await leaf.acquire(Artifact, {
    async acquire() {
      const handle = await open(state.path, 'wx+')
      state.file = handle
      return { write: (text: string) => handle.writeFile(text) }
    },
    async release() {
      state.events.push('file releasing')
      state.releasing.resolve()
      await state.release.promise
      await state.file!.close()
      state.events.push('file closed')
    },
  })
  await file.write(text)
  state.events.push('file written')
  state.acquired.resolve()
  await state.body.promise
  state.events.push('body done')
  return text
}

export const Exporter = defineComponent(
  { name: 'archive exporter', requires: [Routes, Notes], resources: [Artifact] },
  (ctx, state: RunState) => {
    const routes = ctx.use(Routes)
    routes.get('/managed-returned', (_, scope) => {
      return scope.withScope((outer) => outer.withScope((leaf) => archive(leaf, state)))
    })
    routes.get('/managed-discarded-alias', (_, scope) => {
      const borrowed = scope
      const { withScope: fork } = borrowed
      void fork((outer) => {
        const inner = outer.withScope
        void inner((leaf) => archive(leaf, state))
      })
      return 'queued archive'
    })
    routes.get('/managed-discarded-helper', (_, scope) => {
      const { withScope: begin } = scope
      const forward = (fork: OwnerScope['withScope'], child: (scope: OwnerScope) => void) => fork(child)
      const send = forward
      void send(begin, (outer) => {
        void outer.withScope((leaf) => archive(leaf, state))
      })
      return 'queued archive'
    })
    routes.get('/native-returned', (_, scope) => {
      const borrow = scope.use
      return Promise.resolve().then(() => borrow(Notes).read())
    })
    routes.get('/decoy-late', (_, scope) => {
      const borrowed = {
        withScope(body: (child: OwnerScope) => void) {
          state.invokeLate = () => body(scope)
          return Promise.resolve()
        },
      }
      const { withScope: fork } = borrowed
      void fork((child) => {
        try {
          state.lateDone.resolve(child.use(Notes).read())
        } catch (error) {
          state.lateDone.resolve(error)
        }
      })
      return 'decoy returned'
    })
    routes.get('/detached-late', (_, scope) => {
      const { use: borrow } = scope
      void state.body.promise.then(() => {
        try {
          state.lateDone.resolve(borrow(Notes).read())
        } catch (error) {
          state.lateDone.resolve(error)
        }
      })
      return 'detached returned'
    })
    routes.get('/microtask-revoked', (_, scope) => {
      const { use: borrow } = scope
      const later = () => {
        try {
          state.lateDone.resolve(borrow(Notes).read())
        } catch (error) {
          state.lateDone.resolve(error)
        }
      }
      queueMicrotask(later)
      return 'scheduled microtask'
    })
  },
)
