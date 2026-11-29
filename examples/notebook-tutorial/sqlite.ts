import { mkdir } from 'node:fs/promises'
import { dirname } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import { defineComponent } from 'cordis-safe'
import { Notes } from './notebook.ts'

export interface StoreOptions {
  filename: string
  events: string[]
  opened: number
  startupGate?: { entered: PromiseWithResolvers<void>; resume: Promise<void> }
}

function openNotes(options: StoreOptions) {
  const db = new DatabaseSync(options.filename)
  try {
    db.exec('CREATE TABLE IF NOT EXISTS notes (id INTEGER PRIMARY KEY, text TEXT NOT NULL)')
    const insert = db.prepare('INSERT INTO notes (text) VALUES (?)')
    const list = db.prepare('SELECT text FROM notes ORDER BY id')
    const connection = ++options.opened
    options.events.push('open ' + connection)
    return {
      operations: {
        add(text: string) {
          insert.run(text)
        },
        list() {
          return list.all().map((row) => String(row.text))
        },
      },
      close() {
        db.close()
        options.events.push('close ' + connection)
      },
    }
  } catch (error) {
    db.close()
    throw error
  }
}

export const SQLiteNotes = defineComponent(
  { name: 'SQLite notes', exports: [Notes] },
  (ctx, options: StoreOptions) => {
    const store = ctx.acquire({
      acquire: () => openNotes(options),
      release: (store) => store.close(),
    })
    ctx.provide(Notes, store.operations)
  },
)

export const PreparedNotes = defineComponent(
  { name: 'asynchronous SQLite notes', exports: [Notes] },
  (ctx, options: StoreOptions) => {
    ctx.start(async (startup) => {
      const store = await startup.acquire({
        async acquire(signal) {
          const gate = options.startupGate
          if (gate) {
            gate.entered.resolve()
            await gate.resume
          }
          signal.throwIfAborted()
          await mkdir(dirname(options.filename), { recursive: true })
          signal.throwIfAborted()
          return openNotes(options)
        },
        release: (store) => store.close(),
      })
      startup.provide(Notes, store.operations)
    })
  },
)
