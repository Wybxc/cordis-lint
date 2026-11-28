import { once } from 'node:events'
import { mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { createNotesApplication } from './app.ts'

const scratch =
  process.env.NOTES_DB === undefined ? mkdtempSync(join(tmpdir(), 'cordis-notes-')) : undefined
const filename = process.env.NOTES_DB ?? join(scratch!, 'notes.sqlite')
const app = createNotesApplication({
  filename,
  notebooks: [
    { path: '/alpha/notes', tenant: 'alpha' },
    { path: '/beta/notes', tenant: 'beta' },
  ],
  observer: {
    beforeExit() {},
    onEvent() {},
    onFlush(notes) {
      console.log('Indexed:', notes.map((note) => note.tenant + '/' + note.id).join(', '))
    },
  },
})
await app.runtime.settle()
app.server.listen(4174, '127.0.0.1')
await once(app.server, 'listening')
console.log('Notes are served at http://127.0.0.1:4174/alpha/notes and /beta/notes.')

async function stop(): Promise<void> {
  const closed = once(app.server, 'close')
  app.server.close()
  await closed
  for (const handle of [...app.notebooks, app.observer!, app.database, app.events, app.http]) {
    await app.runtime.dispose(handle)
  }
  if (scratch) rmSync(scratch, { recursive: true, force: true })
}

let stopping = false
function shutdown(): void {
  if (stopping) return
  stopping = true
  void stop().catch((error) => {
    console.error(error)
    process.exitCode = 1
  })
}

process.once('SIGINT', shutdown)
process.once('SIGTERM', shutdown)
