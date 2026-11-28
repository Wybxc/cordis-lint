import { mkdir } from 'node:fs/promises'
import { createServer, type IncomingMessage, type ServerResponse } from 'node:http'
import { dirname } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import { setInterval } from 'node:timers/promises'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineProtocol,
  local,
  multicast,
  multiset,
  operation,
  priorityRegister,
  withIdentity,
} from 'cordis-safe'

export interface Note {
  readonly id: number
  readonly tenant: string
  readonly text: string
}

interface HttpRequest {
  readonly payload: unknown
  readonly url: URL
}
interface HttpResponse {
  readonly status: number
  readonly body: unknown
}

type RouteKey = string | readonly [tenant: string, path: string]

function routeKey(path: string): RouteKey {
  const boundary = path.indexOf('/', 1)
  return boundary === -1 ? path : [path.slice(1, boundary), path.slice(boundary)]
}

export const HttpRoutes = defineProtocol('http routes', {
  get: callback<[route: RouteKey], HttpRequest, HttpResponse>(),
  post: callback<[route: RouteKey], HttpRequest, HttpResponse>(),
})
export const NoteEvents = defineProtocol('note events', { created: multicast<Note>() })

interface NotesOperations {
  generation(): number
  list(tenant: string): Note[]
  insert(tenant: string, text: string): Note
}

type NotePolicy = { readonly maxLength: number }
type NoteTag = string

const notesIdentity = Symbol('notes database')
const Notes = withIdentity(
  notesIdentity,
  defineProtocol('notes database', {
    generation: operation<NotesOperations['generation']>(),
    list: operation<NotesOperations['list']>(),
    insert: operation<NotesOperations['insert']>(),
    policy: priorityRegister<[tenant: string], NotePolicy>(),
    tags: multiset<[tenant: string], NoteTag>(),
  }),
)
const Search = defineProtocol('search', {
  matches: operation<(text: string, query: string) => boolean>(),
})
const Tenant = defineProtocol('tenant identity', { name: operation<() => string>() })

const Http = defineComponent({ name: 'http routes', exports: [HttpRoutes] }, (ctx) => {
  ctx.provide(HttpRoutes)
})

const Events = defineComponent({ name: 'note events', exports: [NoteEvents] }, (ctx) => {
  ctx.provide(NoteEvents)
})

interface DatabaseConfig {
  readonly filename: string
  readonly nextGeneration: () => number
  readonly onOpen?: (generation: number) => void
  readonly beforeReady?: (generation: number, signal: AbortSignal) => void | Promise<void>
  readonly onClose?: (generation: number) => void
}

interface DatabaseLease {
  readonly connection: DatabaseSync
  readonly generation: number
}

const Database = defineComponent(
  { name: 'SQLite notes', exports: [Notes] },
  (ctx, config: DatabaseConfig) => {
    function release({ connection, generation }: DatabaseLease): void {
      connection.close()
      config.onClose?.(generation)
    }

    ctx.provideAsync(Notes, {
      async acquire(signal) {
        const generation = config.nextGeneration()
        if (config.filename !== ':memory:' && config.filename !== '') {
          await mkdir(dirname(config.filename), { recursive: true })
        }
        signal.throwIfAborted()
        const connection = new DatabaseSync(config.filename)
        const lease = { connection, generation }
        try {
          connection.exec(
            'CREATE TABLE IF NOT EXISTS notes (id INTEGER PRIMARY KEY, tenant TEXT NOT NULL, text TEXT NOT NULL)',
          )
          config.onOpen?.(generation)
          await config.beforeReady?.(generation, signal)
          return lease
        } catch (error) {
          release(lease)
          throw error
        }
      },
      operations({ connection, generation }) {
        const select = connection.prepare('SELECT id, text FROM notes WHERE tenant = ? ORDER BY id')
        const insert = connection.prepare('INSERT INTO notes (tenant, text) VALUES (?, ?)')
        return {
          generation: () => generation,
          list: (tenant: string) =>
            select.all(tenant).map((row) => ({ id: Number(row.id), tenant, text: String(row.text) })),
          insert: (tenant: string, text: string) => ({
            id: Number(insert.run(tenant, text).lastInsertRowid),
            tenant,
            text,
          }),
        }
      },
      release,
    })
  },
)

export const SearchIndex = defineComponent({ name: 'optional search', exports: [Search] }, (ctx) => {
  ctx.provide(Search, {
    matches: (text: string, query: string) => text.toLowerCase().includes(query.toLowerCase()),
  })
})

export interface NotebookOptions {
  readonly path: string
  readonly tenant: string
  readonly beforeRead?: (
    database: NotesOperations,
    url: URL,
    signal: AbortSignal,
  ) => void | Promise<void>
}

export interface TenantProfileOptions {
  readonly tenant: string
  readonly maxLength?: number
  readonly priority?: number
  readonly tags?: readonly NoteTag[]
}

export const TenantProfile = defineComponent(
  { name: 'tenant note settings', requires: [Notes] },
  (ctx, config: TenantProfileOptions) => {
    const notes = ctx.use(Notes)
    if (config.maxLength !== undefined) {
      notes.policy(config.tenant, {
        value: { maxLength: config.maxLength },
        priority: config.priority ?? 0,
      })
    }
    for (const tag of config.tags ?? []) notes.tags(config.tenant, tag)
  },
)

const TenantBadge = defineComponent(
  { name: 'tenant badge', requires: [HttpRoutes, local(Tenant)] },
  (ctx, config: { readonly path: string }) => {
    ctx.use(HttpRoutes).get(routeKey(config.path + '/tenant'), (_request, scope) => ({
      status: 200,
      body: { tenant: scope.use(Tenant).name() },
    }))
  },
)

const Notebook = defineComponent(
  {
    name: 'notebook',
    requires: [HttpRoutes, Notes, NoteEvents],
    optional: [Search],
    provides: [Tenant],
    children: [TenantBadge],
  },
  (ctx, config: NotebookOptions) => {
    const routes = ctx.use(HttpRoutes)
    const key = routeKey(config.path)
    const searchable = ctx.has(Search)
    ctx.provide(Tenant, { name: () => config.tenant })
    ctx.spawn(TenantBadge, { path: config.path })

    routes.get(key, async ({ url }, scope) => {
      const database = scope.use(Notes)
      const before = database.generation()
      await config.beforeRead?.(database, url, scope.signal)
      const generation = database.generation()
      const notes = database.list(config.tenant)
      const query = url.searchParams.get('q')
      const results =
        searchable && query
          ? notes.filter((note) => scope.use(Search).matches(note.text, query))
          : notes
      return { status: 200, body: { before, generation, notes: results, searchable } }
    })

    routes.get(routeKey(config.path + '/features'), async (_request, scope) => {
      const notes = scope.use(Notes)
      const [policy, tags] = await Promise.all([notes.policy(config.tenant), notes.tags(config.tenant)])
      const counts = tags.kind === 'value' ? tags.value : []
      if (policy.kind === 'conflict') {
        return { status: 409, body: { error: 'note policy conflict', tags: counts } }
      }
      return {
        status: 200,
        body: {
          maxLength: policy.kind === 'value' ? policy.value.maxLength : null,
          tags: counts,
        },
      }
    })

    routes.post(key, async ({ payload }, scope) => {
      const value =
        typeof payload === 'object' && payload !== null && 'text' in payload ? payload.text : undefined
      if (typeof value !== 'string' || value.trim() === '') {
        return { status: 400, body: { error: 'nonempty text required' } }
      }
      const notes = scope.use(Notes)
      const policy = await notes.policy(config.tenant)
      if (policy.kind === 'conflict') {
        return { status: 409, body: { error: 'note policy conflict' } }
      }
      if (policy.kind === 'value' && value.length > policy.value.maxLength) {
        return {
          status: 422,
          body: { error: 'text exceeds tenant limit', maxLength: policy.value.maxLength },
        }
      }
      const note = notes.insert(config.tenant, value)
      await scope.use(NoteEvents).created(note)
      return { status: 201, body: note }
    })
  },
)

type WorkerState = 'started' | 'draining' | 'stopped'
export interface ObserverOptions {
  readonly beforeExit: () => void
  readonly onEvent: (note: Note) => void
  readonly onWorkerState?: (state: WorkerState) => void
  readonly flushEveryMs?: number
  readonly onFlush?: (notes: readonly Note[]) => void | Promise<void>
}

function beginWorker(config: ObserverOptions, pending: Note[]) {
  const controller = new AbortController()
  async function flush() {
    if (pending.length) await config.onFlush?.(pending.splice(0))
  }
  const done = (async () => {
    config.onWorkerState?.('started')
    try {
      for await (const _ of setInterval(config.flushEveryMs ?? 1000, undefined, {
        signal: controller.signal,
        ref: false,
      })) {
        await flush()
      }
    } catch (error) {
      if (!(controller.signal.aborted && error instanceof Error && error.name === 'AbortError')) {
        throw error
      }
    } finally {
      config.onWorkerState?.('stopped')
    }
  })()
  // Release also awaits this promise and reports any failure to the runtime.
  void done.catch(() => {})
  return { controller, done, flush }
}

const Observer = defineComponent(
  { name: 'notes observer', requires: [NoteEvents] },
  (ctx, config: ObserverOptions) => {
    const pending: Note[] = []
    ctx.acquire({
      acquire: () => {
        process.on('beforeExit', config.beforeExit)
        return config.beforeExit
      },
      release: (listener) => {
        process.off('beforeExit', listener)
      },
    })
    ctx.acquire({
      acquire: () => beginWorker(config, pending),
      release: async ({ controller, done, flush }) => {
        try {
          config.onWorkerState?.('draining')
        } finally {
          controller.abort()
          await done
          await flush()
        }
      },
    })
    ctx.use(NoteEvents).created((note) => {
      config.onEvent(note)
      if (config.onFlush) pending.push(note)
    })
  },
)

export const NoteAudit = defineComponent(
  { name: 'note audit', requires: [NoteEvents] },
  (ctx, record: (note: Note) => void | Promise<void>) => {
    ctx.use(NoteEvents).created((note) => record(note))
  },
)

export const Preview = defineComponent(
  { name: 'preview plugin', requires: [HttpRoutes] },
  (ctx, config: { readonly path: string; readonly message: string; readonly fail?: boolean }) => {
    ctx.use(HttpRoutes).get(routeKey(config.path), () => ({
      status: 200,
      body: { message: config.message },
    }))
    if (config.fail) throw new Error('Preview setup failed after route registration.')
  },
)

async function jsonBody(request: IncomingMessage): Promise<unknown> {
  const chunks: Buffer[] = []
  let size = 0
  for await (const chunk of request) {
    const bytes = Buffer.from(chunk)
    size += bytes.length
    if (size > 4096) throw new Error('Request body exceeds 4096 bytes.')
    chunks.push(bytes)
  }
  return JSON.parse(Buffer.concat(chunks).toString('utf8')) as unknown
}

function send(response: ServerResponse, status: number, body: unknown): void {
  if (response.destroyed) return
  response.writeHead(status, { 'Content-Type': 'application/json; charset=utf-8' })
  response.end(JSON.stringify(body))
}

export interface ApplicationOptions {
  readonly filename: string
  readonly notebooks: readonly NotebookOptions[]
  readonly onOpen?: DatabaseConfig['onOpen']
  readonly beforeReady?: DatabaseConfig['beforeReady']
  readonly onClose?: DatabaseConfig['onClose']
  readonly observer?: ObserverOptions
}

export function createNotesApplication(options: ApplicationOptions) {
  const runtime = createLifecycleRuntime({
    roots: [Http, Events, Database, Notebook, Observer, NoteAudit, SearchIndex, TenantProfile, Preview],
  })
  let generation = 0
  const http = runtime.install(Http, undefined)
  const events = runtime.install(Events, undefined)
  const database = runtime.install(Database, {
    filename: options.filename,
    nextGeneration: () => ++generation,
    onOpen: options.onOpen,
    beforeReady: options.beforeReady,
    onClose: options.onClose,
  })
  const notebooks = options.notebooks.map((config) => runtime.install(Notebook, config))
  const observer = options.observer ? runtime.install(Observer, options.observer) : undefined

  const server = createServer(async (request, response) => {
    const controller = new AbortController()
    request.once('aborted', () => controller.abort())
    response.once('close', () => {
      if (!response.writableEnded) controller.abort()
    })
    const method = request.method ?? 'GET'
    const url = new URL(request.url ?? '/', 'http://localhost')
    let payload: unknown
    try {
      payload = method === 'POST' ? await jsonBody(request) : undefined
    } catch {
      send(response, 400, { error: 'invalid JSON request body' })
      return
    }
    try {
      const signal = controller.signal
      if (method !== 'GET' && method !== 'POST') {
        send(response, 404, { error: 'route unavailable' })
        return
      }
      const routes = runtime.bind(HttpRoutes, { signal })
      const key = routeKey(url.pathname)
      const input = { payload, url }
      const result = await (method === 'GET' ? routes.get(key, input) : routes.post(key, input))
      if (result.kind === 'value') send(response, result.value.status, result.value.body)
      else if (result.kind === 'absent') send(response, 404, { error: 'route unavailable' })
      else send(response, 409, { error: 'route conflict' })
    } catch {
      send(response, 500, { error: 'handler failed' })
    }
  })
  return { runtime, server, http, events, database, notebooks, observer }
}
