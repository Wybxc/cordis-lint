import { callback, defineComponent, defineService, operation, type JsonValue } from 'cordis-safe'
import { WorkerResource, type WorkerOperations } from 'cordis-safe/worker'

interface MemoryRow {
  readonly id: string
  readonly content: string
  readonly metadata: unknown
}

export const Memory = defineService('Prime Memory worker backend', {
  size: operation<() => Promise<number>>(),
  getByIds: operation<(ids: readonly string[]) => Promise<readonly MemoryRow[]>>(),
  patchMetadata: operation<(id: string, metadata: JsonValue) => Promise<boolean>>(),
})

type Method = 'allLite' | 'size' | 'getByIds' | 'patchMetadata'

function connect(worker: WorkerOperations) {
  let nextId = 1
  let tail = Promise.resolve()
  return function request(method: Method, args: readonly JsonValue[], owner: AbortSignal) {
    const signal = AbortSignal.any([owner, AbortSignal.timeout(5_000)])
    // A single receiver serializes this backend's requests. Cancellation leaves later
    // calls free to skip any reply for an ID they did not issue.
    const result = tail.then(async () => {
      signal.throwIfAborted()
      const id = nextId++
      worker.postMessage({ id, method, args })
      while (true) {
        const message = await worker.receive(signal)
        if (message.kind === 'exit')
          throw message.status.error ?? new Error('Prime Memory Worker exited.')
        const { value } = message
        if (typeof value !== 'object' || value === null)
          throw new Error('Invalid Prime Memory Worker reply.')
        if ('type' in value && value.type === 'fatal') {
          throw new Error('error' in value ? String(value.error) : 'Prime Memory Worker failed.')
        }
        if (!('id' in value) || value.id !== id) continue
        if (!('ok' in value) || value.ok !== true) {
          throw new Error(
            'error' in value ? String(value.error) : 'Prime Memory Worker request failed.',
          )
        }
        return 'value' in value ? value.value : undefined
      }
    })
    tail = result.then(
      () => {},
      () => {},
    )
    return result
  }
}

function row(value: unknown): MemoryRow {
  if (
    typeof value !== 'object' ||
    value === null ||
    !('id' in value) ||
    typeof value.id !== 'string' ||
    !('content' in value) ||
    typeof value.content !== 'string' ||
    !('metadata' in value)
  ) {
    throw new Error('Invalid Prime Memory row.')
  }
  return { id: value.id, content: value.content, metadata: value.metadata }
}

interface PrimeMemoryConfig {
  readonly driver: {
    acquire(signal: AbortSignal): WorkerOperations
    release(worker: WorkerOperations): Promise<void>
  }
  prepare(): Promise<void>
}

export const PrimeMemory = defineComponent(
  { name: 'managed Prime Memory startup', exports: [Memory], resources: [WorkerResource] },
  (ctx, config: PrimeMemoryConfig) => {
    ctx.start(async (startup) => {
      const worker = await startup.acquire(config.driver)
      const request = connect(worker)
      // Match the published backend's readiness probe before the next startup await.
      await request('allLite', [1, 0], startup.signal)
      await config.prepare()
      startup.provide(Memory, {
        size: startup.implement(async (scope) => {
          const result = await request('size', [], scope.signal)
          if (typeof result !== 'number') throw new Error('Invalid Prime Memory size.')
          return result
        }),
        getByIds: startup.implement(async (scope, ids) => {
          if (ids.length === 0) return []
          const records = await request('getByIds', [ids], scope.signal)
          if (!Array.isArray(records)) throw new Error('Invalid Prime Memory rows.')
          return records.map(row)
        }),
        patchMetadata: startup.implement(async (scope, id, metadata) => {
          const result = await request('patchMetadata', [id, metadata], scope.signal)
          if (typeof result !== 'boolean') throw new Error('Invalid Prime Memory patch result.')
          return result
        }),
      })
    })
  },
)

type MemoryRequest =
  | { readonly kind: 'size' }
  | { readonly kind: 'get'; readonly ids: readonly string[] }
  | { readonly kind: 'patch'; readonly id: string; readonly metadata: JsonValue }

export const MemoryQueries = defineService('Prime Memory backend queries', {
  request: callback<[], MemoryRequest, number | readonly MemoryRow[] | boolean>(),
})

export const QueryProvider = defineComponent(
  { name: 'query lane', exports: [MemoryQueries] },
  (ctx) => {
    ctx.provide(MemoryQueries)
  },
)

export const QueryGateway = defineComponent(
  { name: 'query gateway', requires: [MemoryQueries, Memory] },
  (ctx) => {
    ctx.use(MemoryQueries).request((request, scope) => {
      const memory = scope.use(Memory)
      if (request.kind === 'size') return memory.size()
      if (request.kind === 'get') return memory.getByIds(request.ids)
      return memory.patchMetadata(request.id, request.metadata)
    })
  },
)
