import { addAbortListener } from 'node:events'
import { fileURLToPath, URL as NodeURL } from 'node:url'
import { types } from 'node:util'
import { Worker } from 'node:worker_threads'
import type { JsonValue } from '../model/program.js'
import type { ActivationResourceDriver } from './definitions.js'
import { normalizeJson } from './json-data.js'
import { interruptible } from './resource-driver.js'
import { defineService, operation, ownData } from './service-protocol.js'

export interface WorkerDriverOptions {
  readonly data?: JsonValue
}

export interface WorkerExit {
  readonly code: number
  readonly error?: Error
}

export type WorkerMessage =
  | { readonly kind: 'message'; readonly value: unknown }
  | { readonly kind: 'exit'; readonly status: WorkerExit }

export interface WorkerOperations {
  threadId(): number
  postMessage(value: JsonValue): void
  receive(signal: AbortSignal): Promise<WorkerMessage>
  wait(signal: AbortSignal): Promise<WorkerExit>
}

export const WorkerResource = defineService('managed worker thread', {
  threadId: operation<WorkerOperations['threadId']>(),
  postMessage: operation<WorkerOperations['postMessage']>(),
  receive: operation<WorkerOperations['receive']>(),
  wait: operation<WorkerOperations['wait']>(),
})

type Notice = WorkerMessage | { readonly kind: 'message-error'; readonly cause: Error }

const urlHref = Object.getOwnPropertyDescriptor(NodeURL.prototype, 'href')!.get!
function scriptPath(script: string | URL): string | URL {
  if (typeof script === 'string' && script.length > 0) return script
  if (!script || typeof script !== 'object' || types.isProxy(script)) {
    throw new TypeError('Expected a Worker module path or file URL.')
  }
  const filename = new NodeURL(urlHref.call(script) as string)
  fileURLToPath(filename)
  return filename
}

/** Own a Node Worker from construction through the exit event. */
export function workerDriver(
  script: string | URL,
  options: WorkerDriverOptions = {},
): ActivationResourceDriver<WorkerOperations> {
  const filename = scriptPath(script)
  const fields = ownData(options, 'Worker options')
  for (const key of fields.keys()) {
    if (key !== 'data') throw new TypeError('Unsupported Worker option ' + key + '.')
  }
  const supplied = fields.get('data')
  const data = supplied === undefined ? undefined : normalizeJson(supplied)
  const owned = new WeakMap<WorkerOperations, () => Promise<void>>()

  return Object.freeze({
    acquire(owner: AbortSignal) {
      owner.throwIfAborted()
      const worker = new Worker(filename, { workerData: data })
      const thread = worker.threadId
      const frontier = new AbortController()
      const authority = frontier.signal
      const closed = new TypeError('The managed Worker lease is closed.')
      let status: WorkerExit | undefined
      let failure: Error | undefined
      let releasing: Promise<void> | undefined
      const queue: Notice[] = []
      let reader: ((notice: Notice) => void) | undefined

      function offer(notice: Notice): void {
        if (authority.aborted) return
        if (reader) reader(notice)
        else queue.push(notice)
      }
      const onMessage = (value: unknown) => offer({ kind: 'message', value })
      const onMessageError = (cause: Error) => offer({ kind: 'message-error', cause })
      worker.on('message', onMessage)
      worker.on('messageerror', onMessageError)
      worker.once('error', (cause: unknown) => {
        failure = cause instanceof Error ? cause : new Error('The Worker threw a value.', { cause })
      })
      const exited = new Promise<WorkerExit>((resolve) => {
        worker.once('exit', (code) => {
          status = Object.freeze({ code, ...(failure && { error: failure }) })
          resolve(status)
          if (!authority.aborted) reader?.({ kind: 'exit', status })
        })
      })

      function release(): Promise<void> {
        if (releasing) return releasing
        releasing = Promise.resolve().then(async () => {
          try {
            if (!status) await worker.terminate()
          } catch (cause) {
            if (!status) throw cause
          }
          await exited
        })
        frontier.abort(closed)
        worker.off('message', onMessage)
        worker.off('messageerror', onMessageError)
        queue.length = 0
        return releasing
      }

      const lease: WorkerOperations = Object.freeze({
        threadId() {
          authority.throwIfAborted()
          return thread
        },
        postMessage(value: JsonValue) {
          authority.throwIfAborted()
          if (status) throw new TypeError('The managed Worker has exited.')
          const snapshot = normalizeJson(value)
          authority.throwIfAborted()
          worker.postMessage(snapshot)
        },
        async receive(signal: AbortSignal) {
          const cancellation = AbortSignal.any([authority, signal])
          cancellation.throwIfAborted()
          if (reader) throw new TypeError('The managed Worker already has a pending receive.')
          const queued = queue.shift()
          const notice =
            queued ??
            (status
              ? ({ kind: 'exit', status } as const)
              : await new Promise<Notice>((resolve, reject) => {
                  const dispose = () => {
                    reader = undefined
                    abort[Symbol.dispose]()
                  }
                  const abort = addAbortListener(cancellation, () => {
                    dispose()
                    reject(cancellation.reason)
                  })
                  reader = (value) => {
                    dispose()
                    resolve(value)
                  }
                }))
          cancellation.throwIfAborted()
          if (notice.kind === 'message-error') throw notice.cause
          return notice
        },
        wait(signal: AbortSignal) {
          signal.throwIfAborted()
          return interruptible(exited, signal)
        },
      })
      owned.set(lease, release)
      return lease
    },
    release(lease: WorkerOperations) {
      const stop = owned.get(lease)
      if (!stop) throw new TypeError('Expected a Worker lease from this driver.')
      return stop()
    },
  })
}
