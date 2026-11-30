import { Buffer } from 'node:buffer'
import { spawn } from 'node:child_process'
import { addAbortListener, once } from 'node:events'
import type { Readable } from 'node:stream'
import { types } from 'node:util'
import type { ResourceDriver } from './invocation.js'
import { normalizeJson } from './json-data.js'
import { defineService, operation, ownData } from './service-protocol.js'

export interface ProcessDriverOptions {
  readonly cwd?: string
  readonly env?: Readonly<Record<string, string>>
}

export interface ProcessExit {
  readonly code: number | null
  readonly signal: string | null
}

export interface ProcessOperations {
  pid(): number
  write(input: string | Uint8Array, signal: AbortSignal): Promise<void>
  end(signal: AbortSignal): Promise<void>
  read(stream: 'stdout' | 'stderr', signal: AbortSignal): Promise<Uint8Array | null>
  wait(signal: AbortSignal): Promise<ProcessExit>
}

export const ProcessResource = defineService('managed child process', {
  pid: operation<ProcessOperations['pid']>(),
  write: operation<ProcessOperations['write']>(),
  end: operation<ProcessOperations['end']>(),
  read: operation<ProcessOperations['read']>(),
  wait: operation<ProcessOperations['wait']>(),
})

function interruptible<Value>(pending: Promise<Value>, signal: AbortSignal): Promise<Value> {
  return new Promise((resolve, reject) => {
    const abort = addAbortListener(signal, () => {
      abort[Symbol.dispose]()
      reject(signal.reason)
    })
    void pending.then(
      (value) => {
        abort[Symbol.dispose]()
        resolve(value)
      },
      (cause: unknown) => {
        abort[Symbol.dispose]()
        reject(cause)
      },
    )
  })
}

function reader(pipe: Readable): (signal: AbortSignal) => Promise<Buffer | null> {
  let reading = false
  let failure: Error | undefined
  // Keep Node's post-exit stdio flush from discarding unread bytes. The pipe
  // stays in readable mode and uses its ordinary stream backpressure.
  const retainUnreadOutput = () => {}
  pipe.on('readable', retainUnreadOutput)
  pipe.once('close', () => pipe.off('readable', retainUnreadOutput))
  pipe.on('error', (error: Error) => {
    failure = error
  })
  return (signal) => {
    signal.throwIfAborted()
    if (reading) throw new Error('A managed process stream already has a pending read.')
    reading = true
    return new Promise((resolve, reject) => {
      let active = true
      function finish(): void {
        active = false
        reading = false
        pipe.off('readable', available)
        pipe.off('end', available)
        pipe.off('close', available)
        pipe.off('error', failed)
        abort[Symbol.dispose]()
      }
      function failed(cause: unknown): void {
        if (!active) return
        finish()
        reject(cause)
      }
      function available(): void {
        if (!active) return
        if (failure) return failed(failure)
        const value: unknown = pipe.read()
        if (value === null && !pipe.readableEnded && !pipe.destroyed) return
        finish()
        // Node child stdio has no string encoding and returns Buffers.
        resolve(value as Buffer | null)
      }
      const abort = addAbortListener(signal, () => failed(signal.reason))
      pipe.on('readable', available)
      pipe.once('end', available)
      pipe.once('close', available)
      pipe.once('error', failed)
      available()
    })
  }
}

function processOptions(options: ProcessDriverOptions): ProcessDriverOptions {
  const fields = ownData(options, 'process options')
  for (const key of fields.keys()) {
    if (key !== 'cwd' && key !== 'env') throw new TypeError('Unsupported process option ' + key + '.')
  }
  const cwd = fields.get('cwd')
  if (cwd !== undefined && typeof cwd !== 'string') throw new TypeError('Expected a process cwd.')
  const supplied = fields.get('env')
  const env: Record<string, string> = Object.create(null)
  if (supplied !== undefined) {
    for (const [name, value] of ownData(supplied, 'process environment')) {
      if (typeof value !== 'string') throw new TypeError('Expected string process environment values.')
      env[name] = value
    }
  }
  return { cwd, env }
}

/** Owns one native child and its stdio. Use the same driver in startup and invocation scopes. */
export function processDriver(
  command: string,
  args: readonly string[] = [],
  options: ProcessDriverOptions = {},
): ResourceDriver<ProcessOperations> {
  if (typeof command !== 'string' || command.length === 0) {
    throw new TypeError('Expected an executable command.')
  }
  const parameters = normalizeJson(args)
  if (!Array.isArray(parameters) || !parameters.every((arg) => typeof arg === 'string')) {
    throw new TypeError('Expected an array of process argument strings.')
  }
  const { cwd, env } = processOptions(options)
  const owned = new WeakMap<ProcessOperations, () => Promise<void>>()

  return Object.freeze({
    async acquire(signal: AbortSignal) {
      signal.throwIfAborted()
      const child = spawn(command, parameters, {
        cwd,
        env: { ...process.env, ...env },
        shell: false,
        stdio: 'pipe',
        windowsHide: true,
      })
      let failure: Error | undefined
      let status: ProcessExit | undefined
      let closing: Promise<void> | undefined
      let writing = false
      child.on('error', (cause: Error) => {
        failure = cause
      })
      child.stdin.on('error', () => {
        // Each write or end observes its own failure through its completion callback.
      })
      child.once('exit', (code, exitSignal) => {
        status = Object.freeze({ code, signal: exitSignal })
      })
      // Node emits close after exit (or a failed spawn) and after all three pipes close.
      const closed = new Promise<void>((resolve) => child.once('close', () => resolve()))
      const stdout = reader(child.stdout)
      const stderr = reader(child.stderr)

      function release(): Promise<void> {
        return (closing ??= Promise.resolve().then(async () => {
          try {
            if (!status && child.pid !== undefined && !child.kill('SIGKILL') && failure) {
              throw failure
            }
          } finally {
            child.stdin.destroy()
            child.stdout.destroy()
            child.stderr.destroy()
          }
          await closed
        }))
      }

      let pid: number
      try {
        await once(child, 'spawn', { signal })
        signal.throwIfAborted()
        if (child.pid === undefined) throw new Error('The managed child has no native PID.')
        pid = child.pid
      } catch (cause) {
        // The runtime has not received a lease, so this driver still owns compensation.
        const original = signal.aborted ? signal.reason : cause
        try {
          await release()
        } catch (cleanup) {
          throw new AggregateError([original, cleanup], 'Managed process acquisition cleanup failed.')
        }
        throw original
      }

      function requireOpen(): void {
        if (closing) throw new TypeError('The managed process lease is closed.')
      }

      function send(
        signal: AbortSignal,
        write: (done: (error?: Error | null) => void) => void,
      ): Promise<void> {
        requireOpen()
        signal.throwIfAborted()
        if (child.stdin.destroyed || child.stdin.writableEnded) {
          throw new Error('Managed process stdin is closed.')
        }
        if (writing) throw new Error('Managed process stdin already has a pending write.')
        writing = true
        const pending = new Promise<void>((resolve, reject) => {
          try {
            write((error) => {
              writing = false
              if (error) reject(error)
              else resolve()
            })
          } catch (error) {
            writing = false
            reject(error)
          }
        })
        return interruptible(pending, signal)
      }

      const lease: ProcessOperations = Object.freeze({
        pid() {
          requireOpen()
          return pid
        },
        write(input: string | Uint8Array, signal: AbortSignal) {
          if (typeof input !== 'string' && !types.isUint8Array(input)) {
            throw new TypeError('Expected a string or byte array for managed process stdin.')
          }
          return send(signal, (done) =>
            child.stdin.write(typeof input === 'string' ? input : Buffer.from(input), done),
          )
        },
        end(signal: AbortSignal) {
          return send(signal, (done) => child.stdin.end(done))
        },
        read(stream: 'stdout' | 'stderr', signal: AbortSignal) {
          requireOpen()
          if (stream === 'stdout') return stdout(signal)
          if (stream === 'stderr') return stderr(signal)
          throw new TypeError('Expected stdout or stderr.')
        },
        async wait(signal: AbortSignal) {
          requireOpen()
          signal.throwIfAborted()
          if (!status) {
            try {
              await once(child, 'exit', { signal })
            } catch (error) {
              if (signal.aborted) throw signal.reason
              throw error
            }
          }
          return status!
        },
      })
      owned.set(lease, release)
      return lease
    },
    release(value: ProcessOperations) {
      const stop = owned.get(value)
      if (!stop) throw new TypeError('Expected a process lease from this driver.')
      return stop()
    },
  })
}
