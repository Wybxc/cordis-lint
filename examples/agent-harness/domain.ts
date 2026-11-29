import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { open, realpath, type FileHandle } from 'node:fs/promises'
import { isAbsolute, relative, resolve, sep } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import type { LifecycleTraceEvent } from 'cordis-safe'

export type CatalogEntry = { name: string; description: string }
export type Policy = { allow: boolean; byteLimit: number }
export type Job = {
  name: string
  path: string
  session: string
  hold?: Hold
  byteLimit?: number
  policyRevision?: number
}
export type Hold = { entered: PromiseWithResolvers<string>; resume: Promise<void> }
export type Outcome =
  | { kind: 'done'; module: string; output: string }
  | { kind: 'denied' | 'missing' | 'conflict'; detail: string }
export type Tool = {
  name: string
  module: string
  description: string
  priority: number
  kind: 'read' | 'digest'
}
export type Transcript = {
  session: string
  prompt: string
  tool: string | null
  result: Outcome
}
export type FileLease = {
  read(limit: number): Promise<Buffer>
  close(): Promise<void>
}
export type TurnInput = { session: string; prompt: string; hold?: Hold }

export type AgentConfig = {
  filesystem: string
  database: string
  actions: string[]
  notices?: Transcript[]
}

export type Agent = {
  mount(tool: Tool): Promise<() => Promise<void>>
  rule(name: string, policy: Policy, priority: number): Promise<() => Promise<void>>
  catalog(): Promise<readonly { value: CatalogEntry; count: number }[]>
  run(session: string, prompt: string, hold?: Hold): Promise<Outcome>
  history(session: string): Promise<Transcript[]>
  close(): Promise<void>
  trace(): readonly LifecycleTraceEvent[]
}
export const choose = (prompt: string, catalog: readonly CatalogEntry[]) => {
  const space = prompt.indexOf(' ')
  if (space <= 0) return null
  const name = prompt.slice(0, space)
  const path = prompt.slice(space + 1).trim()
  return path && catalog.some((entry) => entry.name === name) ? { name, path } : null
}
export const value = <T>(value: T) => ({ kind: 'value' as const, value })
export const missing = (detail: string): Outcome => ({ kind: 'missing', detail })
export const denied = (detail: string): Outcome => ({ kind: 'denied', detail })

export async function performTurn(
  input: TurnInput,
  port: {
    discover(): Promise<readonly CatalogEntry[]>
    infer(prompt: string, catalog: readonly CatalogEntry[]): Omit<Job, 'session'> | null
    invoke(job: Job): Promise<Outcome>
    append(record: Transcript): void
    complete(record: Transcript): Promise<void>
  },
): Promise<Outcome> {
  const decision = port.infer(input.prompt, await port.discover())
  const result = decision
    ? await port.invoke({ ...decision, session: input.session, hold: input.hold })
    : missing('tool directory')
  const record = {
    session: input.session,
    prompt: input.prompt,
    tool: decision?.name ?? null,
    result,
  }
  port.append(record)
  await port.complete(record)
  return result
}

export function createConversation(filename: string) {
  const db = new DatabaseSync(filename)
  try {
    db.exec(
      'CREATE TABLE IF NOT EXISTS turns (id INTEGER PRIMARY KEY, session TEXT NOT NULL, prompt TEXT NOT NULL, tool TEXT, result TEXT NOT NULL)',
    )
    const store = db.prepare('INSERT INTO turns (session, prompt, tool, result) VALUES (?, ?, ?, ?)')
    const find = db.prepare(
      'SELECT session, prompt, tool, result FROM turns WHERE session = ? ORDER BY id',
    )
    return {
      append(row: Transcript) {
        store.run(row.session, row.prompt, row.tool, JSON.stringify(row.result))
      },
      history(session: string): Transcript[] {
        return find.all(session).map((row) => ({
          session: String(row.session),
          prompt: String(row.prompt),
          tool: row.tool === null ? null : String(row.tool),
          result: JSON.parse(String(row.result)) as Outcome,
        }))
      },
      close: () => db.close(),
    }
  } catch (error) {
    db.close()
    throw error
  }
}

class WorkspaceRefusal extends Error {}

function insideWorkspace(workspace: string, candidate: string): boolean {
  const path = relative(workspace, candidate)
  return path !== '..' && !path.startsWith('..' + sep) && !isAbsolute(path)
}

export async function withWorkspaceOutcome(run: () => Promise<Outcome>) {
  try {
    return await run()
  } catch (error) {
    if (error instanceof WorkspaceRefusal) return denied(error.message)
    throw error
  }
}

export async function fileLease(
  config: AgentConfig,
  tool: Tool,
  job: Job,
  signal: AbortSignal,
): Promise<FileLease> {
  signal.throwIfAborted()
  const requested = resolve(config.filesystem, job.path)
  if (isAbsolute(job.path) || !insideWorkspace(config.filesystem, requested)) {
    throw new WorkspaceRefusal('tool path escapes workspace')
  }
  const candidate = await realpath(requested)
  if (!insideWorkspace(config.filesystem, candidate)) {
    throw new WorkspaceRefusal('tool path escapes workspace')
  }
  const id = job.session + ':' + tool.module
  signal.throwIfAborted()
  const file: FileHandle = await open(candidate, 'r')
  try {
    config.actions.push('open:' + id)
  } catch (cause) {
    try {
      await file.close()
    } catch (cleanup) {
      throw new AggregateError([cause, cleanup], 'Workspace file lease setup and cleanup failed.', {
        cause,
      })
    }
    throw cause
  }
  return {
    async read(limit) {
      if (!Number.isSafeInteger(limit) || limit < 0 || limit > 16 * 1024 * 1024)
        throw new WorkspaceRefusal('invalid byte policy')
      const buffer = Buffer.alloc(limit + 1)
      let offset = 0
      while (offset < buffer.length) {
        const { bytesRead } = await file.read(buffer, offset, buffer.length - offset, offset)
        if (bytesRead === 0) break
        offset += bytesRead
      }
      if (offset > limit) throw new WorkspaceRefusal('file exceeds byte policy')
      return buffer.subarray(0, offset)
    },
    async close() {
      await file.close()
      config.actions.push('close:' + id)
    },
  }
}

export async function executeTool(tool: Tool, job: Job, read: FileLease['read']): Promise<Outcome> {
  if (job.hold) {
    job.hold.entered.resolve(tool.module)
    await job.hold.resume
  }
  assert.ok(job.byteLimit !== undefined)
  const bytes = await read(job.byteLimit)
  const output =
    tool.kind === 'read' ? bytes.toString('utf8') : createHash('sha256').update(bytes).digest('hex')
  return { kind: 'done', module: tool.module, output }
}

export const reader: Tool = {
  name: 'read',
  module: 'reader-blue',
  description: 'read a UTF-8 workspace file',
  priority: 1,
  kind: 'read',
}
export const digester: Tool = {
  name: 'digest',
  module: 'sha256',
  description: 'digest a workspace file',
  priority: 1,
  kind: 'digest',
}
