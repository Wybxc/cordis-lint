import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { once } from 'node:events'
import { open, unlink } from 'node:fs/promises'
import { createServer } from 'node:http'
import { join } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import { setTimeout as delay } from 'node:timers/promises'

export type PromptKey = 'section' | 'section-metadata'
export type PromptMode =
  'baseline' | 'A' | 'B' | 'index-unavailable' | 'invalid' | 'retiring' | 'ignored'
export type PromptSections = readonly (readonly [name: string, body: string])[]
export type PromptResponse = { readonly build: string; readonly sections: PromptSections }
export type PromptReading = Promise<PromptResponse | undefined>
export type ReadGate = {
  entered: PromiseWithResolvers<string>
  resume: PromiseWithResolvers<void>
}
export type PromptPlan = { label: string; mode: PromptMode; held?: true }

const base = 'dsh-ops:repository-tooling:mode-ptc'
export function renderPrompt(mode: PromptMode): PromptSections {
  return [
    ['builtin', 'Agent Harness repository tools'],
    [base, 'Repository tooling in mode ' + mode],
    [mode === 'invalid' ? base : base + ':2', 'Mode ' + mode + ' review and handoff'],
  ]
}

export function readGate(): ReadGate {
  return { entered: Promise.withResolvers(), resume: Promise.withResolvers() }
}

export type PromptDraft = {
  readonly label: string
  read(): Promise<PromptResponse>
  close(): Promise<void>
}

const digest = (response: PromptResponse) =>
  createHash('sha256').update(JSON.stringify(response.sections)).digest('hex')

export function trackPromptDrafts(directory: string, plan: readonly PromptPlan[]) {
  const pending = [...plan]
  const unavailable = new Set(
    plan.filter(({ mode }) => mode === 'index-unavailable').map(({ label }) => label),
  )
  const gates = new Map(
    plan
      .filter(({ held }) => held)
      .map(({ label }) => [
        label,
        { opened: Promise.withResolvers<void>(), resume: Promise.withResolvers<void>() },
      ]),
  )
  const attempts: PromptMode[] = []
  const opened: string[] = []
  const returned: string[] = []
  const closed: string[] = []
  const physical: [string, 'open' | 'close', 'file' | 'index'][] = []
  const signals = new Map<string, AbortSignal>()

  async function openManifest(mode: PromptMode): Promise<PromptDraft> {
    attempts.push(mode)
    const next = pending.shift()
    assert.ok(next, 'unexpected prompt build for ' + mode)
    assert.equal(mode, next.mode)
    const { label } = next
    const file = join(directory, label + '.json')
    const content = Buffer.from(JSON.stringify(renderPrompt(mode)))
    const handle = await open(file, 'wx+')
    physical.push([label, 'open', 'file'])
    opened.push(label)
    let disposed = false
    async function close() {
      assert.equal(disposed, false, 'duplicate manifest disposal')
      disposed = true
      await handle.close()
      await unlink(file)
      physical.push([label, 'close', 'file'])
      closed.push(label)
    }
    try {
      await handle.writeFile(content)
      return {
        label,
        async read() {
          assert.equal(disposed, false, 'manifest closed before its dependent index or request')
          const buffer = Buffer.alloc(content.length)
          const result = await handle.read(buffer, 0, buffer.length, 0)
          assert.equal(result.bytesRead, buffer.length)
          return { build: label, sections: JSON.parse(buffer.toString()) }
        },
        close,
      }
    } catch (error) {
      await close()
      throw error
    }
  }

  async function openIndex(manifest: PromptDraft, signal: AbortSignal): Promise<PromptDraft> {
    const { label } = manifest
    const source = await manifest.read()
    const checksum = digest(source)
    const folder = unavailable.has(label) ? join(directory, 'unavailable') : directory
    const path = join(folder, label + '.sqlite')
    let db: DatabaseSync
    try {
      db = new DatabaseSync(path)
    } catch (cause) {
      if (unavailable.has(label)) {
        throw new PromptIndexUnavailable('The prompt index directory is unavailable.', { cause })
      }
      throw cause
    }
    physical.push([label, 'open', 'index'])
    signals.set(label, signal)
    let disposed = false
    async function close() {
      assert.equal(disposed, false, 'duplicate SQLite index disposal')
      disposed = true
      try {
        // The cache close checks the retained source file before either is physically released.
        assert.equal(digest(await manifest.read()), checksum)
      } finally {
        db.close()
        await unlink(path)
        physical.push([label, 'close', 'index'])
      }
    }
    try {
      db.exec('CREATE TABLE section (ordinal INTEGER PRIMARY KEY, name TEXT, body TEXT)')
      const insert = db.prepare('INSERT INTO section VALUES (?, ?, ?)')
      for (const [ordinal, [name, body]] of source.sections.entries()) insert.run(ordinal, name, body)
      const gate = gates.get(label)
      if (gate) {
        gate.opened.resolve()
        await gate.resume.promise
      }
      returned.push(label)
      const query = db.prepare('SELECT name,body FROM section ORDER BY ordinal')
      return {
        label,
        async read() {
          assert.equal(disposed, false, 'SQLite index closed before its admitted request')
          const indexed = {
            build: label,
            sections: query.all().map(({ name, body }) => [String(name), String(body)] as const),
          }
          assert.equal(digest(indexed), checksum)
          assert.equal(digest(await manifest.read()), checksum)
          return indexed
        },
        close,
      }
    } catch (error) {
      await close()
      throw error
    }
  }

  return {
    attempts,
    opened,
    returned,
    closed,
    physical,
    signals,
    openManifest,
    openIndex,
    openedGate(label: string) {
      const gate = gates.get(label)
      assert.ok(gate, label)
      const signal = AbortSignal.timeout(4_000)
      return Promise.race([
        gate.opened.promise,
        once(signal, 'abort').then(() => signal.throwIfAborted()),
      ])
    },
    resume(label: string) {
      const gate = gates.get(label)
      assert.ok(gate, label)
      gate.resume.resolve()
    },
    resumeAll() {
      for (const { resume } of gates.values()) resume.resolve()
    },
    assertDrained() {
      assert.deepEqual([...closed].sort(), [...opened].sort())
      assert.deepEqual(pending, [])
      for (const { label } of plan) {
        const indexSteps = unavailable.has(label)
          ? []
          : [
              ['open', 'index'],
              ['close', 'index'],
            ]
        assert.deepEqual(
          physical.filter(([entry]) => label === entry).map(([, action, kind]) => [action, kind]),
          [['open', 'file'], ...indexSteps, ['close', 'file']],
        )
      }
    },
  }
}

export type PromptDrafts = ReturnType<typeof trackPromptDrafts>

export class PromptIndexUnavailable extends Error {}
export class PromptSectionCollision extends Error {}

export async function validatePromptDraft(draft: PromptDraft) {
  const { sections } = await draft.read()
  if (new Set(sections.map(([name]) => name)).size !== sections.length) {
    throw new PromptSectionCollision('A prepared prompt contains a duplicate section name.')
  }
}

export async function readPromptDraft(draft: PromptDraft, gate?: ReadGate): Promise<PromptResponse> {
  const before = await draft.read()
  if (!gate) return before
  gate.entered.resolve(before.build)
  await gate.resume.promise
  const after = await draft.read()
  assert.deepEqual(after, before)
  return after
}

type HttpPrompt = { status: 200; build: string; sections: PromptSections } | { status: 404 }

export async function listenPrompt(read: (gate?: ReadGate) => PromptReading) {
  let nextGate: ReadGate | undefined
  const server = createServer(async (request, response) => {
    try {
      const url = new URL(request.url ?? '/', 'http://localhost')
      if (url.pathname !== '/system-prompt') {
        response.writeHead(404).end()
        return
      }
      const gate = url.searchParams.has('hold') ? nextGate : undefined
      if (gate) nextGate = undefined
      const result = await read(gate)
      if (result) {
        response.writeHead(200, {
          'Content-Type': 'application/json',
          'X-Index-Build': result.build,
        })
        response.end(JSON.stringify(result.sections))
      } else {
        response.writeHead(404).end()
      }
    } catch (error) {
      response.writeHead(500).end(String(error))
    }
  })
  const listening = once(server, 'listening')
  server.listen(0, '127.0.0.1')
  await listening
  const address = server.address()
  assert.ok(address && typeof address === 'object')
  const url = 'http://127.0.0.1:' + address.port + '/system-prompt'

  async function get(hold = false): Promise<HttpPrompt> {
    const response = await fetch(url + (hold ? '?hold' : ''), {
      signal: AbortSignal.timeout(5_000),
    })
    if (response.status === 404) return { status: 404 }
    if (response.status !== 200) assert.fail(await response.text())
    const build = response.headers.get('X-Index-Build')
    assert.ok(build)
    return { status: 200, build, sections: (await response.json()) as PromptSections }
  }

  return {
    get,
    hold(gate: ReadGate) {
      assert.equal(nextGate, undefined, 'a previous held HTTP read was never admitted')
      nextGate = gate
      return get(true)
    },
    async close() {
      const closed = once(server, 'close')
      server.close()
      server.closeAllConnections()
      await closed
    },
  }
}

export async function eventually<Value>(
  read: () => Value | Promise<Value>,
  accept: (value: Value) => boolean,
): Promise<Value> {
  const signal = AbortSignal.timeout(4_000)
  while (true) {
    signal.throwIfAborted()
    const value = await read()
    if (accept(value)) return value
    await delay(2, undefined, { signal })
  }
}
