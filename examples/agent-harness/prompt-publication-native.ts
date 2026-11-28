import assert from 'node:assert/strict'
import { Context } from 'cordis'
import {
  readPromptDraft,
  PromptSectionCollision,
  validatePromptDraft,
  type PromptDraft,
  type PromptDrafts,
  type PromptMode,
  type ReadGate,
} from './prompt-publication-domain.ts'

type Selection = { mode: PromptMode; revision: number }
type Watch = (selection: Selection) => void

function createSource() {
  const inputs = new Set<{ mode: PromptMode; priority: number }>()
  const watchers = new Set<Watch>()
  let revision = -1

  function read(): Selection {
    const [head, next] = [...inputs].sort((a, b) => b.priority - a.priority)
    assert.ok(head && head.priority !== next?.priority)
    return { mode: head.mode, revision }
  }
  function notify() {
    revision++
    if (watchers.size === 0) return
    const selected = read()
    for (const watcher of [...watchers]) watcher(selected)
  }
  return {
    read,
    add(mode: PromptMode, priority: number) {
      const row = { mode, priority }
      inputs.add(row)
      notify()
      return () => {
        assert.ok(inputs.delete(row))
        notify()
      }
    },
    observe(watcher: Watch) {
      watchers.add(watcher)
      watcher(read())
      return () => assert.ok(watchers.delete(watcher))
    },
  }
}

type Bundle = {
  draft: PromptDraft
  holds: number
  retired: boolean
  disposal?: Promise<void>
  finished: PromiseWithResolvers<void>
}

function createPublisher(source: ReturnType<typeof createSource>, drafts: PromptDrafts) {
  const attempts = new Map<AbortController, Promise<void>>()
  const bundles = new Set<Bundle>()
  const failures: unknown[] = []
  let current: Bundle | undefined
  let latest: Promise<void> | undefined
  let stop: Promise<void> | undefined
  let active = true

  function retireIfIdle(bundle: Bundle) {
    if (bundle.holds !== 0 || !bundle.retired || bundle.disposal) return
    bundle.disposal = bundle.draft.close()
    void bundle.disposal.then(
      () => {
        bundles.delete(bundle)
        bundle.finished.resolve()
      },
      (error: unknown) => {
        failures.push(error)
        bundle.finished.resolve()
      },
    )
  }
  function observe({ mode, revision }: Selection) {
    for (const controller of attempts.keys()) controller.abort()
    const controller = new AbortController()
    const task = (async () => {
      const draft = await drafts.build(mode, controller.signal)
      if (!active || source.read().revision !== revision) {
        await draft.close()
        return
      }
      try {
        await validatePromptDraft(draft)
      } catch (error) {
        await draft.close()
        if (error instanceof PromptSectionCollision) return
        throw error
      }
      if (!active || source.read().revision !== revision) {
        await draft.close()
        return
      }
      const previous = current
      const published = { draft, holds: 0, retired: false, finished: Promise.withResolvers<void>() }
      bundles.add(published)
      current = published
      if (previous) {
        previous.retired = true
        retireIfIdle(previous)
      }
    })()
    attempts.set(controller, task)
    latest = task
    void task.then(
      () => attempts.delete(controller),
      (error: unknown) => failures.push(error),
    )
  }
  const unsubscribe = source.observe(observe)

  return {
    async read(gate?: ReadGate) {
      const bundle = current
      if (!active || !bundle) return undefined
      bundle.holds++
      try {
        return await readPromptDraft(bundle.draft, gate)
      } finally {
        bundle.holds--
        retireIfIdle(bundle)
      }
    },
    async settle() {
      await latest
      assert.deepEqual(failures, [])
    },
    stop() {
      if (stop) return stop
      active = false
      unsubscribe()
      for (const controller of attempts.keys()) controller.abort()
      const retiring = [...bundles]
      for (const bundle of retiring) {
        bundle.retired = true
        retireIfIdle(bundle)
      }
      stop = (async () => {
        await Promise.all(attempts.values())
        await Promise.all(retiring.map(({ finished }) => finished.promise))
        assert.deepEqual(failures, [])
      })()
      return stop
    },
  }
}

/** Deliberate native baseline with explicit observation revision and file pin accounting. */
export async function openNativePrompt(drafts: PromptDrafts) {
  const host = new Context()
  const source = createSource()
  const service = 'agentPromptSelection'
  const provider = host.use((ctx) => {
    ctx.provide(service, source)
    ctx.effect(() => source.add('baseline', 0))
  })
  await provider
  const inputs = new Set<() => Promise<void>>()
  let runtimePublisher: ReturnType<typeof createPublisher> | undefined
  let stopOwner: (() => Promise<void>) | undefined
  return {
    select() {
      assert.equal(host.get(service), source)
      return { mode: source.read().mode, provider: source }
    },
    async add(mode: PromptMode, priority: number) {
      const handle = host.use({
        inject: [service],
        apply(ctx) {
          assert.equal(ctx.get(service), source)
          ctx.effect(() => source.add(mode, priority))
        },
      })
      await handle
      const stop = async () => {
        if (inputs.delete(stop)) await handle.dispose()
      }
      inputs.add(stop)
      return stop
    },
    async activate() {
      const handle = host.use({
        inject: [service],
        apply(ctx) {
          assert.equal(ctx.get(service), source)
          ctx.effect(() => {
            const publisher = createPublisher(source, drafts)
            runtimePublisher = publisher
            return publisher.stop
          })
        },
      })
      await handle
      assert.ok(runtimePublisher)
      let stopping: Promise<void> | undefined
      stopOwner = () => {
        if (stopping) return stopping
        const publisher = runtimePublisher
        assert.ok(publisher)
        stopping = Promise.all([publisher.stop(), handle.dispose()]).then(() => {})
        return stopping
      }
      return stopOwner
    },
    async read(gate?: ReadGate) {
      return runtimePublisher?.read(gate)
    },
    async settle() {
      await runtimePublisher?.settle()
    },
    checkpoint: () => ({ lifecycle: 0, reactive: 0 }),
    async close() {
      await stopOwner?.()
      for (const stop of inputs) await stop()
      await provider.dispose()
    },
  }
}
