import assert from 'node:assert/strict'
import { mkdtemp, readdir, rm } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import {
  eventually,
  listenPrompt,
  readGate,
  renderPrompt,
  trackPromptDrafts,
  type PromptDrafts,
  type PromptKey,
  type PromptMode,
  type PromptPlan,
  type PromptReading,
  type ReadGate,
} from './prompt-publication-domain.ts'

export type Checkpoint = { lifecycle: number; reactive: number; chronological: number }
type Disposer = () => Promise<void>
type Selection = { mode: PromptMode | undefined; provider: unknown }
export type PromptAdapter = {
  select(key?: PromptKey): Selection | Promise<Selection>
  add(mode: PromptMode, priority: number, key?: PromptKey): Promise<Disposer>
  addGroup(): Promise<Disposer>
  activate(): Promise<Disposer>
  read(gate?: ReadGate): PromptReading
  settle(): Promise<void>
  checkpoint(): Checkpoint
  close(): Promise<void>
}
type Open<Impl> = (drafts: PromptDrafts) => Promise<Impl>

const label = {
  baseline: 'baseline',
  staleA: 'earlier-a',
  staleB: 'earlier-b',
  latestA: 'current-a',
  refusedIndex: 'refused-index',
  retriedA: 'retried-a',
  invalid: 'invalid-sections',
  recoveredA: 'recovered-a',
  beforeRetirement: 'before-retirement',
}
const preparation: readonly PromptPlan[] = [
  { label: label.baseline, mode: 'baseline' },
  { label: label.staleA, mode: 'A', held: true },
  { label: label.staleB, mode: 'B', held: true },
  { label: label.latestA, mode: 'A' },
  { label: label.refusedIndex, mode: 'index-unavailable' },
  { label: label.retriedA, mode: 'A' },
  { label: label.invalid, mode: 'invalid' },
  { label: label.recoveredA, mode: 'A' },
  { label: label.beforeRetirement, mode: 'retiring', held: true },
]
const expected = (build: string, mode: PromptMode) => ({
  status: 200,
  build,
  sections: renderPrompt(mode),
})

async function withFiles<Impl extends PromptAdapter, Result>(
  open: Open<Impl>,
  plan: readonly PromptPlan[],
  run: (
    engine: Impl,
    http: Awaited<ReturnType<typeof listenPrompt>>,
    drafts: PromptDrafts,
  ) => Promise<Result>,
) {
  const directory = await mkdtemp(join(tmpdir(), 'cordis-agent-prompt-'))
  const drafts = trackPromptDrafts(directory, plan)
  let engine: Impl | undefined
  let http: Awaited<ReturnType<typeof listenPrompt>> | undefined
  let closing: Promise<void> | undefined
  try {
    engine = await open(drafts)
    http = await listenPrompt(engine.read)
    const result = await run(engine, http, drafts)
    closing = engine.close()
    await closing
    drafts.assertDrained()
    assert.deepEqual(await readdir(directory), [])
    return {
      ...result,
      engine,
      resources: {
        attempts: drafts.attempts,
        opened: drafts.opened,
        returned: drafts.returned,
        closed: drafts.closed,
        physical: drafts.physical,
      },
    }
  } finally {
    drafts.resumeAll()
    try {
      await (closing ?? engine?.close())
    } finally {
      try {
        await http?.close()
      } finally {
        await rm(directory, { recursive: true, force: true })
      }
    }
  }
}

export function dynamicPrompt<Impl extends PromptAdapter>(open: Open<Impl>) {
  return withFiles(open, preparation, async (engine, http, drafts) => {
    const checkpoints: Record<string, Checkpoint> = {}
    const mark = (name: string) => {
      checkpoints[name] = engine.checkpoint()
    }
    const original = await engine.select()
    assert.equal(original.mode, 'baseline')
    const checkSelection = async (mode: PromptMode) => {
      const selected = await engine.select()
      assert.equal(selected.provider, original.provider)
      assert.equal(selected.mode, mode)
    }
    const publisher = await engine.activate()
    const baselineHeld = readGate()
    const currentHeld = readGate()
    let old: ReturnType<typeof http.hold> | undefined
    let inFlight: ReturnType<typeof http.hold> | undefined
    let retiring: Promise<void> | undefined
    try {
      await engine.settle()
      assert.deepEqual(await http.get(), expected(label.baseline, 'baseline'))
      old = http.hold(baselineHeld)
      assert.equal(await Promise.race([baselineHeld.entered.promise, old]), label.baseline)
      mark('heldBaseline')

      const removeMetadata = await engine.add('B', 9, 'section-metadata')
      assert.deepEqual(await engine.select('section-metadata'), {
        mode: 'B',
        provider: original.provider,
      })
      await checkSelection('baseline')
      assert.deepEqual(await http.get(), expected(label.baseline, 'baseline'))
      mark('adjacentPublished')

      await removeMetadata()
      assert.deepEqual(await engine.select('section-metadata'), {
        mode: undefined,
        provider: original.provider,
      })
      await checkSelection('baseline')
      mark('adjacentWithdrawn')

      await engine.add('A', 1)
      await checkSelection('A')
      await drafts.openedGate(label.staleA)
      mark('heldA')
      const withdrawB = await engine.add('B', 2)
      await checkSelection('B')
      await drafts.openedGate(label.staleB)
      mark('heldB')
      assert.deepEqual(await http.get(), expected(label.baseline, 'baseline'))

      await withdrawB()
      await checkSelection('A')
      const fresh = await eventually(
        http.get,
        (result) => result.status === 200 && result.build === label.latestA,
      )
      assert.deepEqual(fresh, expected(label.latestA, 'A'))
      assert.deepEqual(drafts.returned, [label.baseline, label.latestA])
      assert.deepEqual([...drafts.closed], [])
      mark('latestPublished')

      for (const earlier of [label.staleA, label.staleB]) {
        drafts.resume(earlier)
        await eventually(() => drafts.closed.includes(earlier), Boolean)
        assert.deepEqual(await http.get(), fresh)
      }
      assert.deepEqual(drafts.closed, [label.staleA, label.staleB])
      assert.ok(drafts.signals.get(label.staleA)?.aborted)
      assert.ok(drafts.signals.get(label.staleB)?.aborted)
      mark('staleCompensated')

      baselineHeld.resume.resolve()
      const oldResponse = await old
      assert.deepEqual(oldResponse, expected(label.baseline, 'baseline'))
      await eventually(() => drafts.closed.includes(label.baseline), Boolean)
      mark('oldRequestDone')

      const withdrawUnavailable = await engine.add('index-unavailable', 3)
      await checkSelection('index-unavailable')
      await eventually(() => drafts.closed.includes(label.refusedIndex), Boolean)
      assert.deepEqual(await http.get(), fresh)
      mark('indexRefused')

      await withdrawUnavailable()
      await checkSelection('A')
      const retried = await eventually(
        http.get,
        (result) => result.status === 200 && result.build === label.retriedA,
      )
      assert.deepEqual(retried, expected(label.retriedA, 'A'))
      await eventually(() => drafts.closed.includes(label.latestA), Boolean)
      mark('indexRecovered')

      const withdrawInvalid = await engine.add('invalid', 3)
      await checkSelection('invalid')
      await eventually(() => drafts.closed.includes(label.invalid), Boolean)
      assert.deepEqual(await http.get(), retried)
      mark('currentFailure')

      await withdrawInvalid()
      await checkSelection('A')
      const recovered = await eventually(
        http.get,
        (result) => result.status === 200 && result.build === label.recoveredA,
      )
      assert.deepEqual(recovered, expected(label.recoveredA, 'A'))
      await eventually(() => drafts.closed.includes(label.retriedA), Boolean)
      mark('recovered')

      inFlight = http.hold(currentHeld)
      assert.equal(await Promise.race([currentHeld.entered.promise, inFlight]), label.recoveredA)
      await engine.add('retiring', 3)
      await checkSelection('retiring')
      await drafts.openedGate(label.beforeRetirement)
      mark('heldBeforeOwnerClose')

      let ownerRetired = false
      retiring = publisher().then(() => {
        ownerRetired = true
      })
      assert.deepEqual(await eventually(http.get, ({ status }) => status === 404), { status: 404 })
      mark('ownerClosing')
      await engine.add('ignored', 4)
      await checkSelection('ignored')
      mark('afterRetiredInput')
      assert.deepEqual(
        drafts.attempts,
        preparation.map(({ mode }) => mode),
      )

      drafts.resume(label.beforeRetirement)
      await eventually(() => drafts.closed.includes(label.beforeRetirement), Boolean)
      assert.ok(drafts.signals.get(label.beforeRetirement)?.aborted)
      assert.equal(ownerRetired, false)
      assert.ok(!drafts.closed.includes(label.recoveredA))
      assert.deepEqual(await http.get(), { status: 404 })

      currentHeld.resume.resolve()
      assert.deepEqual(await inFlight, recovered)
      await retiring
      mark('ownerFinished')
      assert.deepEqual(
        drafts.attempts,
        preparation.map(({ mode }) => mode),
      )
      assert.deepEqual(drafts.closed, [
        label.staleA,
        label.staleB,
        label.baseline,
        label.refusedIndex,
        label.latestA,
        label.invalid,
        label.retriedA,
        label.beforeRetirement,
        label.recoveredA,
      ])
      return { checkpoints, fresh, recovered, oldResponse, provider: original.provider }
    } finally {
      drafts.resumeAll()
      baselineHeld.resume.resolve()
      currentHeld.resume.resolve()
      await Promise.allSettled([old, inFlight, retiring])
    }
  })
}

export function freshlyAssemblePrompt<Impl extends PromptAdapter>(open: Open<Impl>) {
  return withFiles(open, [{ label: label.latestA, mode: 'A' }], async (engine, http) => {
    await engine.add('A', 1)
    await engine.activate()
    await engine.settle()
    const fresh = await http.get()
    assert.deepEqual(fresh, expected(label.latestA, 'A'))
    return { fresh }
  })
}

export function batchPrompt<Impl extends PromptAdapter>(open: Open<Impl>) {
  return withFiles(
    open,
    [
      { label: 'group-override', mode: 'B' },
      { label: 'after-group', mode: 'baseline' },
    ],
    async (engine, http, drafts) => {
      const withdraw = await engine.addGroup()
      const group = await engine.select()
      assert.equal(group.mode, 'B')
      await engine.activate()
      await engine.settle()
      const before = await http.get()
      assert.deepEqual(before, expected('group-override', 'B'))
      const beforeClose = engine.checkpoint()

      await withdraw()
      assert.deepEqual(await engine.select(), { mode: 'baseline', provider: group.provider })
      await engine.settle()
      const after = await http.get()
      assert.deepEqual(after, expected('after-group', 'baseline'))
      assert.deepEqual(drafts.attempts, ['B', 'baseline'])
      const afterClose = engine.checkpoint()
      return { before, after, beforeClose, afterClose }
    },
  )
}
