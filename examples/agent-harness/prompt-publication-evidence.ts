import assert from 'node:assert/strict'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  operation,
  priorityRegister,
  type ComponentHandle,
  type LifecycleTraceEvent,
} from 'cordis-safe'
import {
  readPromptDraft,
  validatePromptDraft,
  type PromptDrafts,
  type PromptKey,
  type PromptMode,
  type PromptResponse,
  type ReadGate,
} from './prompt-publication-domain.ts'
import { openNativePrompt } from './prompt-publication-native.ts'
import {
  batchPrompt,
  dynamicPrompt,
  freshlyAssemblePrompt,
  type PromptAdapter,
} from './prompt-publication-scenario.ts'

const Source = defineService('Agent Harness prompt selection', {
  prompt: priorityRegister<[section: PromptKey], PromptMode>(),
})
const Output = defineService('Agent Harness prompt index', {
  read: operation<(gate?: ReadGate) => Promise<PromptResponse>>(),
})
const Routes = defineService('Agent Harness prompt endpoint', {
  prompt: callback<[], ReadGate | undefined, PromptResponse>(),
})
const sourceName = 'Agent Harness prompt source'
const Provider = defineComponent({ name: sourceName, exports: [Source] }, (ctx) => {
  ctx.provide(Source)
  ctx.use(Source).prompt('section', { value: 'baseline', priority: 0 })
})
const Router = defineComponent({ name: 'Agent Harness prompt router', exports: [Routes] }, (ctx) => {
  ctx.provide(Routes)
})
const Input = defineComponent(
  { name: 'Owned prompt mode override', requires: [Source] },
  (ctx, input: { key: PromptKey; mode: PromptMode; priority: number }) => {
    ctx.use(Source).prompt(input.key, { value: input.mode, priority: input.priority })
  },
)
const Group = defineComponent(
  { name: 'Prompt override group', requires: [Source], children: [Input] },
  (ctx) => {
    ctx.use(Source).prompt('section', { value: 'B', priority: 2 })
    ctx.spawn(Input, { key: 'section', mode: 'A', priority: 1 })
  },
)
const Publisher = defineComponent(
  {
    name: 'Agent Harness prompt publisher',
    requires: [Source, Routes],
    provides: [Output],
    maxEffects: 2,
  },
  (ctx, drafts: PromptDrafts) => {
    ctx.derive(
      { service: Source, member: 'prompt', keys: ['section'] },
      Output,
      async ({ observation }, attempt) => {
        if (observation.kind !== 'value') throw new Error('A prompt build needs a selected mode.')
        const mode = observation.value
        const manifest = await attempt.acquire({
          acquire: () => drafts.openManifest(mode),
          release: (owned) => owned.close(),
        })
        const index = await attempt.acquire({
          acquire: (signal) => drafts.openIndex(manifest, signal),
          release: (owned) => owned.close(),
        })
        await validatePromptDraft(index)
        return {
          async read(gate?: ReadGate) {
            return readPromptDraft(index, gate)
          },
        }
      },
    )
    ctx.use(Routes).prompt((gate, scope) => scope.use(Output).read(gate))
  },
)

async function openManagedPrompt(drafts: PromptDrafts) {
  const runtime = createLifecycleRuntime({
    roots: [Provider, Router, Publisher, Input, Group],
    traceLifecycle: true,
    traceReactive: true,
    traceChronological: true,
  })
  const trace: LifecycleTraceEvent[] = []
  const reactiveTrace: ReturnType<typeof runtime.takeReactiveTrace>[number][] = []
  const chronologicalTrace: ReturnType<typeof runtime.takeChronologicalTrace>[number][] = []
  type Reports = NonNullable<
    ReturnType<typeof runtime.inspect>['instances'][number]['derivationFailures']
  >
  const failures: { at: number; reports: Reports }[] = []
  const live = new Set<ComponentHandle>()
  function retain(handle: ComponentHandle) {
    live.add(handle)
    let disposal: Promise<void> | undefined
    return () => {
      if (!disposal) {
        live.delete(handle)
        disposal = runtime.dispose(handle)
      }
      return disposal
    }
  }
  retain(runtime.install(Provider, undefined))
  retain(runtime.install(Router, undefined))
  const bound = runtime.bind(Routes)
  const source = runtime.bind(Source)

  function checkpoint() {
    trace.push(...runtime.takeLifecycleTrace())
    reactiveTrace.push(...runtime.takeReactiveTrace())
    chronologicalTrace.push(...runtime.takeChronologicalTrace())
    failures.push({
      at: reactiveTrace.length,
      reports: runtime
        .inspect()
        .instances.flatMap(({ derivationFailures }) => derivationFailures ?? []),
    })
    return {
      lifecycle: trace.length,
      reactive: reactiveTrace.length,
      chronological: chronologicalTrace.length,
    }
  }
  return {
    async select(key: PromptKey = 'section') {
      const selection = await source.prompt(key)
      assert.notEqual(selection.kind, 'conflict')
      const sourceRow = runtime.inspect().instances.find(({ component }) => component === sourceName)
      assert.ok(sourceRow && sourceRow.phase === 'active')
      return {
        mode: selection.kind === 'value' ? selection.value : undefined,
        provider: sourceRow.generation,
      }
    },
    async add(mode: PromptMode, priority: number, key: PromptKey = 'section') {
      return retain(runtime.install(Input, { key, mode, priority }))
    },
    async addGroup() {
      return retain(runtime.install(Group, undefined))
    },
    async activate() {
      return retain(runtime.install(Publisher, drafts))
    },
    async read(gate?: ReadGate) {
      const response = await bound.prompt(gate)
      assert.notEqual(response.kind, 'conflict')
      return response.kind === 'value' ? response.value : undefined
    },
    settle: () => runtime.settle(),
    checkpoint,
    evidence() {
      checkpoint()
      return { trace, reactiveTrace, chronologicalTrace, failures }
    },
    async close() {
      for (const handle of [...live].reverse()) await runtime.dispose(handle)
      assert.deepEqual(runtime.inspect().instances, [])
      assert.deepEqual(runtime.inspect().cleanupFailures, [])
    },
  } satisfies PromptAdapter & { evidence(): unknown }
}

type ResourceTrace = Awaited<ReturnType<typeof batchPrompt>>['resources']

function assertSameResources(managed: ResourceTrace, native: ResourceTrace) {
  function byDraft(resources: ResourceTrace) {
    return {
      attempts: resources.attempts,
      opened: [...resources.opened].sort(),
      returned: [...resources.returned].sort(),
      closed: [...resources.closed].sort(),
      physical: [...resources.physical].sort(([left], [right]) =>
        left < right ? -1 : left === right ? 0 : 1,
      ),
    }
  }
  // Independent SQLite and file cleanup can complete in either order across drafts.
  // Stable sorting preserves the full physical order within each draft.
  assert.deepEqual(byDraft(managed), byDraft(native))
}

/** Controlled dsh-ops prompt workload over real HTTP, owned files, and matched native Cordis. */
export async function runPromptPublicationEvidence() {
  const { engine, ...managed } = await dynamicPrompt(openManagedPrompt)
  const { engine: assembledEngine, ...managedAssembly } = await freshlyAssemblePrompt(openManagedPrompt)
  const { engine: nativeEngine, ...native } = await dynamicPrompt(openNativePrompt)
  const { engine: nativeAssembledEngine, ...nativeAssembly } =
    await freshlyAssemblePrompt(openNativePrompt)
  assert.ok(nativeEngine && nativeAssembledEngine)
  assert.deepEqual(managed.fresh, managedAssembly.fresh)
  assert.deepEqual(managed.fresh, native.fresh)
  assert.deepEqual(managed.recovered, native.recovered)
  assert.deepEqual(managed.oldResponse, native.oldResponse)
  assertSameResources(managed.resources, native.resources)
  assertSameResources(managedAssembly.resources, nativeAssembly.resources)
  assert.deepEqual(managedAssembly.fresh, nativeAssembly.fresh)
  return {
    dynamic: { ...managed, ...engine.evidence() },
    staticAssembly: { ...managedAssembly, ...assembledEngine.evidence() },
    native,
    nativeAssembly,
  }
}

/** A single parent withdrawal closes both source contributors before notifying the watcher. */
export async function runPromptBatchPublicationEvidence() {
  const { engine, ...managed } = await batchPrompt(openManagedPrompt)
  const native = await batchPrompt(openNativePrompt)
  assert.deepEqual(managed.before, native.before)
  assert.deepEqual(managed.after, native.after)
  assertSameResources(managed.resources, native.resources)
  return { managed: { ...managed, ...engine.evidence() } }
}
