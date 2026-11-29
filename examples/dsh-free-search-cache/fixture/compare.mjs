import assert from 'node:assert/strict'
import { createRequire } from 'node:module'
import { setImmediate as tick } from 'node:timers/promises'
import { pathToFileURL } from 'node:url'
import { Context } from '@deepseek-ai/cordis'
import SystemPrompt from '@deepseek-ai/dsh-system-prompt'
import * as nativeExecutor from '@deepseek-ai/dsh-tool-executor-native'
import ToolsService from '@deepseek-ai/dsh-tools'
import { executeToolBatch, ToolExecutionPipeline } from '@deepseek-ai/dsh-tools/pipeline'
import { createLifecycleRuntime } from '../../../packages/cordis-safe/lib/index.js'
import { CacheSearch, PromptProvider, Tools, ToolsProvider } from './managed-tools.ts'

const require = createRequire(import.meta.url)
const upstream = pathToFileURL(require.resolve('dsh-free-search/package.json'))
const { put } = await import(new URL('./lib/cache.js', upstream))
const { registerResearchTool } = await import(new URL('./lib/research.js', upstream))
const { stripLoneSurrogates } = await import(new URL('./lib/safe_text.js', upstream))

const toolName = 'cache_search'
const namespace = 'web-search-free'
const requests = [
  { query: 'Cordis' },
  { query: 'Cordis', limit: 0 },
  { query: 'no matching page' },
  { query: 42 },
]

function upstreamOptions(configuration) {
  return {
    getConfig: configuration,
    ns: namespace,
    isToolDisabled: (name) => name !== toolName || configuration().disabledTools.includes(name),
    // Upstream keeps this renderer input private in lib/index.js.
    wrapUntrustedBlock(text) {
      const safe = stripLoneSurrogates(String(text ?? ''))
      return (
        '<untrusted-web-content>\n' +
        safe.replace(/<\/?untrusted-web-content>/gi, '') +
        '\n</untrusted-web-content>'
      )
    },
  }
}

function publishedDefinition(configuration) {
  let tool
  // Execute only the original registration boundary. The descriptor, input
  // validation, output schema, renderer and SQLite handler all come from npm.
  registerResearchTool(
    {
      inject(dependencies, activate) {
        assert.deepEqual(dependencies, ['tools'])
        activate({
          effect: (activate) => activate(),
          tools: {
            register(definition) {
              assert.equal(definition.name, toolName)
              assert.equal(tool, undefined)
              tool = definition
              return () => {
                tool = undefined
              }
            },
          },
        })
      },
    },
    upstreamOptions(() => configuration),
  )
  return tool
}

function batch(id, args, signal = new AbortController().signal) {
  return {
    signal,
    calls: [{ type: 'tool_call', id, name: toolName, arguments: JSON.stringify(args) }],
  }
}

function result(batchResult) {
  assert.equal(batchResult.results.length, 1)
  return batchResult.results[0].result
}

function value(selection) {
  assert.equal(selection.kind, 'value')
  return selection.value
}

async function setupDsh() {
  const root = new Context()
  let prompt = await root.plugin(SystemPrompt, { includeHarnessIdentity: false })
  await root.plugin(ToolsService, {})
  await root.plugin(nativeExecutor)
  const holds = new Map()
  const barrier = async (id, phase, reply) => {
    const hold = holds.get(id)
    if (hold?.phase === phase) {
      hold.entered.resolve(reply)
      await hold.release.promise
    }
  }
  await root.plugin((ctx) => {
    ctx.on('tools/execute', async (exec, next) => {
      await barrier(exec.callId, 'dispatch')
      return next()
    })
    ctx.on('tools/post-execute', async (exec, reply, next) => {
      await barrier(exec.callId, 'post-execute', reply)
      return next()
    })
  })
  return {
    root,
    hold(id, phase, invoke) {
      const entered = Promise.withResolvers()
      const release = Promise.withResolvers()
      holds.set(id, { phase, entered, release })
      const pending = invoke().finally(() => holds.delete(id))
      return {
        pending,
        entered: Promise.race([
          entered.promise,
          pending.then(() => {
            throw new Error('The DSH execution hold was never reached.')
          }),
        ]),
        release: release.resolve,
      }
    },
    async restartPrompt() {
      await prompt.dispose()
      prompt = await root.plugin(SystemPrompt, { includeHarnessIdentity: false })
      await tick()
    },
    tools: () => root.tools,
    schemas: async () => (await root.systemPrompt.assemble()).tools,
    close: () => root.fiber.dispose(),
  }
}

async function nativeCase(initial) {
  const dsh = await setupDsh()
  let configuration = initial
  const seen = new WeakSet()
  let reapplies = 0
  const plugin = {
    name: namespace,
    inject: ['tools', 'systemPrompt'],
    apply(ctx) {
      // This is the original outer apply policy for the selected subplugin.
      if (seen.has(ctx)) {
        reapplies += 1
        return
      }
      seen.add(ctx)
      registerResearchTool(
        ctx,
        upstreamOptions(() => configuration),
      )
    },
  }
  let registration = await dsh.root.plugin(plugin)
  const invoke = async (id, args) => result(await dsh.tools().execute(batch(id, args)))
  const hold = dsh.hold('native-held', 'post-execute', () => invoke('native-held', requests[0]))
  const beforeDispatch = dsh.hold('native-dispatch', 'dispatch', () =>
    invoke('native-dispatch', requests[0]),
  )
  try {
    const schemas = await dsh.schemas()
    assert.deepEqual(dsh.tools().schemas(), schemas)
    assert.deepEqual(
      schemas.map(({ name }) => name),
      [toolName],
    )
    const replies = await Promise.all(requests.map((args, id) => invoke('native-' + id, args)))
    assert.deepEqual(await hold.entered, replies[0])
    await beforeDispatch.entered
    const old = dsh.tools()
    await dsh.restartPrompt()
    assert.notEqual(dsh.tools(), old)
    assert.equal(reapplies, 1)
    assert.deepEqual(await dsh.schemas(), [])
    assert.equal((await invoke('native-missing', requests[0])).error.info.code, 'UNKNOWN_TOOL')
    beforeDispatch.release()
    assert.equal((await beforeDispatch.pending).error.info.code, 'UNKNOWN_TOOL')
    hold.release()
    assert.deepEqual(await hold.pending, replies[0])

    await registration.dispose()
    registration = await dsh.root.plugin(plugin)
    assert.deepEqual(await dsh.schemas(), schemas)
    assert.deepEqual(await invoke('native-reinstalled', requests[0]), replies[0])

    configuration = { ...configuration, promptLanguage: 'zh' }
    dsh.root.emit('settings/document-updated', namespace)
    const localizedCatalog = await dsh.schemas()
    assert.notDeepEqual(localizedCatalog, schemas)
    configuration = { ...configuration, disabledTools: [toolName] }
    dsh.root.emit('settings/document-updated', namespace)
    assert.deepEqual(await dsh.schemas(), [])
    return { schemas, replies, localizedCatalog }
  } finally {
    hold.release()
    beforeDispatch.release()
    await Promise.allSettled([hold.pending, beforeDispatch.pending])
    await registration.dispose()
    await dsh.close()
  }
}

async function managedCase(initial, reference) {
  const dsh = await setupDsh()
  const runtime = createLifecycleRuntime({ roots: [PromptProvider, ToolsProvider, CacheSearch] })
  const prompt = runtime.install(PromptProvider, undefined)
  const tools = runtime.install(ToolsProvider, undefined)
  const mount = (configuration) =>
    runtime.install(CacheSearch, {
      definition: publishedDefinition(configuration),
      async execute(definition, input, signal) {
        // The real DSH pipeline applies policy and validates/renders outcomes.
        // Its lookup gets only the selected, owned definition from Cordis Safe.
        const pipeline = new ToolExecutionPipeline(dsh.root, {
          get: (name) => (name === definition.name ? definition : undefined),
        })
        return result(await executeToolBatch(batch(input.id, input.args, signal), pipeline, () => 10))
      },
    })
  let registration = mount(initial)
  await runtime.settle()
  const facade = runtime.bind(Tools)
  const invoke = (id, args) => facade.execute(toolName, { id, args })
  const visible = async () =>
    value(await facade.schemas()).map(({ value, count }) => {
      assert.equal(count, 1)
      // Model schemas cross a JSON boundary; runtime snapshots use null prototypes.
      return JSON.parse(JSON.stringify(value))
    })
  const old = runtime.inspect().instances
  const hold = dsh.hold('managed-held', 'post-execute', () => invoke('managed-held', requests[0]))
  const beforeDispatch = dsh.hold('managed-dispatch', 'dispatch', () =>
    invoke('managed-dispatch', requests[0]),
  )
  try {
    assert.deepEqual(await visible(), reference.schemas)
    assert.deepEqual(dsh.tools().schemas(), [])
    const replies = await Promise.all(requests.map((args, id) => invoke('managed-' + id, args)))
    assert.deepEqual(replies.map(value), reference.replies)
    assert.deepEqual(await hold.entered, reference.replies[0])
    await beforeDispatch.entered

    let restarted = false
    const restart = runtime.restart(prompt).then(() => {
      restarted = true
    })
    await tick()
    assert.equal(restarted, false)
    const draining = runtime.inspect().instances
    assert.deepEqual(
      draining.map(({ generation, phase }) => ({ generation, phase })),
      old.map(({ generation }) => ({ generation, phase: 'draining' })),
    )
    assert.equal((await facade.schemas()).kind, 'absent')
    assert.equal((await invoke('managed-rejected', requests[0])).kind, 'absent')

    beforeDispatch.release()
    assert.deepEqual(value(await beforeDispatch.pending), reference.replies[0])
    assert.equal(restarted, false)
    hold.release()
    assert.deepEqual(value(await hold.pending), reference.replies[0])
    await restart
    const fresh = runtime.inspect().instances
    assert.equal(fresh.length, old.length)
    for (const [index, { generation, instance, phase }] of fresh.entries()) {
      assert.equal(instance, old[index].instance)
      assert.notEqual(generation, old[index].generation)
      assert.equal(phase, 'active')
    }
    assert.deepEqual(await visible(), reference.schemas)
    assert.deepEqual(value(await invoke('managed-fresh', requests[0])), reference.replies[0])

    await runtime.dispose(registration)
    assert.deepEqual(await visible(), [])
    assert.equal((await invoke('managed-removed', requests[0])).kind, 'absent')
    registration = mount({ ...initial, promptLanguage: 'zh' })
    await runtime.settle()
    assert.deepEqual(await visible(), reference.localizedCatalog)
    await runtime.dispose(registration)
    registration = mount({ ...initial, disabledTools: [toolName] })
    await runtime.settle()
    assert.deepEqual(await visible(), [])
  } finally {
    hold.release()
    beforeDispatch.release()
    await Promise.allSettled([hold.pending, beforeDispatch.pending])
    await runtime.dispose(registration)
    await runtime.dispose(tools)
    await runtime.dispose(prompt)
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
    await dsh.close()
  }
}

put('https://example.invalid/cordis-1', 'Cordis generations', 'Local SQLite replay.')
put('https://example.invalid/cordis-2', 'Cordis plugins', 'Another locally cached page.')
const initial = { promptLanguage: 'en', disabledTools: [] }
const reference = await nativeCase(initial)
assert.equal(reference.replies[0].value.hits.length, 2)
assert.equal(reference.replies[1].value.hits.length, 1)
assert.equal(reference.replies[2].value.hits.length, 0)
assert.equal(reference.replies[3].isError, true)
await managedCase(initial, reference)
console.log('cache_search parity and provider-restart comparison passed')
