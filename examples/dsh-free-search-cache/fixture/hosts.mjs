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

export const toolName = 'cache_search'
const namespace = 'web-search-free'
export const requests = [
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
    calls: [
      {
        type: 'tool_call',
        id,
        name: toolName,
        arguments: JSON.stringify(args),
      },
    ],
  }
}

function result(batchResult) {
  assert.equal(batchResult.results.length, 1)
  return batchResult.results[0].result
}

export function value(selection) {
  assert.equal(selection.kind, 'value')
  return selection.value
}

async function setupDsh() {
  const root = new Context()
  let prompt = await root.plugin(SystemPrompt, {
    includeHarnessIdentity: false,
  })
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
      prompt = await root.plugin(SystemPrompt, {
        includeHarnessIdentity: false,
      })
      await tick()
    },
    tools: () => root.tools,
    schemas: async () => (await root.systemPrompt.assemble()).tools,
    close: () => root.fiber.dispose(),
  }
}

export async function createNativePath(initial) {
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
  const registration = await dsh.root.plugin(plugin)
  const invoke = async (id, args) => result(await dsh.tools().execute(batch(id, args)))
  return {
    dsh,
    plugin,
    registration,
    invoke,
    skippedReapplications: () => reapplies,
    configure(next) {
      configuration = next
      dsh.root.emit('settings/document-updated', namespace)
    },
  }
}

export async function createManagedPath(initial) {
  const dsh = await setupDsh()
  const runtime = createLifecycleRuntime({
    roots: [PromptProvider, ToolsProvider, CacheSearch],
  })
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
  const registration = mount(initial)
  await runtime.settle()
  const facade = runtime.bind(Tools)
  const invoke = (id, args) => facade.execute(toolName, { id, args })
  return { dsh, runtime, prompt, tools, mount, registration, facade, invoke }
}

export function seedCache() {
  put('https://example.invalid/cordis-1', 'Cordis generations', 'Local SQLite replay.')
  put('https://example.invalid/cordis-2', 'Cordis plugins', 'Another locally cached page.')
}
