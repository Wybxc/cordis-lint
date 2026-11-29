import assert from 'node:assert/strict'
import { EventEmitter, once } from 'node:events'
import { readFile, writeFile } from 'node:fs/promises'
import { createRequire } from 'node:module'
import { pathToFileURL } from 'node:url'
import { executeToolBatch, ToolExecutionPipeline } from '@deepseek-ai/dsh-tools/pipeline'
import { createHost, mountManagedIngress, publishedBridge } from './published-host.mjs'
import { managedBridge, namespace } from './managed-routes.ts'
import { Client, LocalizedTool, ProfileFeed, ProfileUpdate, ToolClient } from './managed-tools.ts'

const work = process.env.DSH_HOME
const chronologyFile = process.env.CORDIS_DSH_CHRONOLOGY
assert.ok(work && process.env.RESEARCH_CACHE_DIR, 'Start the test with the fixture launcher.')
const require = createRequire(import.meta.url)
const upstream = pathToFileURL(require.resolve('dsh-free-search/package.json'))
const { put } = await import(new URL('./lib/cache.js', upstream))
const { registerResearchTool } = await import(new URL('./lib/research.js', upstream))
const { stripLoneSurrogates } = await import(new URL('./lib/safe_text.js', upstream))
const toolName = 'cache_search'
const query = 'Cordis'
put('https://example.invalid/coupled', 'Cordis managed settings', 'A page kept in the real cache.')

const wireCall = (id, query, signal = new AbortController().signal) => ({
  signal,
  calls: [{ type: 'tool_call', id, name: toolName, arguments: JSON.stringify({ query }) }],
})

const output = (batch) => {
  assert.equal(batch.results.length, 1)
  const reply = batch.results[0].result
  assert.equal(reply.isError, false, JSON.stringify(reply.error))
  assert.equal(reply.value.hits[0].url, 'https://example.invalid/coupled')
  return reply
}

async function revision(host, change) {
  const response = await (change
    ? host.request('mutate', { body: JSON.stringify(change) })
    : host.request('describe'))
  assert.equal(response.status, 200)
  const reply = await response.json()
  assert.equal(reply.ok, true, JSON.stringify(reply))
  return change ? reply.value : reply.value.namespaces[0]
}

const edit = (revision, language) => ({
  ns: namespace,
  expectedRevision: revision,
  ops: [{ op: 'set', path: ['promptLanguage'], value: language }],
})

async function nativeCase() {
  const host = await createHost(work, 'native')
  try {
    const tool = async () => {
      const found = (await host.root.systemPrompt.assemble()).tools.find(
        ({ name }) => name === toolName,
      )
      assert.ok(found)
      assert.deepEqual(
        found,
        host.root.tools.schemas().find(({ name }) => name === toolName),
      )
      return found
    }
    const before = await revision(host)
    const fiber = host.entry(namespace).fiber
    const preference = fiber.effectiveConfig.promptLanguage
    assert.equal(preference.get(), 'en')
    const english = await tool()
    const first = output(await host.root.tools.execute(wireCall('before', query)))
    const after = await revision(host, edit(before.revision, 'zh'))
    assert.equal(after.value.promptLanguage, 'zh')
    assert.equal(host.entry(namespace).fiber, fiber)
    assert.equal(fiber.effectiveConfig.promptLanguage, preference)
    assert.equal(preference.get(), 'zh')
    assert.match(await readFile(host.patch, 'utf8'), /promptLanguage: zh/)
    const chinese = await tool()
    assert.notEqual(chinese.description, english.description)
    assert.notEqual(
      chinese.parameters.properties.query.description,
      english.parameters.properties.query.description,
    )
    const second = output(await host.root.tools.execute(wireCall('after', query)))
    assert.deepEqual(second, first)
    return { english, chinese, result: second }
  } finally {
    await host.close()
  }
}

function buildPublishedTool(snapshot) {
  let description
  registerResearchTool(
    {
      inject(dependencies, activate) {
        assert.deepEqual(dependencies, ['tools'])
        activate({
          effect: (effect) => effect(),
          tools: {
            register(definition) {
              assert.equal(definition.name, toolName)
              assert.equal(description, undefined)
              description = definition
              return () => {
                description = undefined
              }
            },
          },
        })
      },
    },
    {
      ns: namespace,
      getConfig: () => snapshot,
      isToolDisabled: (name) => name !== toolName,
      wrapUntrustedBlock: (text) => {
        const safe = stripLoneSurrogates(String(text ?? ''))
        return (
          '<untrusted-web-content>\n' +
          safe.replace(/<\/?untrusted-web-content>/gi, '') +
          '\n</untrusted-web-content>'
        )
      },
    },
  )
  assert.ok(description)
  return description
}

async function startFeed(host, runtime) {
  let pending = Promise.withResolvers()
  const publishes = new EventEmitter()
  let stopping = false
  let current
  let latest = -1
  const notify = () => pending.resolve()
  const listener = await host.root.plugin((ctx) => {
    ctx.on('settings/document-updated', (name) => {
      if (name === namespace) notify()
    })
  })
  // This worker starts at the host boundary. A DSH event only wakes it,
  // including when the event originated in an active managed invocation.
  const worker = (async () => {
    try {
      while (!stopping) {
        await pending.promise
        pending = Promise.withResolvers()
        if (stopping) return
        const observed = host.root.settings
          .describe({ redactSecrets: true })
          .find(({ ns }) => ns === namespace)
        assert.ok(observed)
        if (observed.revision <= latest) continue
        const { promptLanguage } = observed.value
        assert.ok(promptLanguage === 'en' || promptLanguage === 'zh')
        const previous = current
        current = runtime.install(ProfileUpdate, { revision: observed.revision, promptLanguage })
        if (previous) await runtime.dispose(previous)
        await runtime.settle()
        latest = observed.revision
        publishes.emit('published')
      }
    } finally {
      if (current) await runtime.dispose(current)
    }
  })()
  void worker.catch(() => {})
  notify()
  return {
    async reached(revision) {
      while (latest < revision) {
        const signal = new AbortController()
        try {
          await Promise.race([
            once(publishes, 'published', { signal: signal.signal }),
            worker.then(() => {
              throw new Error('Profile feed closed')
            }),
          ])
        } finally {
          signal.abort()
        }
      }
    },
    async close() {
      stopping = true
      await listener.dispose()
      notify()
      await worker
    },
  }
}

async function managedCase(reference) {
  const { makeRoutes, authRejection, source } = await publishedBridge(work)
  const host = await createHost(work, 'managed', source)
  const managed = await managedBridge(
    {
      settings: host.root.settings,
      connection: host.root.connection,
      onMutation() {},
    },
    makeRoutes,
    [ProfileFeed, ProfileUpdate, LocalizedTool, ToolClient],
    { traceChronological: chronologyFile !== undefined },
  )
  const runtime = managed.runtime
  const handles = [runtime.install(ProfileFeed, undefined)]
  let feed, removeEditor, heldCall
  const holdEntered = Promise.withResolvers()
  const letFinish = Promise.withResolvers()
  try {
    const selectedSchemas = new WeakMap()
    // DSH selects tool schemas synchronously for a specific assembly context.
    // Only the publication leased by this turn can supply that context.
    await host.root.plugin({
      inject: ['systemPrompt'],
      apply(ctx) {
        ctx.systemPrompt.tools((context) => {
          const schema = selectedSchemas.get(context)
          return { schemas: schema === undefined ? [] : [schema] }
        })
      },
    })
    await mountManagedIngress(host, managed, authRejection)
    removeEditor = await managed.mount()
    feed = await startFeed(host, runtime)
    const initial = await revision(host)
    await feed.reached(initial.revision)
    handles.push(
      runtime.install(LocalizedTool, {
        build: buildPublishedTool,
        async assemble(schema) {
          const context = {}
          selectedSchemas.set(context, schema)
          try {
            const { tools } = await host.root.systemPrompt.assemble(context)
            assert.equal(tools.length, 1)
            assert.equal(tools[0].name, toolName)
            return tools[0]
          } finally {
            selectedSchemas.delete(context)
          }
        },
        async run(definition, input) {
          const pipeline = new ToolExecutionPipeline(host.root, {
            get: (name) => (name === definition.name ? definition : undefined),
          })
          return output(
            await executeToolBatch(wireCall(input.id, input.query, input.signal), pipeline, () => 10),
          )
        },
      }),
    )
    handles.push(runtime.install(ToolClient, undefined))
    await runtime.settle()
    assert.deepEqual(host.root.tools.schemas(), [])
    const client = runtime.bind(Client)
    const fresh = async (input) => {
      const answer = await client.turn(input)
      assert.equal(answer.kind, 'value')
      return answer.value
    }
    const first = await fresh({ id: 'en', query })
    assert.deepEqual(first, {
      before: reference.english,
      result: reference.result,
      after: reference.english,
    })
    const old = runtime.inspect().instances.find((row) => row.component === 'reactive Free Search tool')
    const held = fresh({
      id: 'held',
      query,
      hold: { entered: holdEntered.resolve, resume: letFinish.promise },
    })
    heldCall = held
    await Promise.race([
      holdEntered.promise,
      held.then(() => {
        throw new Error('Expected an active publication hold')
      }),
    ])
    const persisted = await revision(host, edit(initial.revision, 'zh'))
    assert.equal(persisted.value.promptLanguage, 'zh')
    assert.match(await readFile(host.patch, 'utf8'), /promptLanguage: zh/)
    await feed.reached(persisted.revision)
    const updated = runtime
      .inspect()
      .instances.find((row) => row.component === 'reactive Free Search tool')
    assert.equal(updated.instance, old.instance)
    assert.equal(updated.generation, old.generation)
    const second = await fresh({ id: 'zh', query })
    assert.deepEqual(second, {
      before: reference.chinese,
      result: reference.result,
      after: reference.chinese,
    })
    const stale = await host.request('mutate', { body: JSON.stringify(edit(initial.revision, 'en')) })
    assert.equal(stale.status, 200)
    assert.equal((await stale.json()).code, 'settings-conflict')
    assert.match(await readFile(host.patch, 'utf8'), /promptLanguage: zh/)
    letFinish.resolve()
    assert.deepEqual(await held, first)
    assert.deepEqual(runtime.inspect().cleanupFailures, [])
    console.log(
      JSON.stringify(
        {
          settingsRevisions: [initial.revision, persisted.revision],
          sameManagedGeneration: true,
          heldMetadata: 'en before and en after actual SQLite query',
          freshMetadata: 'zh before and zh after actual SQLite query',
          nativeParity: true,
        },
        null,
        2,
      ),
    )
  } finally {
    letFinish.resolve()
    await heldCall?.catch(() => {})
    await removeEditor?.()
    await feed?.close()
    for (const handle of handles.reverse()) await runtime.dispose(handle)
    await managed.close()
    await host.close()
  }

  if (chronologyFile) {
    await runtime.drainRetired()
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
    await writeFile(chronologyFile, JSON.stringify(runtime.takeChronologicalTrace()))
  }
}

await managedCase(await nativeCase())
