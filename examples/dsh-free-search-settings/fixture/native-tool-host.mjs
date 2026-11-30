import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'

const versions = Object.freeze({
  '@deepseek-ai/cordis': '4.1.0',
  '@deepseek-ai/dsh-scope': '0.2.2-rc.5',
  '@deepseek-ai/dsh-system-prompt': '0.2.2-rc.5',
  '@deepseek-ai/dsh-tool-executor-native': '0.2.2-rc.5',
  '@deepseek-ai/dsh-tools': '0.2.2-rc.5',
})

export const nativeToolHostSources = Object.freeze({
  '@deepseek-ai/cordis': '627409afa06a265f7253200d3bc4648e88805c39fd3768568eb9b9518a31fe8f',
  '@deepseek-ai/dsh-scope': '2829df71d76e08941457d4dd173eac60783e55354921137c8b75e8b5c0d2ecca',
  '@deepseek-ai/dsh-system-prompt': '619c2f5d6291377e85eb2a682476ab5fa96a2c5e03230fbf0ed6c4d06fa704ac',
  '@deepseek-ai/dsh-tool-executor-native':
    'db667cb6545bb642bc2609d49f797b1d7e852e4197d5d38bf541abc7ec078599',
  '@deepseek-ai/dsh-tools': 'bf71a6ce1e95c5dfba06be7f69827bab19c5d2d9cf272875d92013ba2a8dadb0',
  '@deepseek-ai/dsh-tools/pipeline': '679072e59502fc211ac2336f5b3146a96c98636b30846ec70433db42d82a7abb',
})

/** Mount the pinned in-process DSH registry and executor in an actual DSH scope. */
export async function openNativeToolHost({ name = 'fixture_tool', execute }) {
  for (const [dependency, version] of Object.entries(versions)) {
    const manifest = new URL('./node_modules/' + dependency + '/package.json', import.meta.url)
    assert.equal(JSON.parse(readFileSync(manifest, 'utf8')).version, version)
  }
  for (const [entry, expected] of Object.entries(nativeToolHostSources)) {
    const source = readFileSync(new URL(import.meta.resolve(entry)))
    assert.equal(createHash('sha256').update(source).digest('hex'), expected, entry)
  }
  const [
    { Context },
    { createScope, scopeOf },
    { default: SystemPrompt },
    NativeExecutor,
    { default: Tools },
  ] = await Promise.all([
    import('@deepseek-ai/cordis'),
    import('@deepseek-ai/dsh-scope'),
    import('@deepseek-ai/dsh-system-prompt'),
    import('@deepseek-ai/dsh-tool-executor-native'),
    import('@deepseek-ai/dsh-tools'),
  ])
  const root = new Context()
  try {
    await root.plugin(SystemPrompt, { includeHarnessIdentity: false })
    await root.plugin(Tools, {})
    const owner = await root.plugin({
      name: 'fixture native tool host',
      inject: ['tools'],
      apply() {},
    })
    // This fixture needs the routing identity, without an Agent session or model transport.
    const key = Object.freeze(Object.create(null))
    const scope = createScope(owner.ctx, key)
    assert.equal(scopeOf(scope.ctx), key)
    const executor = await scope.ctx.plugin(NativeExecutor)
    assert.equal(scopeOf(executor.ctx), key)
    function register(execute) {
      assert.equal(typeof execute, 'function')
      const tool = {
        name,
        description: 'In-process lifecycle fixture tool',
        parameters: { type: 'object', properties: {}, additionalProperties: true },
        output: {
          schema: {},
          render: (_, value) => [{ type: 'text', text: JSON.stringify(value) }],
        },
        execute,
      }
      const withdraw = scope.ctx.tools.register(tool)
      assert.equal(root.tools.get(name, key), tool)
      assert.equal(root.tools.get(name), undefined)
      return withdraw
    }
    const withdraw = register(execute)
    let next = 1
    let closing
    return {
      key,
      scope,
      root,
      register,
      resolve(signal = new AbortController().signal) {
        return root.tools.resolve({
          agent: key,
          signal,
          modelSelection: { provider: 'fixture', model: 'fixture' },
        })
      },
      async invoke(args, signal, id = 'fixture-call-' + next++, toolSet) {
        const batch = await root.tools.execute({
          agent: key,
          signal,
          ...(toolSet !== undefined && { toolSet }),
          calls: [{ type: 'tool_call', id, name, arguments: JSON.stringify(args) }],
        })
        assert.equal(batch.results.length, 1)
        const [{ callId, result }] = batch.results
        assert.equal(callId, id)
        return result
      },
      withdraw,
      close: () => (closing ??= scope.dispose().finally(() => root.fiber.dispose())),
    }
  } catch (error) {
    await root.fiber.dispose()
    throw error
  }
}
