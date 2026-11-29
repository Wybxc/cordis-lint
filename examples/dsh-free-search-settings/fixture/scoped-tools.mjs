import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { realpath } from 'node:fs/promises'
import { fileURLToPath } from 'node:url'
import { Context } from '@deepseek-ai/cordis'
import { createScope, scopeOf } from '@deepseek-ai/dsh-scope'
import SystemPrompt from '@deepseek-ai/dsh-system-prompt'
import Tools from '@deepseek-ai/dsh-tools'

export const echoName = 'fixture_echo'
export const reportName = 'fixture_report'
const localName = 'fixture_alpha_note'
const versions = Object.freeze({
  '@deepseek-ai/cordis': '4.1.0',
  '@deepseek-ai/dsh-scope': '0.2.2-rc.5',
  '@deepseek-ai/dsh-system-prompt': '0.2.2-rc.5',
  '@deepseek-ai/dsh-tools': '0.2.2-rc.5',
})

function fixtureTool(name) {
  return {
    name,
    description: 'In-process scope demonstration',
    parameters: { type: 'object', properties: {}, additionalProperties: false },
    output: {
      schema: { type: 'string' },
      render: (_, value) => [{ type: 'text', text: String(value) }],
    },
    async execute() {
      return name
    },
  }
}

/** Boots DSH Tools in a fresh Cordis context and creates scopes with the published Scope API. */
export async function openScopedTools() {
  for (const [name, version] of Object.entries(versions)) {
    const manifest = new URL('./node_modules/' + name + '/package.json', import.meta.url)
    assert.equal(JSON.parse(readFileSync(manifest, 'utf8')).version, version)
  }
  const root = new Context()
  try {
    await root.plugin(SystemPrompt, { includeHarnessIdentity: false })
    await root.plugin(Tools, {})
    await root.plugin({
      inject: ['tools'],
      apply(ctx) {
        ctx.tools.register(fixtureTool(echoName))
        ctx.tools.register(fixtureTool(reportName))
      },
    })
    const owner = await root.plugin({
      name: 'fixture scopes host',
      inject: ['tools'],
      apply() {},
    })
    function mint() {
      const key = Object.freeze(Object.create(null))
      const scope = createScope(owner.ctx, key)
      assert.equal(scopeOf(scope.ctx), key)
      return { key, scope }
    }

    return {
      root,
      mint,
      register: (target, name) => target.scope.ctx.tools.register(fixtureTool(name)),
      restrict: (target, filter) => target.scope.ctx.tools.restrict(filter),
      names: (target) =>
        root.tools
          .schemas(target?.key)
          .map(({ name }) => name)
          .sort(),
      lookup: (name, target) => root.tools.get(name, target?.key),
      close: () => root.fiber.dispose(),
    }
  } catch (error) {
    await root.fiber.dispose()
    throw error
  }
}

export async function runScopedToolsEvidence() {
  const host = await openScopedTools()
  const alpha = host.mint()
  const beta = host.mint()
  assert.notEqual(alpha.key, beta.key)
  const global = [echoName, reportName]
  const snapshots = {}
  const report = () => [host.names(alpha), host.names(beta), host.names()]
  try {
    assert.throws(() => host.root.tools.restrict({ deny: [echoName] }), /requires a scoped context/)
    assert.throws(() => host.restrict(alpha, {}), /no-op/)
    assert.deepEqual(report(), [global, global, global])

    // Restrictions with the same filter still have independent exact disposers.
    const alphaFirst = host.restrict(alpha, { deny: [echoName] })
    const alphaSecond = host.restrict(alpha, { deny: [echoName] })
    const betaRestriction = host.restrict(beta, { deny: [echoName] })
    snapshots.independent = report()
    assert.deepEqual(snapshots.independent, [[reportName], [reportName], global])
    alphaFirst()
    alphaFirst()
    assert.deepEqual(report(), snapshots.independent)
    alphaSecond()
    snapshots.afterExactDisposer = report()
    assert.deepEqual(snapshots.afterExactDisposer, [global, [reportName], global])

    // The plugin has its own real Cordis lifecycle. It owns the exact receipt
    // for the restriction it installs under an already-live DSH scope.
    const plugin = await host.root.plugin({
      name: 'fixture restriction owner',
      apply(ctx) {
        ctx.effect(() => host.restrict(beta, { deny: [reportName] }))
      },
    })
    snapshots.beforePluginClose = report()
    assert.deepEqual(snapshots.beforePluginClose, [global, [], global])
    await plugin.dispose()
    snapshots.afterPluginClose = report()
    assert.deepEqual(snapshots.afterPluginClose, [global, [reportName], global])
    assert.ok(host.lookup(reportName, beta))

    // The scope itself owns its native registrations irrespective of any
    // separately declared plugin ownership bookkeeping.
    let alphaPluginReleased = false
    const alphaPlugin = await host.root.plugin({
      name: 'fixture scope-first restriction owner',
      apply(ctx) {
        ctx.effect(() => {
          const withdraw = host.restrict(alpha, { deny: [reportName] })
          return () => {
            alphaPluginReleased = true
            withdraw()
          }
        })
      },
    })
    host.register(alpha, localName)
    assert.deepEqual(host.names(alpha), [localName, echoName].sort())
    assert.equal(host.lookup(localName, beta), undefined)
    await Promise.all([alpha.scope.dispose(), alpha.scope.dispose()])
    snapshots.afterScopeClose = report()
    assert.deepEqual(snapshots.afterScopeClose, [global, [reportName], global])
    assert.equal(host.lookup(localName, alpha), undefined)
    assert.equal(alphaPluginReleased, false)
    await alphaPlugin.dispose()
    assert.equal(alphaPluginReleased, true)
    assert.deepEqual(report(), snapshots.afterScopeClose)

    await beta.scope.dispose()
    betaRestriction() // exact disposer is already withdrawn by scope teardown
    snapshots.afterBothClose = report()
    assert.deepEqual(snapshots.afterBothClose, [global, global, global])
    return { versions, snapshots }
  } finally {
    await Promise.all([alpha.scope.dispose(), beta.scope.dispose()])
    await host.close()
  }
}

if (process.argv[1] && (await realpath(process.argv[1])) === fileURLToPath(import.meta.url)) {
  console.log(JSON.stringify(await runScopedToolsEvidence()))
}
