import assert from 'node:assert/strict'
import { realpath } from 'node:fs/promises'
import { fileURLToPath } from 'node:url'
import * as cordisSafe from '../../../packages/cordis-safe/lib/index.js'
import { echoName, openScopedTools, reportName } from './scoped-tools.mjs'

async function waitForRelease(entered, scope) {
  let timeout
  try {
    await Promise.race([
      entered,
      new Promise((_, reject) => {
        timeout = setTimeout(() => reject(new Error('No restriction release for ' + scope)), 5000)
      }),
    ])
  } finally {
    clearTimeout(timeout)
  }
}

export async function runScopedReactionEvidence(api = cordisSafe) {
  const { createLifecycleRuntime, defineComponent, defineService, select } = api
  const audit = []
  const targets = []
  const handles = []
  const captures = []
  const barriers = []
  const Scope = defineService('published DSH scope', {})
  const Subject = select(Scope, {})

  const AgentScope = defineComponent({ name: 'DSH agent scope', exports: [Scope] }, (ctx, target) => {
    ctx.acquire({
      acquire: () => target,
      async release(value) {
        assert.ok(host.lookup(echoName, value), 'Withdraw the restriction before native disposal.')
        assert.ok(host.lookup(value.localTool, value), 'The native scope must still be live.')
        audit.push('native-dispose:' + value.label)
        await value.scope.dispose()
        assert.equal(host.lookup(value.localTool, value), undefined)
      },
    })
    ctx.provide(Scope)
  })
  const Restriction = defineComponent(
    { name: 'DSH scoped tool restriction', requires: [Subject] },
    (ctx, { target, entered, resume }) => {
      ctx.acquire({
        // Cordis's callable disposer is also thenable. The lease owns it as data.
        acquire: () => ({ withdraw: host.restrict(target, { deny: [echoName] }) }),
        async release({ withdraw }) {
          entered.resolve()
          await resume.promise
          assert.equal(host.lookup(echoName, target), undefined)
          assert.ok(host.lookup(target.localTool, target), 'Native disposal raced the effect.')
          await withdraw()
          assert.ok(host.lookup(echoName, target))
          audit.push('restriction-withdrawn:' + target.label)
        },
      })
    },
  )
  const Plugin = defineComponent(
    { name: 'DSH tool policy plugin', reactions: [{ component: Restriction, subject: Subject }] },
    (ctx, name) => {
      ctx.acquire({
        acquire: () => name,
        release: (label) => {
          audit.push('plugin-dispose:' + label)
        },
      })
    },
  )
  const runtime = createLifecycleRuntime({
    roots: [AgentScope, Plugin],
    traceRetirementScheduling: true,
  })
  const host = await openScopedTools()

  function instanceIn(slot) {
    return runtime.inspect().instances.find(({ scope }) => scope.length === 1 && scope[0][1] === slot)
  }

  function install(component, config, slot) {
    const handle = runtime.install(component, config, { instance: slot })
    handles.push(handle)
    const instance = instanceIn(slot)
    assert.equal(instance?.phase, 'active')
    return { handle, slot, generation: instance.generation }
  }

  function agent(label, slot) {
    const target = { ...host.mint(), label, localTool: 'fixture_' + label + '_local' }
    targets.push(target)
    host.register(target, target.localTool)
    return { ...install(AgentScope, target, slot), target }
  }

  function attach(plugin, subject) {
    const owner = instanceIn(plugin.slot)
    const entered = Promise.withResolvers()
    const resume = Promise.withResolvers()
    const handle = runtime.react(plugin.handle, Restriction, subject.handle, {
      target: subject.target,
      entered,
      resume,
    })
    handles.push(handle)
    barriers.push(resume)
    const effect = runtime
      .inspect()
      .instances.find(
        ({ parent, dependencies }) =>
          parent === owner.instance &&
          dependencies.some(({ generation }) => generation === subject.generation),
      )
    assert.ok(effect)
    assert.equal(effect.phase, 'active')
    assert.equal(effect.scope[0][0], 'reaction')
    assert.deepEqual(effect.dependencies, [
      { service: 'published DSH scope', generation: subject.generation },
    ])
    captures.push({ owner: plugin.generation, subject: subject.generation, effect })
    return { effect, entered: entered.promise, resume }
  }

  function refused(plugin, subject) {
    const before = runtime.inspect()
    assert.throws(
      () => runtime.react(plugin.handle, Restriction, subject.handle, { target: subject.target }),
      (error) => error instanceof TypeError && /two live endpoint generations/.test(error.message),
    )
    assert.deepEqual(runtime.inspect(), before)
  }

  function assertTools(subject, expected) {
    assert.deepEqual(host.names(subject?.target), [...expected].sort())
  }

  function assertClosing({ effect }) {
    const row = runtime.inspect().instances.find(({ instance }) => instance === effect.instance)
    assert.equal(row?.phase, 'draining')
  }

  try {
    const first = install(Plugin, 'first', 0)
    const alpha = agent('alpha', 1)
    const beta = agent('beta', 2)
    // This independent native restriction must outlive either managed attachment.
    host.restrict(beta.target, { deny: [reportName] })
    const alphaEffect = attach(first, alpha)
    assertTools(alpha, [alpha.target.localTool, reportName])
    assertTools(beta, [beta.target.localTool, echoName])
    const betaEffect = attach(first, beta)
    assertTools(beta, [beta.target.localTool])
    assertTools(undefined, [echoName, reportName])

    runtime.requestDispose(alpha.handle)
    refused(first, alpha)
    const closeAlpha = runtime.dispose(alpha.handle)
    await waitForRelease(alphaEffect.entered, 'alpha')
    assertClosing(alphaEffect)
    assert.equal(instanceIn(first.slot).phase, 'active')
    assert.equal(instanceIn(beta.slot).phase, 'active')
    assert.deepEqual(audit, [])
    assertTools(alpha, [alpha.target.localTool, reportName])
    assertTools(beta, [beta.target.localTool])
    alphaEffect.resume.resolve()
    await closeAlpha
    assert.deepEqual(audit, ['restriction-withdrawn:alpha', 'native-dispose:alpha'])
    assertTools(alpha, [echoName, reportName]) // Lookup by the retired key shows only the global fallback.
    assertTools(beta, [beta.target.localTool])

    runtime.requestDispose(first.handle)
    refused(first, beta)
    const closeFirst = runtime.dispose(first.handle)
    await waitForRelease(betaEffect.entered, 'beta')
    assertClosing(betaEffect)
    assert.equal(instanceIn(beta.slot).phase, 'active')
    assertTools(beta, [beta.target.localTool])
    betaEffect.resume.resolve()
    await closeFirst
    assertTools(beta, [beta.target.localTool, echoName])
    assert.deepEqual(audit.slice(2), ['restriction-withdrawn:beta', 'plugin-dispose:first'])

    const second = install(Plugin, 'second', 0)
    const replacement = agent('replacement', alpha.slot)
    assert.notEqual(replacement.generation, alpha.generation)
    refused(second, alpha)
    assertTools(replacement, [replacement.target.localTool, echoName, reportName])
    const replacementEffect = attach(second, replacement)
    runtime.requestDispose(second.handle)
    refused(second, replacement)
    runtime.requestDispose(replacement.handle)
    refused(second, replacement)
    const closeBoth = Promise.all([runtime.dispose(second.handle), runtime.dispose(replacement.handle)])
    await waitForRelease(replacementEffect.entered, 'replacement')
    assertClosing(replacementEffect)
    assertTools(replacement, [replacement.target.localTool, reportName])
    assertTools(beta, [beta.target.localTool, echoName])
    assert.equal(audit.length, 4)
    replacementEffect.resume.resolve()
    await closeBoth
    assert.equal(audit[4], 'restriction-withdrawn:replacement')
    assert.deepEqual(audit.slice(5).sort(), ['native-dispose:replacement', 'plugin-dispose:second'])
    assertTools(replacement, [echoName, reportName])

    assertTools(beta, [beta.target.localTool, echoName])
    assertTools(undefined, [echoName, reportName])
    await runtime.dispose(beta.handle)
    assertTools(beta, [echoName, reportName])
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })

    const trace = runtime.takeLifecycleTrace()
    const attachments = trace.filter(({ kind }) => kind === 'attach-reaction')
    assert.equal(attachments.length, captures.length)
    for (const [index, { owner, subject, effect }] of captures.entries()) {
      const attachment = attachments[index]
      assert.equal(attachment.owner, owner)
      assert.equal(attachment.subject, subject)
      assert.equal(attachment.instance, effect.instance)
      const begin = trace.find(({ kind, instance }) => kind === 'begin' && instance === effect.instance)
      assert.deepEqual(begin?.view, [[attachment.service, subject]])
    }
    return { trace, chronology: runtime.takeChronologicalTrace(), audit, attachments }
  } finally {
    for (const barrier of barriers) barrier.resolve()
    try {
      await Promise.all(handles.reverse().map((handle) => runtime.dispose(handle)))
    } finally {
      try {
        await Promise.all(targets.map(({ scope }) => scope.dispose()))
      } finally {
        await host.close()
      }
    }
  }
}

if (process.argv[1] && (await realpath(process.argv[1])) === fileURLToPath(import.meta.url)) {
  const { trace, audit, attachments } = await runScopedReactionEvidence()
  console.log(JSON.stringify({ attachments: attachments.length, traceEvents: trace.length, audit }))
}
