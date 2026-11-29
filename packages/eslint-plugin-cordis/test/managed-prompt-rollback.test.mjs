import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { createLifecycleRuntime, defineComponent, defineService, multicast } from 'cordis-safe'
import { analyzeEffectsSource } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const Prompt = defineService('prompt notifications', { changed: multicast() })
const Provider = defineComponent({ name: 'prompt sink', exports: [Prompt] }, (ctx) => {
  ctx.provide(Prompt)
})

const Subscribers = defineComponent(
  { name: 'independent prompt subscriber', requires: [Prompt] },
  (ctx, notified) => {
    ctx.use(Prompt).changed(() => {
      notified.push('independent')
    })
  },
)

function scenario(run, { maxEffects, delayRelease = false } = {}) {
  const notified = []
  const failure = new Error('occupied prompt section')
  const audit = []
  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  const Subject = defineComponent(
    { name: 'attempted prompt subscriber', requires: [Prompt], maxEffects },
    (ctx) => {
      const register = () =>
        ctx.use(Prompt).changed(() => {
          notified.push('attempted')
        })
      const hold = () => {
        if (!delayRelease) return
        ctx.acquire({
          acquire: () => true,
          async release() {
            entered.resolve()
            await resume.promise
          },
        })
      }
      const host = () => {
        audit.push('host')
        throw failure
      }
      run(ctx, register, hold, host, audit)
    },
  )
  const runtime = createLifecycleRuntime({
    roots: [Provider, Subscribers, Subject],
    traceLifecycle: true,
  })
  const roots = [runtime.install(Provider, undefined), runtime.install(Subscribers, notified)]
  const handle = runtime.install(Subject, undefined)

  return {
    runtime,
    notified,
    audit,
    failure,
    entered,
    resume,
    async notify() {
      return runtime.bind(Prompt).changed(undefined)
    },
    async finish() {
      resume.resolve()
      await runtime.dispose(handle)
      for (const root of roots.reverse()) await runtime.dispose(root)
    },
  }
}

function undoByToken(trace, token) {
  return trace.find(({ kind, token: current }) => kind === 'undo' && current === token)
}

function registry(trace) {
  return trace.filter(({ kind, resource }) => kind === 'own' && resource === 'registry')
}

function order(trace, ...steps) {
  const indexes = steps.map((step) => trace.indexOf(step))
  assert.ok(
    indexes.every((index, position) => index >= 0 && (!position || indexes[position - 1] < index)),
  )
}

const release = () => {}

test('a caught managed acquisition fault makes its staged token ineligible before undo', async () => {
  const live = scenario(
    (ctx, register, hold, host, audit) => {
      register()
      hold()
      try {
        ctx.acquire({ acquire: host, release })
      } catch (error) {
        audit.push(error.message)
      }
      audit.push('continued after catch')
    },
    { delayRelease: true },
  )
  try {
    await live.entered.promise
    assert.deepEqual(live.audit, ['host', 'occupied prompt section', 'continued after catch'])
    const result = await live.notify()
    assert.equal(result.kind, 'delivered')
    assert.equal(result.fulfilled, 1)
    assert.deepEqual(live.notified, ['independent'])

    const prefix = live.runtime.takeLifecycleTrace()
    const [independent, attempted] = registry(prefix)
    assert.ok(independent && attempted)
    assert.notEqual(independent.token, attempted.token)
    assert.deepEqual(independent.binding, attempted.binding)
    assert.equal(independent.position, attempted.position)
    const failed = prefix.find(({ kind }) => kind === 'fault')
    assert.equal(failed.generation, attempted.generation)
    const refusedEffect = prefix.find(
      ({ kind, generation, successful }) =>
        kind === 'effect-end' && generation === attempted.generation && !successful,
    )
    const dispatch = prefix.find(({ kind }) => kind === 'select')
    order(prefix, attempted, refusedEffect, failed, dispatch)
    assert.deepEqual(dispatch.registrations, [independent.token])
    assert.equal(undoByToken(prefix, attempted.token), undefined)

    live.resume.resolve()
    await live.runtime.settle()
    const suffix = live.runtime.takeLifecycleTrace()
    assert.ok(undoByToken(suffix, attempted.token))
    assert.equal(undoByToken(suffix, independent.token), undefined)
    const snapshot = live.runtime.inspect()
    assert.deepEqual(snapshot.cleanupFailures, [])
    assert.notEqual(
      snapshot.instances.find(({ failure }) => failure === live.failure),
      undefined,
    )
  } finally {
    await live.finish()
  }
})

test('pre-gate failure and internally recovered driver errors can publish the registration', async () => {
  const scenarios = [
    {
      run(ctx, register, _hold, host, audit) {
        register()
        try {
          ctx.acquire(host())
        } catch (error) {
          audit.push(error.message)
        }
      },
      effects: [true],
      audit: ['host', 'occupied prompt section'],
    },
    {
      run(ctx, register, _hold, host, audit) {
        register()
        ctx.acquire({
          acquire() {
            try {
              return host()
            } catch (error) {
              audit.push(error.message)
              return 'fallback'
            }
          },
          release(value) {
            audit.push('release:' + value)
          },
        })
      },
      effects: [true, true],
      audit: ['host', 'occupied prompt section', 'release:fallback'],
    },
  ]
  for (const { run, effects, audit } of scenarios) {
    const live = scenario(run)
    try {
      await live.runtime.settle()
      const result = await live.notify()
      assert.equal(result.kind, 'delivered')
      assert.equal(result.fulfilled, 2)
      assert.deepEqual(live.notified, ['independent', 'attempted'])
      const trace = live.runtime.takeLifecycleTrace()
      const [independent, attempted] = registry(trace)
      assert.ok(independent && attempted)
      assert.equal(
        trace.some(({ kind }) => kind === 'fault'),
        false,
      )
      const dispatch = trace.find(({ kind }) => kind === 'select')
      assert.deepEqual(dispatch.registrations, [independent.token, attempted.token])
      assert.deepEqual(
        trace
          .filter(
            ({ kind, generation }) => kind === 'effect-end' && generation === attempted.generation,
          )
          .map(({ successful }) => successful),
        effects,
      )
    } finally {
      await live.finish()
    }
    assert.deepEqual(live.audit, audit)
  }
})

test('a budget refusal and a failure before registration have different rollback evidence', async () => {
  const budget = scenario(
    (ctx, register, _hold, host) => {
      register()
      ctx.acquire({ acquire: host, release })
    },
    { maxEffects: 1 },
  )
  const earlier = scenario((ctx, register, _hold, host) => {
    ctx.acquire({ acquire: host, release })
    register()
  })
  try {
    await Promise.all([budget.runtime.settle(), earlier.runtime.settle()])
    for (const live of [budget, earlier]) {
      const result = await live.notify()
      assert.equal(result.kind, 'delivered')
      assert.equal(result.fulfilled, 1)
      assert.deepEqual(live.notified, ['independent'])
    }
    assert.deepEqual(budget.audit, [])
    assert.deepEqual(earlier.audit, ['host'])
    const limited = budget.runtime.takeLifecycleTrace()
    const [, attempted] = registry(limited)
    assert.ok(attempted)
    const budgetFault = limited.find(({ kind }) => kind === 'fault')
    order(limited, attempted, budgetFault, undoByToken(limited, attempted.token))
    assert.equal(
      limited.some(
        ({ kind, generation, successful }) =>
          kind === 'effect-end' && generation === budgetFault.generation && !successful,
      ),
      false,
    )
    const early = earlier.runtime.takeLifecycleTrace()
    const earlyFault = early.find(({ kind }) => kind === 'fault')
    assert.ok(earlyFault)
    assert.equal(registry(early).length, 1)
    assert.equal(
      early.some(({ kind, generation }) => kind === 'undo' && generation === earlyFault.generation),
      false,
    )
  } finally {
    await Promise.all([budget.finish(), earlier.finish()])
  }
})

const registration = 'ctx.use(Prompt).changed(() => { notified.push([mode, id]) })'
const acquisition =
  'ctx.acquire({ acquire: () => host.register(mode), release: (dispose) => dispose() })'

function managedSource({
  protocol = "defineService('prompt notifications', { changed: multicast() })",
  prefix = '',
  maxEffects,
  body = [registration, acquisition].join('\n'),
} = {}) {
  return `
import { defineComponent, defineService, multicast, operation } from 'cordis-safe'
export function makeMode(host, notified) {
  const Prompt = ${protocol}
  ${prefix}
  return defineComponent({ name: 'prompt mode', requires: [Prompt]${maxEffects === undefined ? '' : ', maxEffects: ' + maxEffects} }, (ctx, { mode, id }) => {
    ${body}
  })
}
`
}

test('staged rollback source evidence requires exact registration and a later managed acquisition gate', (context) => {
  const directory = fileURLToPath(new URL('.', import.meta.url))
  const root = mkdtempSync(join(directory, '.cordis-test-staged-rollback-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  const cases = {
    straight: managedSource(),
    caught: managedSource({ body: `${registration}\ntry { ${acquisition} } catch {}` }),
    exactBudget: managedSource({ maxEffects: 2 }),
    exhaustedBudget: managedSource({ maxEffects: 1 }),
    returnBeforeAcquisition: managedSource({ body: `${registration}\nreturn\n${acquisition}` }),
    throwBeforeAcquisition: managedSource({
      body: `${registration}\nthrow new Error('before the gate')\n${acquisition}`,
    }),
    factoryArgument: managedSource({
      body: `${registration}\ntry { ctx.acquire(host.makeDriver()) } catch {}`,
    }),
    beforeRegistration: managedSource({ body: `${acquisition}\n${registration}` }),
    unrelatedEffect: managedSource({
      body: `${registration}\n${acquisition.replace('ctx.acquire', 'ctx.start')}`,
    }),
    fakeReceiver: managedSource({
      body: `const decoy = { changed(handler) { handler() } }\n${registration.replace('ctx.use(Prompt)', 'decoy')}\n${acquisition}`,
    }),
    wrongGrant: managedSource({
      prefix: "const Other = defineService('prompt notifications', { changed: multicast() })",
      body: `${registration.replace('Prompt', 'Other')}\n${acquisition}`,
    }),
    reboundScope: managedSource({
      body: `ctx = host.replacement\n${registration}\n${acquisition}`,
    }),
    sameNamedOperation: managedSource({
      protocol: "defineService('prompt notifications', { changed: operation() })",
    }),
    conditionalRegistration: managedSource({ body: `if (mode) ${registration}\n${acquisition}` }),
    dynamicDriverField: managedSource({
      body: `${registration}\nctx.acquire({ get acquire() { return host.register }, release: () => {} })`,
    }),
  }
  const files = Object.fromEntries(Object.keys(cases).map((name) => [name, join(root, name + '.mjs')]))
  for (const [name, source] of Object.entries(cases)) writeFileSync(files[name], source)
  const program = ts.createProgram(Object.values(files), {
    allowJs: true,
    checkJs: false,
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
  })
  assert.deepEqual(
    program.getSyntacticDiagnostics().map(({ messageText }) => messageText),
    [],
  )
  for (const [name, file] of Object.entries(files)) {
    const source = program.getSourceFile(file)
    assert.ok(source, name)
    const candidates = analyzeEffectsSource(program, source).obligations.filter(
      ({ check, verdict }) => check === 'staged-rollback' && verdict === 'verified',
    )
    const known = name === 'straight' || name === 'caught' || name === 'exactBudget'
    assert.equal(candidates.length, known ? 1 : 0, name)
    if (!known) continue
    const [candidate] = candidates
    const { evidence } = candidate
    assert.equal(candidate.kind, 'direct-effects')
    assert.equal(candidate.phase, 'activation')
    assert.equal(candidate.conditionalOn, 'activation-driver-failure')
    assert.equal(evidence.kind, 'managed-staged-rollback')
    assert.deepEqual(evidence.premises, [
      'registration-admitted',
      'acquisition-driver-threw',
      'failed-episode-cleaned',
    ])
    const suffix = ({ line, column }) =>
      source.text.slice(source.getPositionOfLineAndCharacter(line - 1, column - 1))
    assert.ok(suffix(evidence.registration).startsWith(registration))
    assert.ok(suffix(evidence.acquisition).startsWith(acquisition))
    assert.ok(suffix(evidence.driverBody).startsWith('host.register(mode)'))
  }
})

test('the real managed prompt fixture exposes only a conditional staged rollback proof at its authored sites', () => {
  const config = fileURLToPath(
    new URL('../../../benchmarks/corpora/application-lifetime/tsconfig.native.json', import.meta.url),
  )
  const sourcePath = fileURLToPath(
    new URL('../../../examples/agent-harness/prompt-ownership-evidence.mjs', import.meta.url),
  )
  const read = ts.readConfigFile(config, ts.sys.readFile)
  assert.equal(read.error, undefined)
  const parsed = ts.parseJsonConfigFileContent(read.config, ts.sys, dirname(config))
  const program = ts.createProgram(parsed.fileNames, parsed.options)
  const source = program.getSourceFile(sourcePath)
  assert.ok(source)
  const report = analyzeEffectsSource(program, source)
  const staged = report.obligations.filter(({ check }) => check === 'staged-rollback')
  assert.equal(staged.length, 1)
  const [proof] = staged
  assert.equal(proof.verdict, 'verified')
  assert.equal(proof.conditionalOn, 'activation-driver-failure')
  const suffix = ({ line, column }) =>
    source.text.slice(source.getPositionOfLineAndCharacter(line - 1, column - 1))
  assert.match(suffix(proof.evidence.registration), /^ctx\.use\(Prompt\)\.changed\(/)
  assert.match(suffix(proof.evidence.acquisition), /^ctx\.acquire\(/)
  assert.match(suffix(proof.evidence.driverBody), /^host\.register\(stableName\(mode\), mode\)/)
  assert.ok(
    report.obligations.some(
      ({ check, phase, verdict }) =>
        check === 'managed-effects' && phase === 'activation' && verdict === 'unknown',
    ),
  )
})
