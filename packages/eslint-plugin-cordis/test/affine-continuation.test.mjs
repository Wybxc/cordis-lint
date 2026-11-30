import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import test from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeEffectsSource, inspectEffectsCertificates } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const testDirectory = fileURLToPath(new URL('.', import.meta.url))
const setup = `
import {
  createLifecycleRuntime, defineComponent, defineService, executable, orderedContinuations, select,
  type Continuation, type DispatchResult,
} from 'cordis-safe'
const Pipeline = defineService('pipeline', {
  route: executable<[], string, string>(orderedContinuations()),
})
const Register = select(Pipeline, { activate: ['route'] })
const empty = { kind: 'absent' } as const
`

function fixture(context, source, files = {}) {
  const root = mkdtempSync(join(testDirectory, '.cordis-test-affine-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  for (const [name, contents] of Object.entries({ 'main.ts': source, ...files })) {
    writeFileSync(join(root, name), contents)
  }
  const file = join(root, 'main.ts')
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    types: ['node'],
    strict: true,
  })
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map((d) => d.messageText),
    [],
  )
  const report = analyzeEffectsSource(program, program.getSourceFile(file))
  const obligations = report.obligations.filter(({ check }) => check === 'ordered-continuation')
  return { root, file, report, obligations }
}

test('ordered capability analysis composes local and ESM helpers, aliases, and control-flow exits', (context) => {
  const source =
    setup +
    `
import { forward } from './barrel.js'
import { unsafe } from './cjs.cjs'
declare function opaque<T>(value: T): T
declare function allowed(): boolean
function aliased(next: Continuation<string, string>) { return next() }
const consume = aliased
function mutable(next: Continuation<string, string>) { return next() }
// @ts-expect-error Function bindings are mutable at the JavaScript layer.
mutable = (next) => { void next(); return next() }
declare function getTarget(): { inspect(a: PromiseLike<DispatchResult<string>>, b: PromiseLike<DispatchResult<string>>): DispatchResult<string> }
const twice = (one: Continuation<string, string>, two: Continuation<string, string>) => {
  void one()
  return two()
}
defineComponent({ name: 'leases', requires: [Register] }, ctx => {
  const { route } = ctx.use(Register)
  route({ key: 'helpers' }, async (job, next) => {
    const alias = <T>(value: T) => value
    const borrowed = alias(next)
    const bridge = (n: typeof borrowed) => forward(job, n)
    return bridge(borrowed)
  })
  route({ key: 'named helper alias' }, (_job, next) => consume(next))
  route({ key: 'mutated helper' }, (_job, next) => mutable(next))
  route({ key: 'alternatives' }, (job, next) => {
    if (job.length > 1) return next('branch A')
    return next('branch B')
  })
  route({ key: 'early throw' }, (job, next) => {
    if (job.length === 0) throw new Error('early exit')
    return next()
  })
  route({ key: 'false prefix' }, (_job, next) => {
    if (false) { void next(); void next() }
    return next()
  })
  route({ key: 'duplicate shared formal' }, (_job, next) => {
    const invoke = (one: typeof next, two: typeof next) => {
      void one()
      return two()
    }
    return invoke(next, next)
  })
  route({ key: 'unproven module lookup' }, (_job, next) => twice(next, next))
  route({ key: 'helper local tdz' }, (_job, next) => {
    const first = () => duplicate(next)
    first()
    const duplicate = (n: typeof next) => {
      void n()
      return n()
    }
    return empty
  })
  route({ key: 'class base' }, (_job, next) => {
    class Wrapper extends (next(), Object) {}
    return next()
  })
  route({ key: 'deferred class base' }, (_job, next) => {
    const build = () => class Wrapper extends (next(), Object) {}
    queueMicrotask(build)
    return empty
  })
  route({ key: 'unknown path' }, (_job, next) => {
    if (allowed()) void next()
    return next()
  })
  route({ key: 'after awaiting unknown completion' }, async (_job, next) => {
    await next()
    return next()
  })
  route({ key: 'unknown selected callee' }, (_job, next) =>
    getTarget().inspect(next(), next()))
  route({ key: 'named self recursion' }, (_job, next) => {
    const attempt = function again(repeat: boolean): void {
      void next()
      if (repeat) again(false)
    }
    attempt(true)
    return empty
  })
  route({ key: 'named self alias' }, (_job, next) => {
    const attempt = function again(repeat: boolean): void {
      const retry = again
      void next()
      if (repeat) retry(false)
    }
    attempt(true)
    return empty
  })
  route({ key: 'named self deferred' }, (_job, next) => {
    const attempt = function again(repeat: boolean): void {
      void next()
      if (repeat) queueMicrotask(() => again(false))
    }
    attempt(true)
    return empty
  })
  route({ key: 'detached known helper' }, (job, next) => {
    void forward(job, next)
    return empty
  })
  route({ key: 'detached local closure' }, (_job, next) => {
    const callback = () => continuation()
    queueMicrotask(callback)
    const continuation = next
    return empty
  })
  route({ key: 'opaque forward' }, (_job, next) => opaque(next)())
  route({ key: 'mutable re-export bridge' }, (job, next) => unsafe(job, next))
})
`
  const item = fixture(context, source, {
    'barrel.ts': "export { relay as forward } from './helper.js'",
    'helper.ts': `
import type { Continuation, DispatchResult } from 'cordis-safe'
export const relay = async (job: string, next: Continuation<string, string>): Promise<DispatchResult<string>> => {
  const actual = next
  if (job.length) return actual(job)
  return { kind: 'absent' }
}
`,
    'cjs.cts': "export { relay as unsafe } from './helper.js'",
  })
  const lines = source.split('\n')
  const byKey = Object.fromEntries(
    item.obligations.map((entry) => [/key: '([^']+)'/.exec(lines[entry.line - 1])[1], entry]),
  )
  for (const name of ['helpers', 'named helper alias', 'alternatives', 'early throw', 'false prefix']) {
    assert.equal(byKey[name].verdict, 'verified', name)
    assert.equal(byKey[name].evidence.continuationUpperBound, 1, name)
  }
  assert.equal(byKey.helpers.evidence.fragment, 'compositional-affine-continuation')
  assert.ok(byKey.helpers.evidence.helperCalls >= 3)
  for (const name of [
    'class base',
    'deferred class base',
    'unknown path',
    'mutated helper',
    'unproven module lookup',
    'helper local tdz',
    'after awaiting unknown completion',
    'unknown selected callee',
    'named self recursion',
    'named self alias',
    'named self deferred',
    'detached known helper',
    'detached local closure',
    'opaque forward',
    'mutable re-export bridge',
  ]) {
    assert.equal(byKey[name].verdict, 'unknown', name)
  }
  const duplicate = byKey['duplicate shared formal']
  assert.equal(duplicate.verdict, 'refuted')
  assert.equal(duplicate.evidence.kind, 'direct-effect-witness')
  const refusals = item.report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6007')
  assert.equal(refusals.length, 1)
})

test('an open repeat records the two call paths without a refusal', (context) => {
  const source =
    setup +
    `
import { relay } from './relay.js'
defineComponent({ name: 'candidate', requires: [Register] }, ctx => {
  ctx.use(Register).route({ key: 'candidate' }, async (job, next) => {
    if (job.length === 0) return empty
    await relay(next, job)
    return relay(next, job)
  })
})
`
  const item = fixture(context, source, {
    'relay.ts': `import type { Continuation } from 'cordis-safe'
export const relay = (forward: Continuation<string, string>, job: string) => forward(job)
`,
  })
  const [obligation] = item.obligations
  assert.equal(obligation.verdict, 'unknown')
  assert.equal(obligation.evidence.kind, 'direct-effect-source')
  assert.ok(!item.report.diagnostics.some(({ stableCode }) => stableCode === 'CL6007'))
  const { attempts, openPremises } = obligation.evidence.continuationCandidate
  assert.equal(attempts.length, 2)
  assert.deepEqual(attempts[0].site, attempts[1].site)
  assert.equal(attempts[0].site.file, join(item.root, 'relay.ts'))
  assert.ok(openPremises.includes('branch-outcome'))
  assert.ok(openPremises.includes('await-settlement'))
  const lines = source.split('\n')
  for (const [index, expected] of ['await relay(next, job)', 'return relay(next, job)'].entries()) {
    const [{ file, line }] = attempts[index].via
    assert.equal(attempts[index].via.length, 1)
    assert.equal(file, item.file)
    assert.equal(lines[line - 1].trim(), expected)
  }

  writeFileSync(
    join(item.root, 'tsconfig.json'),
    JSON.stringify({
      compilerOptions: { module: 'NodeNext', target: 'ES2022', types: ['node'], strict: true },
      files: ['main.ts'],
    }),
  )
  const cli = fileURLToPath(new URL('../bin/cordis-lint.mjs', import.meta.url))
  const check = spawnSync(
    process.execPath,
    [cli, 'check', '--effects', '--project', 'tsconfig.json', '--format', 'json'],
    { cwd: item.root, encoding: 'utf8', timeout: 30_000 },
  )
  assert.ifError(check.error)
  assert.equal(check.status, 0, check.stderr)
  const [observed] = JSON.parse(check.stdout).obligations.filter(
    ({ check }) => check === 'ordered-continuation',
  )
  assert.equal(observed.verdict, 'unknown')
  assert.deepEqual(observed.evidence.continuationCandidate.openPremises, openPremises)
  for (const attempt of observed.evidence.continuationCandidate.attempts) {
    assert.equal(attempt.site.file, 'relay.ts')
    assert.deepEqual(
      attempt.via.map(({ file }) => file),
      ['main.ts'],
    )
  }
})

test('a direct two-use witness matches the same actor runtime rejection', (context) => {
  const item = fixture(
    context,
    setup +
      `
const Host = defineComponent({ name: 'host', exports: [Pipeline] }, ctx => ctx.provide(Pipeline))
const Layer = defineComponent({ name: 'layer', requires: [Register] }, ctx => {
  ctx.use(Register).route({ key: 'twice' }, (_job, next) => {
    const alias = next
    void alias()
    return next()
  })
})
const runtime = createLifecycleRuntime({ roots: [Host, Layer] })
const host = runtime.install(Host, undefined)
const layer = runtime.install(Layer, undefined)
try {
  await runtime.settle()
  await runtime.bind(Pipeline).route('job')
  throw new Error('unexpected duplicate continuation success')
} catch (error) {
  console.log(String(error))
} finally {
  await runtime.dispose(layer)
  await runtime.dispose(host)
}
`,
  )
  assert.equal(item.obligations[0].verdict, 'refuted')
  assert.equal(item.obligations[0].evidence.kind, 'direct-effect-witness')
  const run = spawnSync(process.execPath, [item.file], {
    cwd: item.root,
    encoding: 'utf8',
    timeout: 5_000,
  })
  assert.ifError(run.error)
  assert.equal(run.status, 0, run.stderr)
  assert.match(run.stdout, /Continuation has already been used/)

  writeFileSync(
    join(item.root, 'tsconfig.json'),
    JSON.stringify({
      compilerOptions: { module: 'NodeNext', target: 'es2022', types: ['node'], strict: true },
      files: ['main.ts'],
    }),
  )
  const cli = fileURLToPath(new URL('../bin/cordis-lint.mjs', import.meta.url))
  const check = spawnSync(
    process.execPath,
    [cli, 'check', '--effects', '--project', 'tsconfig.json', '--format', 'json'],
    { cwd: item.root, encoding: 'utf8', timeout: 30_000 },
  )
  assert.ifError(check.error)
  assert.equal(check.status, 1, check.stdout + check.stderr)
  const { diagnostics, obligations } = JSON.parse(check.stdout)
  assert.ok(diagnostics.some(({ code }) => code === 'CL6007'))
  const witness = obligations.find(({ check }) => check === 'ordered-continuation').evidence
  assert.deepEqual(
    witness.sites.map(({ file }) => file),
    ['main.ts', 'main.ts'],
  )
})

test('propagates helper completions through finally before certifying affine use', (context) => {
  const cases = [
    {
      name: 'a return in finally masks the helper throw',
      helper: "try { void next(); throw 'original' } finally { return }",
      verdict: 'refuted',
      result: /Continuation has already been used/,
    },
    {
      name: 'a throw in a called helper still runs the enclosing finally',
      helper: `
        const attempt = (call: typeof next) => {
          void call()
          throw 'original'
        }
        try { attempt(next) } finally { return }
      `,
      verdict: 'refuted',
      result: /Continuation has already been used/,
    },
    {
      name: 'a first-iteration return resumes the caller',
      helper: "void next(); for (;;) { return }; throw 'unreachable'",
      verdict: 'refuted',
      result: /Continuation has already been used/,
    },
    {
      name: 'a post-test loop can produce a single first-iteration attempt',
      helper: 'do { void next() } while (false)',
      verdict: 'refuted',
      result: /Continuation has already been used/,
    },
    {
      name: 'a false pre-test skips unreachable continuation use',
      helper: 'while (false) { void next(); void next() }',
      verdict: 'verified',
      result: /^$/,
    },
    {
      name: 'unmodeled loop jumps cannot hide the caller path',
      helper: "void next(); for (;;) { break; throw 'dead' }",
      verdict: 'unknown',
      result: /Continuation has already been used/,
    },
    {
      name: 'a throwing finally leaves the second attempt unreachable',
      helper: "try { void next(); { if (true) throw 'original' } } finally { throw 'replacement' }",
      verdict: 'verified',
      result: /replacement/,
    },
  ]
  for (const { name, helper, verdict, result: expected } of cases) {
    const item = fixture(
      context,
      setup +
        `
const Host = defineComponent({ name: 'host', exports: [Pipeline] }, ctx => ctx.provide(Pipeline))
const Layer = defineComponent({ name: 'layer', requires: [Register] }, ctx => {
  ctx.use(Register).route({ key: 'control' }, (_job, next) => {
    const attempt = () => { ${helper} }
    attempt()
    return next()
  })
})
const runtime = createLifecycleRuntime({ roots: [Host, Layer] })
const host = runtime.install(Host, undefined)
const layer = runtime.install(Layer, undefined)
try {
  await runtime.settle()
  await runtime.bind(Pipeline).route('job')
} catch (error) {
  console.log(String(error))
} finally {
  await runtime.dispose(layer)
  await runtime.dispose(host)
}
`,
    )
    assert.equal(item.obligations[0].verdict, verdict, name)
    assert.equal(item.obligations[0].conditionalOn, 'admitted-invocation', name)
    assert.equal(
      item.report.diagnostics.some(({ stableCode }) => stableCode === 'CL6007'),
      verdict === 'refuted',
      name,
    )
    const result = spawnSync(process.execPath, [item.file], {
      cwd: item.root,
      encoding: 'utf8',
      timeout: 5000,
    })
    assert.ifError(result.error)
    assert.equal(result.status, 0, result.stderr)
    assert.match(result.stdout, expected, name)
  }
})

test('helper parameters enter with the actual bindings and argument positions', (context) => {
  const item = fixture(
    context,
    setup +
      `
const Host = defineComponent({ name: 'host', exports: [Pipeline] }, ctx => ctx.provide(Pipeline))
const Mutation = defineComponent({ name: 'mutation', requires: [Register] }, ctx => {
  ctx.use(Register).route({ key: 'mutation' }, (_job, next) => {
    const invoke = (enabled: boolean) => {
      enabled = true
      if (enabled) { void next(); return next() }
      return empty
    }
    return invoke(false)
  })
})
const Receiver = defineComponent({ name: 'receiver', requires: [Register] }, ctx => {
  ctx.use(Register).route({ key: 'receiver' }, (_job, next) => {
    const invoke = function(this: void, call: typeof next) {
      void call()
      return call()
    }
    return invoke(next)
  })
})
const Spread = defineComponent({ name: 'spread', requires: [Register] }, ctx => {
  ctx.use(Register).route({ key: 'spread' }, (_job, next) => {
    const invoke = (call: typeof next, _other?: typeof next) => {
      void call()
      return call()
    }
    return invoke(...([] as unknown as [typeof next]), next)
  })
})
const subjects = [Mutation, Receiver, Spread]
const runtime = createLifecycleRuntime({ roots: [Host, ...subjects] })
const host = runtime.install(Host, undefined)
try {
  await runtime.settle()
  for (const subject of subjects) {
    const layer = runtime.install(subject, undefined)
    try {
      await runtime.settle()
      await runtime.bind(Pipeline).route('job')
      console.log('unexpected duplicate continuation success')
    } catch (error) {
      console.log(String(error))
    } finally {
      await runtime.dispose(layer)
    }
  }
} finally {
  await runtime.dispose(host)
}
`,
  )
  const run = spawnSync(process.execPath, [item.file], {
    cwd: item.root,
    encoding: 'utf8',
    timeout: 5000,
  })
  assert.ifError(run.error)
  assert.equal(run.status, 0, run.stderr)
  assert.deepEqual(
    run.stdout.trim().split('\n'),
    Array(3).fill('TypeError: Continuation has already been used.'),
  )
  assert.deepEqual(
    item.obligations.map(({ verdict }) => verdict),
    ['unknown', 'refuted', 'unknown'],
  )
})

test('fresh record fields preserve affine identity without treating const as deep immutability', (context) => {
  const item = fixture(
    context,
    setup +
      `
const Host = defineComponent({ name: 'host', exports: [Pipeline] }, ctx => ctx.provide(Pipeline))
const Layer = defineComponent({ name: 'layer', requires: [Register] }, ctx => {
  ctx.use(Register).route({ key: 'static projection', priority: 10 }, (_job, next) => {
    const forwarded = { next, label: 'route' }
    const alias = forwarded
    const shadow = alias
    const { next: proceed } = shadow
    if (_job === 'input') return empty
    return proceed()
  })
  ctx.use(Register).route({ key: 'direct projection', priority: 9 }, (_job, next) =>
    ({ resume: next } as const)['resume']())
  ctx.use(Register).route({ key: 'two fields one token', priority: 20 }, (_job, next) => {
    const tape = { first: next, second: next }
    const alias = tape
    const { second } = alias
    void tape.first()
    return second()
  })
  ctx.use(Register).route({ key: 'write' }, (_job, next) => {
    const tape = { next } as const
    const mutable = tape as { next: typeof next }
    mutable.next = () => Promise.resolve(empty)
    void tape.next()
    return tape.next()
  })
  ctx.use(Register).route({ key: 'direct write' }, (_job, next) => {
    const tape = { next }
    tape.next = () => Promise.resolve(empty)
    return tape.next()
  })
  ctx.use(Register).route({ key: 'destructuring write' }, (_job, next) => {
    const tape = { next }
    ;[tape.next] = [() => Promise.resolve(empty)]
    return tape.next()
  })
  ctx.use(Register).route({ key: 'accessor' }, (_job, next) => {
    const tape = { get step() { return next } }
    return tape.step()
  })
  ctx.use(Register).route({ key: 'computed' }, (_job, next) => {
    const tape = { ['step']: next }
    return tape.step()
  })
  ctx.use(Register).route({ key: 'reflect' }, (_job, next) => {
    const tape = { next }
    Object.defineProperty(tape, 'next', { value: () => Promise.resolve(empty) })
    return tape.next()
  })
  ctx.use(Register).route({ key: 'deferred' }, (_job, next) => {
    const tape = { next }
    queueMicrotask(() => { void tape.next() })
    return empty
  })
  ctx.use(Register).route({ key: 'late binding' }, (_job, next) => {
    const ahead = () => { void tape.next(); return tape.next() }
    return ahead()
    const tape = { next }
  })
})
const runtime = createLifecycleRuntime({ roots: [Host, Layer] })
const host = runtime.install(Host, undefined)
const layer = runtime.install(Layer, undefined)
try {
  await runtime.settle()
  await runtime.bind(Pipeline).route('input')
} catch (error) {
  console.log(String(error))
} finally {
  await runtime.dispose(layer)
  await runtime.dispose(host)
}
`,
  )
  assert.deepEqual(
    item.obligations.map(({ verdict }) => verdict),
    ['verified', 'verified', 'refuted', ...Array(8).fill('unknown')],
  )
  assert.equal(item.obligations[0].evidence.continuationUpperBound, 1)
  assert.equal(item.obligations[1].evidence.continuationUpperBound, 1)
  assert.equal(item.obligations[2].evidence.kind, 'direct-effect-witness')
  const execution = spawnSync(process.execPath, [item.file], {
    cwd: item.root,
    encoding: 'utf8',
    timeout: 5000,
  })
  assert.ifError(execution.error)
  assert.equal(execution.status, 0, execution.stderr)
  assert.match(execution.stdout, /Continuation has already been used/)
})

test('primitive comparison and short circuit preserve numeric paths and operand effects', (context) => {
  const cases = [
    {
      name: 'closed values',
      body: `
        const word = 'a'
        const pivot = -1
        false && next()
        true || next()
        if (word < 'b' && pivot === -1) return next()
        void next()
        return next()
      `,
      input: '1',
      verdict: 'verified',
    },
    {
      name: 'guarded immutable aliases',
      body: `
        const number = job
        const zero = 0
        const numeric = 'number' === typeof number
        if (!numeric) return empty
        if (number > zero) void next()
        return zero >= job ? next() : empty
      `,
      input: '1, 0, -1, NaN, alternating()',
      verdict: 'verified',
    },
    {
      name: 'an opaque read can be captured once and guarded',
      body: `
        const captured = job.valueOf()
        if (typeof captured !== 'number') return empty
        if (captured > 0) void next()
        if (captured <= 0) return next()
        return empty
      `,
      input: 'alternating()',
      verdict: 'verified',
    },
    {
      name: 'NaN is unordered on both paths',
      body: `
        if (typeof job === 'number' && !(job > 0)) void next()
        if (typeof job === 'number' && !(job <= 0)) return next()
        return empty
      `,
      input: 'NaN',
      verdict: 'unknown',
    },
    {
      name: 'a TypeScript annotation permits changing coercions',
      body: `
        if (job > 0) void next()
        if (job <= 0) return next()
        return empty
      `,
      input: 'alternating()',
      verdict: 'unknown',
    },
    {
      name: 'a comparison operand calls the continuation before short circuit',
      body: `
        const gate = () => { void next(); return false }
        if (gate() === true && typeof next() === 'object') return empty
        return next()
      `,
      input: '1',
      verdict: 'refuted',
    },
    {
      name: 'an opaque callee still governs right operand reachability',
      body: `
        const gate = () => { void next(); return true }
        if (unknownTarget()(gate()) === false) return empty
        return next()
      `,
      input: '1',
      verdict: 'unknown',
    },
    {
      name: 'primitive facts do not discharge await settlement',
      body: `
        await next()
        return 0 < 1 && true ? next() : empty
      `,
      input: '1',
      verdict: 'unknown',
      async: true,
    },
  ]
  const components = cases.map(
    ({ name, body, async: asynchronous }, index) => `
const Layer${index} = defineComponent({ name: ${JSON.stringify(name)}, requires: [NumericRegister] }, ctx => {
  ctx.use(NumericRegister).route({ key: '${index}' }, ${asynchronous ? 'async ' : ''}(job, next) => {
    ${body}
  })
})
`,
  )
  const item = fixture(
    context,
    setup +
      `
const Numeric = defineService('numeric', {
  route: executable<[], number, string>(orderedContinuations()),
})
const NumericRegister = select(Numeric, { activate: ['route'] })
const Host = defineComponent({ name: 'host', exports: [Numeric] }, ctx => ctx.provide(Numeric))
function unknownTarget(): (flag: boolean) => boolean {
  throw new Error('callee never returns')
}
function alternating(): number {
  let calls = 0
  return { valueOf: () => ++calls === 1 ? 1 : 0 } as unknown as number
}
${components.join('\n')}
const subjects = [${cases.map((_, i) => `Layer${i}`).join(', ')}]
const inputs = [${cases.map(({ input }) => `[${input}]`).join(', ')}]
const runtime = createLifecycleRuntime({ roots: [Host, ...subjects] })
const host = runtime.install(Host, undefined)
try {
  for (const [index, subject] of subjects.entries()) {
    const layer = runtime.install(subject, undefined)
    try {
      await runtime.settle()
      for (const input of inputs[index]) {
        try {
          await runtime.bind(Numeric).route(input)
          console.log('ok')
        } catch (error) {
          console.log(String(error))
        }
      }
    } finally {
      await runtime.dispose(layer)
    }
  }
} finally {
  await runtime.dispose(host)
}
`,
  )
  assert.deepEqual(
    item.obligations.map(({ verdict }) => verdict),
    cases.map(({ verdict }) => verdict),
  )
  assert.deepEqual(
    item.obligations.slice(0, 3).map(({ evidence }) => evidence.continuationUpperBound),
    [1, 1, 1],
  )
  assert.ok(item.obligations[3].evidence.continuationCandidate.openPremises.includes('branch-outcome'))
  assert.ok(
    item.obligations[7].evidence.continuationCandidate.openPremises.includes('await-settlement'),
  )
  assert.equal(item.report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6007').length, 1)

  const result = spawnSync(process.execPath, [item.file], {
    cwd: item.root,
    encoding: 'utf8',
    timeout: 5000,
  })
  assert.ifError(result.error)
  assert.equal(result.status, 0, result.stderr)
  const duplicate = 'TypeError: Continuation has already been used.'
  assert.deepEqual(result.stdout.trim().split('\n'), [
    ...Array(7).fill('ok'),
    duplicate,
    duplicate,
    duplicate,
    'Error: callee never returns',
    duplicate,
  ])
})

test('closure guards read the defining invocation even while a later factory call is active', (context) => {
  const cases = [
    {
      name: 'saved true',
      body: `
        const step = factory(true, false, next, () => empty) as Use
        return factory(false, true, next, step) as ReturnType<Use>
      `,
      verdict: 'refuted',
      runtime: 'TypeError: Continuation has already been used.',
    },
    {
      name: 'saved false',
      body: `
        const step = factory(false, false, next, () => empty) as Use
        return factory(true, true, next, step) as ReturnType<Use>
      `,
      verdict: 'verified',
      runtime: 'ok',
    },
    {
      name: 'saved uninitialized binding',
      body: `
        const step = tdzFactory(false, next, () => empty) as Use
        return tdzFactory(true, next, step) as ReturnType<Use>
      `,
      verdict: 'unknown',
      runtime: "ReferenceError: Cannot access 'initialized' before initialization",
    },
    {
      name: 'same frame later initialization',
      body: `
        const effect = () => {
          if (enabled) { void next(); return next() }
          return empty
        }
        const enabled = true
        return effect()
      `,
      verdict: 'refuted',
      runtime: 'TypeError: Continuation has already been used.',
    },
  ]
  const factories = `
const factory = (flag: boolean, invoke: boolean, owned: Continuation<string,string>, previous: Use): Use | ReturnType<Use> => {
  if (invoke) return previous(owned)
  return step => {
    const enabled = typeof flag === 'boolean' && flag
    if (enabled) { void step(); return step() }
    return empty
  }
}
const tdzFactory = (invoke: boolean, owned: Continuation<string,string>, previous: Use): Use | ReturnType<Use> => {
  const action = (step: Continuation<string,string>) => {
    if (initialized) { void step(); return step() }
    return empty
  }
  if (!invoke) return action
  const initialized = true
  return previous(owned)
}
`
  const layers = cases.map(
    ({ name, body }, index) => `
const Layer${index} = defineComponent({ name: ${JSON.stringify(name)}, requires: [Register] }, ctx => {
  ctx.use(Register).route({ key: '${index}' }, (_job, next) => {
    ${factories}
    ${body}
  })
})
`,
  )
  const item = fixture(
    context,
    setup +
      `
type Use = (step: Continuation<string, string>) => DispatchResult<string> | Promise<DispatchResult<string>>
const Host = defineComponent({ name: 'host', exports: [Pipeline] }, ctx => ctx.provide(Pipeline))
${layers.join('\n')}
const runtime = createLifecycleRuntime({
  roots: [Host, ${cases.map((_, index) => `Layer${index}`).join(', ')}],
})
const host = runtime.install(Host, undefined)
try {
  for (const Layer of [${cases.map((_, index) => `Layer${index}`).join(', ')}]) {
    const layer = runtime.install(Layer, undefined)
    try {
      await runtime.settle()
      await runtime.bind(Pipeline).route('job')
      console.log('ok')
    } catch (error) {
      console.log(String(error))
    } finally {
      await runtime.dispose(layer)
    }
  }
} finally {
  await runtime.dispose(host)
}
`,
  )
  // Give the known factory calls their actual initialized lexical slots.
  assert.deepEqual(
    item.obligations.map(({ verdict }) => verdict),
    cases.map(({ verdict }) => verdict),
  )
  assert.equal(item.obligations[1].evidence.continuationUpperBound, 0)
  assert.equal(item.report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6007').length, 2)
  const run = spawnSync(process.execPath, [item.file], {
    cwd: item.root,
    encoding: 'utf8',
    timeout: 5000,
  })
  assert.ifError(run.error)
  assert.equal(run.status, 0, run.stderr)
  assert.deepEqual(
    run.stdout.trim().split('\n'),
    cases.map(({ runtime }) => runtime),
  )
})

test('retains an immutable late guard from a completed defining invocation', (context) => {
  const authored = readFileSync(
    new URL('../../../verification/conformance/fixtures/lexical-guarded-program.ts', import.meta.url),
    'utf8',
  )
  const original =
    /        return \(step\) => \{\n          if \(typeof refresh === 'boolean' && refresh\) [\s\S]*?\n          return fallback\(\)\n        \}/g
  assert.equal([...authored.matchAll(original)].length, 2)
  const source = authored.replace(
    original,
    `        const held: Use = (step) => {
          if (typeof enabled === 'boolean' && enabled) {
            void step()
            return step()
          }
          return fallback()
        }
        const enabled = refresh
        return held`,
  )
  const cached = source.slice(
    source.indexOf('export const CachedRequest'),
    source.indexOf('export const DuplicateRequest'),
  )
  const split = cached
    .replace('CachedRequest', 'SplitRequest')
    .replace("name: 'cached request'", "name: 'split request'")
    .replace("key: 'cache'", "key: 'split'")
    .replace('(_, next)', '(trigger, next)')
    .replace(
      '        const enabled = refresh',
      "        if (trigger === 'tdz') return held\n        const enabled = refresh",
    )
  const { obligations, file, root } = fixture(
    context,
    source +
      split +
      `
import assert from 'node:assert/strict'
import { createLifecycleRuntime } from 'cordis-safe'
const runtime = createLifecycleRuntime({
  roots: [Router, CachedRequest, DuplicateRequest, SplitRequest, Terminal],
  traceLifecycle: true,
})
const tail: string[] = []
const host = runtime.install(Router, undefined)
const terminal = runtime.install(Terminal, tail)
try {
  const cached = runtime.install(CachedRequest, undefined)
  try {
    await runtime.settle()
    assert.deepEqual(await runtime.bind(Desktop).request('weather'), { kind: 'value', value: 'offline widget' })
    assert.deepEqual(tail, [])
    assert.ok(!runtime.takeLifecycleTrace().some(event => event.kind === 'ordered-next'))
  } finally {
    await runtime.dispose(cached)
  }
  const duplicate = runtime.install(DuplicateRequest, undefined)
  try {
    await runtime.settle()
    await assert.rejects(runtime.bind(Desktop).request('weather'), /Continuation has already been used/)
    const trace = runtime.takeLifecycleTrace()
    assert.equal(trace.filter(event => event.kind === 'ordered-next').length, 1)
    assert.equal(trace.filter(event => event.kind === 'ordered-next-refused').length, 1)
  } finally {
    await runtime.dispose(duplicate)
  }
  const split = runtime.install(SplitRequest, undefined)
  try {
    await runtime.settle()
    assert.deepEqual(await runtime.bind(Desktop).request('normal'), { kind: 'value', value: 'offline widget' })
    await assert.rejects(runtime.bind(Desktop).request('tdz'), /Cannot access 'enabled' before initialization/)
    assert.ok(!runtime.takeLifecycleTrace().some(event => event.kind === 'ordered-next'))
  } finally {
    await runtime.dispose(split)
  }
} finally {
  await runtime.dispose(terminal)
  await runtime.dispose(host)
}
`,
  )
  const lines = (source + split).split('\n')
  const byKey = (key) => obligations.find(({ line }) => lines[line - 1].includes("key: '" + key + "'"))
  assert.equal(byKey('cache').verdict, 'verified')
  assert.equal(byKey('cache').evidence.continuationUpperBound, 0)
  assert.equal(byKey('retry').verdict, 'refuted')
  assert.equal(byKey('split').verdict, 'unknown')
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    types: ['node'],
    strict: true,
  })
  const certificates = inspectEffectsCertificates(program, program.getSourceFile(file)).filter(
    ({ phase }) => phase === 'ordered-continuation',
  )
  assert.equal(certificates.length, 1)
  const [certificate] = certificates
  const read = certificate.events.find(
    (event) =>
      event.kind === 'read-value' &&
      event.frame !== event.defining &&
      source.slice(event.start, event.end) === 'enabled',
  )
  assert.deepEqual(read?.value, { kind: 'boolean', value: false })
  const invocation = certificate.events.findIndex(
    (event) => event.kind === 'invoke' && event.frame === read.frame,
  )
  const leave = certificate.events.findIndex(
    (event) => event.kind === 'leave' && event.frame === read.defining,
  )
  assert.ok(leave >= 0 && leave < invocation, 'the defining invocation already returned')

  const actual = spawnSync(process.execPath, [file], { cwd: root, encoding: 'utf8', timeout: 5000 })
  assert.ifError(actual.error)
  assert.equal(actual.status, 0, actual.stderr)
})

test('an escaped closure can reach a continuation initialized by later destructuring', (context) => {
  const { file, root, obligations, report } = fixture(
    context,
    setup +
      `
const Host = defineComponent({ name: 'host', exports: [Pipeline] }, ctx => ctx.provide(Pipeline))
let pending: () => void = () => {}
function stash(task: () => void) { pending = task }
function deliver() { pending() }
const Layer = defineComponent({ name: 'escape', requires: [Register] }, ctx => {
  ctx.use(Register).route({ key: 'escape' }, (_, next) => {
    const deferred = () => { void late() }
    stash(deferred)
    const { call: late } = { call: next }
    void next()
    deliver()
    return { kind: 'absent' }
  })
})
const runtime = createLifecycleRuntime({ roots: [Host, Layer] })
const host = runtime.install(Host, undefined)
const layer = runtime.install(Layer, undefined)
try {
  await runtime.settle()
  try { await runtime.bind(Pipeline).route('job') } catch (error) { console.log(String(error)) }
} finally {
  await runtime.dispose(layer)
  await runtime.dispose(host)
}
`,
  )
  assert.equal(obligations[0].verdict, 'unknown')
  assert.ok(!report.diagnostics.some(({ stableCode }) => stableCode === 'CL6007'))
  const actual = spawnSync(process.execPath, [file], { cwd: root, encoding: 'utf8', timeout: 5000 })
  assert.ifError(actual.error)
  assert.equal(actual.status, 0, actual.stderr)
  assert.match(actual.stdout, /Continuation has already been used/)
})

test('the property join retains continuation evidence across unrelated business paths', (context) => {
  const guard = 'if (policy(job)) { void policy(job) } else { void policy(job) }'
  const business = Array.from({ length: 12 }, () => guard).join('\n    ')
  const item = fixture(
    context,
    setup +
      `
declare function policy(job: string): boolean
defineComponent({ name: 'routes', requires: [Register] }, ctx => {
  const { route } = ctx.use(Register)
  route({ key: 'business branching' }, (job, next) => {
    ${business}
    return next(job)
  })
  route({ key: 'open duplicate' }, (job, next) => {
    void next(job)
    ${business}
    return next(job)
  })
  route({ key: 'closed duplicate' }, (job, next) => {
    void next(job)
    void next(job)
    ${business}
    return empty
  })
  route({ key: 'different attempts' }, (job, next) => {
    if (policy(job)) void next(job)
    ${business}
    return next(job)
  })
})
`,
  )
  assert.deepEqual(
    item.obligations.map(({ verdict }) => verdict),
    ['verified', 'unknown', 'refuted', 'unknown'],
  )
  assert.equal(item.obligations[0].evidence.continuationUpperBound, 1)
  assert.equal(item.obligations[1].evidence.unknownReason, 'precision-limitation')
  assert.deepEqual(item.obligations[1].evidence.continuationCandidate.openPremises, [
    'callee-initialization',
    'opaque-evaluation',
    'branch-outcome',
  ])
  assert.equal(item.report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6007').length, 1)
})

test('own-field arrows keep their actual defining capability and cannot be given to opaque code', (context) => {
  const item = fixture(
    context,
    setup +
      `
declare function save(work: () => unknown): void
defineComponent({ name: 'routes', requires: [Register] }, ctx => {
  const { route } = ctx.use(Register)
  route({ key: 'one local arrow' }, (job, next) => {
    const methods = { run: () => next(job) }
    return methods.run()
  })
  route({ key: 'two local arrows' }, (job, next) => {
    const run = () => next(job)
    const methods = { one: run, two: () => next(job) }
    const { one: first } = methods
    void first()
    return methods.two()
  })
  route({ key: 'escape through a field' }, (job, next) => {
    const methods = { run: () => next(job) }
    save(methods.run)
    return next(job)
  })
  route({ key: 'write to a field' }, (job, next) => {
    const methods = { run: () => next(job) }
    methods.run = () => next(job)
    return methods.run()
  })
  route({ key: 'cycle through a local field' }, (job, next) => {
    const methods: { run: () => typeof empty } = { run: () => methods.run() }
    void methods.run()
    return next(job)
  })
})
`,
  )
  assert.deepEqual(
    item.obligations.map(({ verdict }) => verdict),
    ['verified', 'refuted', 'unknown', 'unknown', 'verified'],
  )
  assert.equal(item.obligations[1].evidence.kind, 'direct-effect-witness')
  assert.equal(item.obligations[2].evidence.unknownReason, 'precision-limitation')
})

test('borrowed closures can return to inspected callers while escapes remain open', (context) => {
  const item = fixture(
    context,
    setup +
      `
declare function schedule(callback: () => unknown): void
defineComponent({ name: 'factory routes', requires: [Register] }, ctx => {
  const { route } = ctx.use(Register)
  route({ key: 'two defining frames' }, (job, next) => {
    const make = (active: boolean) => () => active ? next(job) : empty
    const disabled = make(false)
    const enabled = make(true)
    const perform = <T>(work: () => T) => work()
    void perform(disabled)
    return perform(enabled)
  })
  route({ key: 'one borrowed closure twice' }, (job, next) => {
    const make = (step: typeof next) => () => step(job)
    const proceed = make(next)
    void proceed()
    return proceed()
  })
  route({ key: 'unknown owner' }, (job, next) => {
    const make = (step: typeof next) => () => step(job)
    const proceed = make(next)
    schedule(proceed)
    return next(job)
  })
  route({ key: 'unjoined capturing work' }, (job, next) => {
    const make = (step: typeof next) => () => step(job)
    const proceed = make(next)
    const perform = async <T>(work: () => T) => work()
    void perform(proceed)
    return next(job)
  })
})
`,
  )
  assert.deepEqual(
    item.obligations.map(({ verdict }) => verdict),
    ['verified', 'refuted', 'unknown', 'unknown'],
  )
  assert.equal(item.obligations[0].evidence.continuationUpperBound, 1)
  assert.equal(item.obligations[2].evidence.unknownReason, 'precision-limitation')
})

test('the same authored namespace lookup transports a continuation through a helper', async (context) => {
  const source =
    setup.replace('executable<[],', 'executable<[string],') +
    `
import * as policy from './policy.js'
const Provider = defineComponent({ name: 'provider', exports: [Pipeline] }, ctx => {
  ctx.provide(Pipeline)
})
const Middleware = defineComponent({ name: 'middleware', requires: [Register] }, ctx => {
  const { route } = ctx.use(Register)
  route('namespace', { key: 'layer' }, (_job, next) => policy.one(next))
  route('namespace alias', { key: 'layer' }, (_job, next) => {
    const forward = policy['one']
    return forward(next)
  })
  route('namespace repeat', { key: 'layer' }, (_job, next) => policy.two(next))
  route('namespace receiver', { key: 'layer' }, (_job, next) => policy.receiver(next))
  route('dynamic member', { key: 'layer' }, (job, next) => policy[job ? 'one' : 'two'](next))
})
const runtime = createLifecycleRuntime({ roots: [Provider, Middleware], traceLifecycle: true })
const provider = runtime.install(Provider, undefined)
const middleware = runtime.install(Middleware, undefined)
export const dispatch = runtime.bind(Pipeline).route
export const trace = () => runtime.takeLifecycleTrace()
export async function close() {
  await runtime.dispose(middleware)
  await runtime.dispose(provider)
}
`
  const { root, obligations } = fixture(context, source, {
    'helpers.ts': `
import type { Continuation } from 'cordis-safe'
type Next = Continuation<string, string>
export function one(next: Next) {
  return next()
}
export function two(next: Next) {
  void next()
  return next()
}
export function receiver(this: unknown, next: Next) {
  if (this) return two(next)
  return one(next)
}
`,
    'policy.ts': "export { one, two, receiver } from './helpers.js'",
  })
  const keys = [...source.matchAll(/route\('([^']+)'/g)].map((entry) => entry[1])
  assert.deepEqual(Object.fromEntries(keys.map((key, index) => [key, obligations[index]?.verdict])), {
    namespace: 'verified',
    'namespace alias': 'verified',
    'namespace repeat': 'unknown',
    'namespace receiver': 'unknown',
    'dynamic member': 'unknown',
  })
  assert.deepEqual(
    obligations.slice(0, 2).map((entry) => entry.evidence.continuationUpperBound),
    [1, 1],
  )

  const program = ts.createProgram([join(root, 'main.ts')], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
  })
  assert.equal(program.emit().emitSkipped, false)
  const { dispatch, trace, close } = await import(join(root, 'main.js'))
  try {
    for (const key of ['namespace', 'namespace alias']) {
      assert.deepEqual(await dispatch(key, ''), { kind: 'absent' })
      assert.equal(trace().filter(({ kind }) => kind === 'ordered-next').length, 1)
    }
    for (const key of ['namespace repeat', 'namespace receiver', 'dynamic member']) {
      await assert.rejects(dispatch(key, ''), /Continuation has already been used/)
    }
  } finally {
    await close()
  }
})

test('a real invocation retains the affine witness through catch and joins its file close in finally', (context) => {
  const source =
    setup +
    `
import { open } from 'node:fs/promises'
const Host = defineComponent({ name: 'host', exports: [Pipeline] }, ctx => ctx.provide(Pipeline))
let violation = ''
let fd = -2
const Layer = defineComponent({ name: 'layer', requires: [Register] }, ctx => {
  ctx.use(Register).route({ key: 'protected-file' }, async (path, next) => {
    const attempt = () => {
      try {
        void next() // first-attempt
        throw 0
      } catch {
        void next() // caught-attempt
      }
    }
    try {
      attempt()
    } catch (error) {
      violation = String(error)
    }
    const file = await open(path, 'r') // native-open
    try {
      throw 0
    } catch {
      return empty
    } finally {
      await file.close() // native-close
      fd = file.fd
    }
  })
})
const runtime = createLifecycleRuntime({ roots: [Host, Layer] })
const host = runtime.install(Host, undefined)
const client = runtime.install(Layer, undefined)
try {
  await runtime.settle()
  const result = await runtime.bind(Pipeline).route(process.argv[2])
  console.log(JSON.stringify({ result, violation, fd }))
} finally {
  await runtime.dispose(client)
  await runtime.dispose(host)
}
`
  const { report, obligations, root, file } = fixture(context, source)
  const site = ({ line }) => source.split('\n')[line - 1].split('//').at(-1).trim()
  assert.equal(obligations.length, 1)
  const affine = obligations[0]
  assert.equal(affine.verdict, 'refuted')
  assert.equal(affine.conditionalOn, 'admitted-invocation')
  assert.deepEqual(affine.evidence.sites.map(site), ['first-attempt', 'caught-attempt'])

  const work = report.obligations.find(({ evidence }) => evidence.kind === 'native-file-work')
  assert.equal(work?.verdict, 'verified')
  assert.equal(work.evidence.completion, 'joined')
  assert.equal(site(work.evidence.site), 'native-open')
  const release = report.obligations.find(({ evidence }) => evidence.kind === 'native-file-release')
  assert.equal(release?.verdict, 'verified')
  assert.equal(release.evidence.disposition, 'joined-close')
  assert.deepEqual(release.evidence.acquisition, work.evidence.site)
  assert.equal(site(release.evidence.close), 'native-close')
  assert.equal(release.evidence.physicalClose, 'if-close-fulfills')

  const payload = join(root, 'payload.txt')
  writeFileSync(payload, 'real file')
  const observed = spawnSync(process.execPath, [file, payload], {
    cwd: root,
    encoding: 'utf8',
    timeout: 5000,
  })
  assert.ifError(observed.error)
  assert.equal(observed.status, 0, observed.stderr)
  const { result, violation, fd } = JSON.parse(observed.stdout)
  assert.deepEqual(result, { kind: 'absent' })
  assert.match(violation, /Continuation has already been used/)
  assert.equal(fd, -1)
})

test('an async rejection enters catch only when the caller awaits the helper result', (context) => {
  const cases = [
    {
      name: 'forward',
      modifier: '',
      thrown: '17',
      body: `
    const forward = () => {
      try {
        return attempted()
      } catch {
        return next() // retry-forward
      }
    }
    return forward()
`,
      outcome: 'rejected',
      observed: /^17$/,
    },
    {
      name: 'awaited',
      modifier: 'async ',
      thrown: '17',
      body: `
    try {
      await attempted()
    } catch (error) {
      if (error === 17) return next() // retry-awaited
    }
    return empty
`,
      outcome: 'rejected',
      observed: /Continuation has already been used/,
    },
    {
      name: 'mismatch',
      modifier: 'async ',
      thrown: '17',
      body: `
    try {
      await attempted()
    } catch (error) {
      if (error === 23) return next() // retry-mismatch
    }
    return empty
`,
      outcome: 'fulfilled',
      observed: /^absent$/,
    },
    {
      name: 'opaque',
      modifier: 'async ',
      thrown: 'Number(process.argv[3])',
      body: `
    try {
      await attempted()
    } catch (error) {
      if (error === 17) return next() // retry-opaque
    }
    return empty
`,
      outcome: 'rejected',
      observed: /Continuation has already been used/,
    },
  ]
  const layers = cases.map(
    ({ name, modifier, thrown, body }, index) => `
const Layer${index} = defineComponent({ name: '${name}', requires: [Register] }, ctx => {
  ctx.use(Register).route({ key: '${name}' }, ${modifier}(_job, next) => {
    const attempted = async () => {
      void next() // first-${name}
      throw ${thrown}
    }
    ${body}
  })
})
`,
  )
  const source =
    setup +
    layers.join('\n') +
    `
const Host = defineComponent({ name: 'host', exports: [Pipeline] }, ctx => ctx.provide(Pipeline))
const selected = [${cases.map((_, index) => 'Layer' + index).join(', ')}][Number(process.argv[2])]
const runtime = createLifecycleRuntime({ roots: [Host, selected] })
const host = runtime.install(Host, undefined)
const layer = runtime.install(selected, undefined)
try {
  await runtime.settle()
  const result = await runtime.bind(Pipeline).route('input')
  console.log(JSON.stringify(['fulfilled', result.kind]))
} catch (error) {
  console.log(JSON.stringify(['rejected', String(error)]))
} finally {
  await runtime.dispose(layer)
  await runtime.dispose(host)
}
`
  const { root, file, report, obligations } = fixture(context, source)
  assert.equal(obligations.length, cases.length)
  for (const [index, { name, outcome, observed }] of cases.entries()) {
    const run = spawnSync(process.execPath, [file, String(index), '17'], {
      cwd: root,
      encoding: 'utf8',
      timeout: 5000,
    })
    assert.ifError(run.error)
    assert.equal(run.status, 0, run.stderr)
    const [status, value] = JSON.parse(run.stdout)
    assert.equal(status, outcome, name)
    assert.match(value, observed, name)
  }

  const [forward, awaited, mismatch, opaque] = obligations
  assert.deepEqual(
    [forward.verdict, awaited.verdict, opaque.verdict],
    ['verified', 'refuted', 'unknown'],
  )
  assert.equal(forward.evidence.continuationUpperBound, 1)
  assert.equal(awaited.conditionalOn, 'admitted-invocation')
  assert.equal(awaited.evidence.assumption, 'standard-promise-intrinsics')
  assert.ok(['verified', 'unknown'].includes(mismatch.verdict))
  const marker = ({ line }) => source.split('\n')[line - 1].split('//').at(-1).trim()
  assert.deepEqual(awaited.evidence.sites.map(marker), ['first-awaited', 'retry-awaited'])
  assert.deepEqual(report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6007').map(marker), [
    'retry-awaited',
  ])
})
