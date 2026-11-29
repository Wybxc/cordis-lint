import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { analyzeEffectsSource } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const cases = {
  message: {
    body: `const owners = { service: { next } }
    const forwarded = owners
    const { next: proceed } = forwarded.service
    return proceed()`,
    verdict: 'verified',
    bound: 1,
  },
  repeat: {
    body: `const owners = { service: { next } }
    const alias = owners
    const { service: nested } = alias
    const { next: proceed } = nested
    void proceed()
    return owners.service.next()`,
    verdict: 'refuted',
  },
  lookalike: {
    body: `const decoy = (() => ({ kind: 'value', value: 'decoy' })) as unknown as typeof next
    const owners = { service: { next: decoy } }
    return owners.service.next()`,
    verdict: 'verified',
    bound: 0,
  },
  precedingFrame: {
    body: `const capture = (forward: typeof next) => {
      const owners = { service: { run: () => forward() } }
      const { service } = owners
      return service.run
    }
    const decoy = (() => ({ kind: 'value', value: 'decoy' })) as unknown as typeof next
    const earlier = capture(next)
    void capture(decoy)
    return earlier()`,
    verdict: 'verified',
    bound: 1,
  },
  changedChild: {
    body: `const owners = { service: { next } }
    const { service } = owners
    service.next = (() => ({ kind: 'value', value: 'decoy' })) as unknown as typeof next
    return owners.service.next()`,
    verdict: 'unknown',
  },
  changedParent: {
    body: `const owners = { service: { next } }
    const forwarded = owners
    const decoy = (() => ({ kind: 'value', value: 'decoy' })) as unknown as typeof next
    forwarded.service = { next: decoy }
    return owners.service.next()`,
    verdict: 'unknown',
  },
  deletedChild: {
    body: `const owners = { service: { next } }
    const alias = owners.service
    Reflect.deleteProperty(alias, 'next')
    return owners.service.next()`,
    verdict: 'unknown',
  },
  deletedThroughMember: {
    body: `const owners = { service: { next } }
    delete (owners.service as { next?: typeof next }).next
    return owners.service.next()`,
    verdict: 'unknown',
  },
  receiverMethod: {
    body: `const method = function (this: { forward: typeof next }) {
      return this.forward()
    }
    const owners = { service: { next: method, forward: next } }
    return owners.service.next()`,
    verdict: 'unknown',
  },
  escapedChild: {
    body: `const owners = { service: { next } }
    const forwarded = owners
    const child = forwarded.service
    disclose(child)
    return owners.service.next()`,
    verdict: 'unknown',
  },
  accessor: {
    body: `const owners = { service: { get next() { return next } } }
    return owners.service.next()`,
    verdict: 'unknown',
  },
}

test('nested own records preserve affine use through aliases, including across distinct defining frames', async (context) => {
  const directory = fileURLToPath(new URL('.', import.meta.url))
  const root = mkdtempSync(join(directory, '.cordis-test-nested-record-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  const components = Object.entries(cases).map(
    ([
      name,
      { body },
    ]) => `const ${name} = defineComponent({ name: '${name}', requires: [Register] }, ctx => {
  ctx.use(Register).route({ key: '${name}', priority: 10 }, (_input, next) => {
    ${body}
  })
})`,
  )
  const file = join(root, 'main.ts')
  writeFileSync(
    file,
    `import { createLifecycleRuntime, defineComponent, defineService, executable, orderedContinuations, select } from 'cordis-safe'
const Pipeline = defineService('pipeline', { route: executable<[], string, string>(orderedContinuations()) })
const Register = select(Pipeline, { activate: ['route'] })
const Host = defineComponent({ name: 'host', exports: [Pipeline] }, ctx => ctx.provide(Pipeline))
const Terminal = defineComponent({ name: 'terminal', requires: [Register] }, ctx => {
  ctx.use(Register).route({ key: 'terminal', priority: 0 }, input => ({ kind: 'value', value: 'forwarded:' + input }))
})
declare function disclose(value: unknown): void
${components.join('\n')}
const available = { ${Object.keys(cases).join(', ')} }
export function mount(name: keyof typeof available) {
  const selected = available[name]
  const runtime = createLifecycleRuntime({ roots: [Host, Terminal, selected], traceLifecycle: true })
  const roots = [runtime.install(Host, undefined), runtime.install(Terminal, undefined), runtime.install(selected, undefined)]
  return {
    runtime,
    call: () => runtime.bind(Pipeline).route('report'),
    async close() { for (const handle of roots.reverse()) await runtime.dispose(handle) },
  }
}
`,
  )
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
  })
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map(({ messageText }) => messageText),
    [],
  )
  const source = program.getSourceFile(file)
  const { obligations } = analyzeEffectsSource(program, source)
  const affine = obligations.filter(({ check }) => check === 'ordered-continuation')
  for (const [name, { verdict, bound }] of Object.entries(cases)) {
    const line = source.text.split('\n').findIndex((row) => row.includes("key: '" + name + "'")) + 1
    const obligation = affine.find(
      (item) => item.line >= line && item.line <= line + cases[name].body.split('\n').length,
    )
    assert.equal(obligation?.verdict, verdict, name)
    if (bound !== undefined) assert.equal(obligation.evidence.continuationUpperBound, bound, name)
  }

  assert.equal(program.emit().emitSkipped, false)
  const { mount } = await import(pathToFileURL(join(root, 'main.js')).href)
  for (const [name, expected] of [
    ['message', 'forwarded:report'],
    ['repeat', undefined],
    ['lookalike', 'decoy'],
    ['precedingFrame', 'forwarded:report'],
    ['receiverMethod', 'forwarded:report'],
  ]) {
    const live = mount(name)
    try {
      if (expected === undefined) {
        await assert.rejects(live.call(), /Continuation has already been used/)
      } else {
        assert.deepEqual(await live.call(), { kind: 'value', value: expected })
      }
      const trace = live.runtime.takeLifecycleTrace()
      assert.equal(
        trace.filter(({ kind }) => kind === 'ordered-next').length,
        name === 'lookalike' ? 0 : 1,
        name,
      )
    } finally {
      await live.close()
    }
  }
})
