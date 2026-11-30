import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'
import ts from 'typescript'
import { inspectNativeHostForwarding } from '../lib/analyzer/native-host-forwarding.js'

function inspect(file, body, execution = 'execution: { signal: AbortSignal }') {
  const text = `
interface SelectedBinding {
  invoke(args: unknown, signal?: AbortSignal): Promise<string>
}
export function createHandler(binding: SelectedBinding, other: SelectedBinding) {
  return async function execute(args: unknown, ${execution}) {
    ${body}
  }
}`
  writeFileSync(file, text)
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    noEmit: true,
    types: [],
  })
  const source = program.getSourceFile(file)
  const owner = source.statements.find(ts.isFunctionDeclaration)
  const returned = owner.body.statements.find(ts.isReturnStatement)
  assert.ok(ts.isFunctionExpression(returned.expression))
  const fact = inspectNativeHostForwarding(program, returned.expression, owner.parameters[0].name)
  const slice = ({ start, end }) => text.slice(start, end)
  return { fact, slice }
}

test('the selected handler preserves caller signal and settlement through const aliases', (context) => {
  const directory = mkdtempSync(join(tmpdir(), 'cordis-host-forwarding-'))
  context.after(() => rmSync(directory, { recursive: true, force: true }))
  const file = join(directory, 'host.mts')
  const { fact, slice } = inspect(
    file,
    `const receiver = binding
     const invocation = execution
     const { signal: caller } = invocation
     const input = args
     const completion = receiver.invoke(input, caller)
     return await completion`,
  )
  assert.equal(fact.status, 'forwarded')
  assert.equal(fact.consumption, 'awaited')
  assert.equal(slice(fact.signal), 'signal: caller')
  assert.equal(slice(fact.signalArgument), 'caller')
  assert.equal(slice(fact.invocation), 'receiver.invoke(input, caller)')
  assert.equal(slice(fact.settlement), 'await completion')
  assert.ok(fact.assumptions.includes('execution-signal-belongs-to-selected-caller'))

  const direct = inspect(
    file,
    'return binding.invoke(args, caller)',
    '{ signal: caller }: { signal: AbortSignal }',
  )
  assert.equal(direct.fact.status, 'forwarded')
  assert.equal(direct.fact.consumption, 'returned')
  assert.equal(direct.slice(direct.fact.settlement), 'return binding.invoke(args, caller)')
})

test('a substituted signal, target, or returned settlement stays unknown', (context) => {
  const directory = mkdtempSync(join(tmpdir(), 'cordis-host-forwarding-controls-'))
  context.after(() => rmSync(directory, { recursive: true, force: true }))
  const file = join(directory, 'host.mts')
  const controls = [
    'return binding.invoke(args)',
    'return binding.invoke(args, new AbortController().signal)',
    'return other.invoke(args, execution.signal)',
    'const pending = binding.invoke(args, execution.signal); return "detached"',
    'return Promise.race([binding.invoke(args, execution.signal), Promise.resolve("early")])',
    'const lost = binding.invoke(args, execution.signal); return binding.invoke(args, execution.signal)',
  ]
  for (const control of controls) assert.equal(inspect(file, control).fact.status, 'unknown', control)
})
