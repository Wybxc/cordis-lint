import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { inspectCapturedHostForwardings } from '../lib/analyzer/native-host-capture.js'

const factories = `
import { callback, defineService, type CallbackIngress, type LifecycleRuntime } from 'cordis-safe'
const Protocol = defineService('host example', { run: callback<[], string, string>() })
export function capture(runtime: LifecycleRuntime) {
  const selected = runtime.captureCallback(Protocol, 'run', [])
  if (selected.kind !== 'value') throw new Error('No selected callback.')
  return selected.value
}
export function unsafeProjection(runtime: LifecycleRuntime) {
  const selected = runtime.captureCallback(Protocol, 'run', [])
  if (selected.kind === 'conflict') throw new Error('Conflicting callbacks.')
  return (selected as { kind: 'value', value: CallbackIngress<string, string> }).value
}
export function adapt(binding: CallbackIngress<string, string>) {
  return (args: string, execution: { signal: AbortSignal }) => binding.invoke(args, execution.signal)
}
export function detach(binding: CallbackIngress<string, string>) {
  return (args: string, execution: { signal: AbortSignal }) => {
    void binding.invoke(args, execution.signal)
    return undefined
  }
}
`
const host = `
import { createLifecycleRuntime } from 'cordis-safe'
import { adapt, detach, capture, unsafeProjection } from './factory.mts'
const runtime = createLifecycleRuntime({ roots: [] })
const selected = capture(runtime)
const good = adapt(selected)
const bad = detach(selected)
const unrelated = { captureCallback() { throw new Error('A different method.') } }
const other = capture(unrelated)
const counterfeit = adapt(other)
const unguarded = unsafeProjection(runtime)
const unsafe = adapt(unguarded)
`

test('capture origin follows the installed runtime and guarded success to an exact ESM adapter', (context) => {
  const directory = mkdtempSync(fileURLToPath(new URL('./.native-host-capture-', import.meta.url)))
  context.after(() => rmSync(directory, { force: true, recursive: true }))
  const file = join(directory, 'host.mjs')
  writeFileSync(join(directory, 'factory.mts'), factories)
  writeFileSync(file, host)
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    allowJs: true,
    checkJs: false,
    allowImportingTsExtensions: true,
    noEmit: true,
    skipLibCheck: true,
    types: ['node'],
  })
  const source = program.getSourceFile(file)
  const reports = inspectCapturedHostForwardings(program, source)
  assert.deepEqual(
    reports.map(({ forwarding }) => forwarding.status),
    ['forwarded', 'unknown'],
  )
  assert.deepEqual(
    reports.map(({ source: { adapterCall } }) => host.slice(adapterCall.start, adapterCall.end)),
    ['adapt(selected)', 'detach(selected)'],
  )
  const [
    {
      source: { capture: operation, successGuard, selectedValue },
      forwarding,
    },
  ] = reports
  assert.equal(
    factories.slice(operation.start, operation.end),
    "runtime.captureCallback(Protocol, 'run', [])",
  )
  assert.match(factories.slice(successGuard.start, successGuard.end), /selected\.kind !== 'value'/)
  assert.equal(factories.slice(selectedValue.start, selectedValue.end), 'selected.value')
  assert.equal(
    factories.slice(forwarding.invocation.start, forwarding.invocation.end),
    'binding.invoke(args, execution.signal)',
  )
})
