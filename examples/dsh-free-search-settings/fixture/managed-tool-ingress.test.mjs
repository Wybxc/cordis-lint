import assert from 'node:assert/strict'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { inspectNativeHostForwarding } from '../../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import { runNativeToolIngressEvidence } from './managed-tool-ingress-evidence.mjs'

test('the authored adapter returns the selected ingress result with the native execution signal', () => {
  const file = fileURLToPath(new URL('./managed-tool-ingress.ts', import.meta.url))
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
    noEmit: true,
    skipLibCheck: true,
    types: ['node'],
  })
  assert.deepEqual(
    ts
      .getPreEmitDiagnostics(program)
      .map(({ messageText }) => ts.flattenDiagnosticMessageText(messageText, '\n')),
    [],
  )
  const source = program.getSourceFile(file)
  const adapter = source.statements.find(
    (node) => ts.isFunctionDeclaration(node) && node.name?.text === 'forwardManagedTool',
  )
  const [statement] = adapter.body.statements
  assert.ok(ts.isReturnStatement(statement) && ts.isFunctionExpression(statement.expression))
  const evidence = inspectNativeHostForwarding(
    program,
    statement.expression,
    adapter.parameters[0].name,
  )
  assert.equal(evidence.status, 'forwarded')
  assert.equal(evidence.consumption, 'returned')
  assert.equal(
    source.text.slice(evidence.signalArgument.start, evidence.signalArgument.end),
    'execution.signal',
  )
  assert.equal(
    source.text.slice(evidence.invocation.start, evidence.invocation.end),
    'binding.invoke(args, execution.signal)',
  )
})

test(
  'published executor cancellation waits for the old child while the replacement tool completes',
  { timeout: 20_000 },
  async () => {
    const { checkpoints, native } = await runNativeToolIngressEvidence()
    assert.equal(native.old.scope, native.fresh.scope)
    assert.notEqual(native.old.token, native.fresh.token)
    assert.ok(checkpoints.claimed < checkpoints.freshSettled)
    assert.ok(checkpoints.freshSettled <= checkpoints.physicalClose)
    assert.ok(checkpoints.physicalClose < checkpoints.drained)
    assert.ok(checkpoints.physicalClose < checkpoints.oldSettled)
  },
)
