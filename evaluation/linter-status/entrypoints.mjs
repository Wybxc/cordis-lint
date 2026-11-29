import assert from 'node:assert/strict'
import { mkdirSync } from 'node:fs'
import { resolve } from 'node:path'
import { compilerConfig, programFor, runCli, workspace, writeJson } from './corpus.mjs'
import ts from 'typescript'

const out = resolve(workspace, process.argv[2] ?? 'evaluation/linter-status/raw')
mkdirSync(out, { recursive: true })
const sample = []
const outputs = [
  {
    name: 'basic-compile',
    args: [
      'compile',
      '--project',
      'examples/basic/tsconfig.certified.json',
      '--entry',
      'examples/basic/certified.ts',
      '--export',
      'sitePlan',
    ],
    status: 'admitted',
  },
  ...['production', 'staging'].map((kind) => ({
    name: 'basic-compile-' + kind,
    args: [
      'compile',
      '--project',
      'examples/basic/tsconfig.certified-scoped.json',
      '--entry',
      'examples/basic/certified-scoped.ts',
      '--export',
      'sitePlan',
      '--config',
      'examples/basic/settings.' + kind + '.json',
    ],
    status: 'admitted',
  })),
  ...[
    ['notebook-tutorial', 'notebook.ts'],
    ['lifecycle-effects', 'app.ts'],
    ['agent-harness', 'app.ts'],
  ].map(([example, entry]) => ({
    name: 'inspect-' + example,
    args: [
      'inspect',
      '--effects',
      '--lexical',
      '--project',
      'examples/' + example + '/tsconfig.json',
      '--entry',
      entry,
    ],
    status: 'unknown',
  })),
]
for (const { name, args, status } of outputs) {
  const parsed = compilerConfig(args[args.indexOf('--project') + 1])
  const issues = ts.getPreEmitDiagnostics(programFor(parsed))
  assert.deepEqual(
    issues.filter(({ category }) => category === ts.DiagnosticCategory.Error),
    [],
  )
  const { args: command, ms, exit, output } = runCli([...args, '--format', 'json'])
  assert.equal(output.status ?? output.verdict, status)
  assert.equal(exit, status === 'admitted' ? 0 : 1)
  writeJson(resolve(out, name + '.json'), output)
  sample.push({ name, command, ms, exit, status, typeScriptDiagnostics: issues.length })
}
writeJson(resolve(out, 'entrypoints.json'), sample)
