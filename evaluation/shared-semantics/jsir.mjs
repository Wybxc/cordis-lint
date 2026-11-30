import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { SourceMap } from 'node:module'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { parseArgs } from 'node:util'
import ts from 'typescript'

const { positionals, values } = parseArgs({
  options: { 'agent-harness': { type: 'boolean' } },
  allowPositionals: true,
})
const [executable] = positionals
if (positionals.length !== 1) {
  throw new Error(
    'Usage: node evaluation/shared-semantics/jsir.mjs /path/to/jsir_gen [--agent-harness]',
  )
}
const corpus = values['agent-harness']
  ? {
      directory: '../../examples/agent-harness/',
      files: ['grouped-settlement-evidence', 'policy-startup-evidence'],
    }
  : { directory: 'fixture/', files: ['workflow', 'prepare'] }

const revision = '3647ea7b49fb37daab24ae887e3030ada1bbb35f'
const kinds = {
  ImportDeclaration: ['jsir.import_declaration', 'ImportDeclaration'],
  ExportNamedDeclaration: ['jsir.export_named_declaration', 'FunctionDeclaration'],
  TryStatement: ['jshir.try_statement', 'TryStatement'],
  CatchClause: ['jshir.catch_clause', 'CatchClause'],
  CallExpression: ['jsir.call_expression', 'CallExpression'],
  AwaitExpression: ['jsir.await_expression', 'AwaitExpression'],
  ReturnStatement: ['jsir.return_statement', 'ReturnStatement'],
  ThrowStatement: ['jsir.throw_statement', 'ThrowStatement'],
  ForStatement: ['jshir.for_statement', 'ForStatement'],
  ArrowFunctionExpression: ['jsir.arrow_function_expression', 'ArrowFunction'],
  UnaryExpression: ['jsir.unary_expression', 'VoidExpression'],
}

function run(source, passes, analysis = false) {
  const args = [
    '--input_file',
    source,
    '--passes',
    passes,
    '--output_type',
    analysis ? 'analysis' : 'ir',
    ...(analysis ? ['--jsir_analysis', 'constant_propagation'] : []),
  ]
  const { status, error, stdout, stderr } = spawnSync(resolve(executable), args, {
    encoding: 'utf8',
    timeout: 60_000,
    maxBuffer: 8 * 1024 * 1024,
  })
  if (error) throw error
  return { status, stdout, stderr }
}

function requireOutput({ status, stdout, stderr }, stage) {
  if (status !== 0) throw new Error(stage + ' failed\n' + stderr)
  return stdout
}

function sourceCoverage(ast, source, sourceMap) {
  const positions = new Set()
  function readTypescript(node) {
    const start = source.getLineAndCharacterOfPosition(node.getStart(source))
    const end = source.getLineAndCharacterOfPosition(node.getEnd())
    positions.add(
      JSON.stringify([ts.SyntaxKind[node.kind], start.line, start.character, end.line, end.character]),
    )
    ts.forEachChild(node, readTypescript)
  }
  readTypescript(source)

  let observed = 0
  let bothEndpoints = 0
  function readBabel(node) {
    if (!node || typeof node !== 'object') return
    const kind = Object.hasOwn(kinds, node.type) && kinds[node.type][1]
    if (kind) {
      observed++
      if (node.loc) {
        const start = sourceMap.findEntry(node.loc.start.line - 1, node.loc.start.column)
        const end = sourceMap.findEntry(node.loc.end.line - 1, node.loc.end.column)
        const key = [
          kind,
          start.originalLine,
          start.originalColumn,
          end.originalLine,
          end.originalColumn,
        ]
        if (positions.has(JSON.stringify(key))) bothEndpoints++
      }
    }
    for (const child of Object.values(node)) {
      if (Array.isArray(child)) child.forEach(readBabel)
      else readBabel(child)
    }
  }
  readBabel(ast)
  return { observed, bothEndpoints }
}

const directory = mkdtempSync(join(tmpdir(), 'cordis-jsir-'))
try {
  const modules = []
  for (const name of corpus.files) {
    const authored = fileURLToPath(new URL(corpus.directory + name + '.ts', import.meta.url))
    const original = readFileSync(authored, 'utf8')
    const raw = run(authored, 'source2ast,ast2jsir')
    const emission = ts.transpileModule(original, {
      fileName: name + '.ts',
      compilerOptions: {
        target: ts.ScriptTarget.ES2022,
        module: ts.ModuleKind.ES2022,
        sourceMap: true,
        inlineSources: true,
      },
    })
    const emitted = join(directory, name + '.js')
    writeFileSync(emitted, emission.outputText)
    const ir = requireOutput(run(emitted, 'source2ast,ast2jsir'), 'IR generation')
    const ast = JSON.parse(
      requireOutput(run(emitted, 'source2ast,ast2jsir,jsir2ast'), 'AST round trip'),
    )
    const constants = requireOutput(run(emitted, 'source2ast,ast2jsir', true), 'Constant propagation')
    const nodes = [...ir.matchAll(/"((?:jsir|jshir)\.[a-z_]+)"/g)].map((match) => match[1])
    const irOperations = Object.fromEntries(
      Object.values(kinds)
        .map(([kind]) => [kind, nodes.filter((node) => node === kind).length])
        .filter(([, count]) => count > 0),
    )
    const source = ts.createSourceFile(authored, original, ts.ScriptTarget.ES2022)
    modules.push({
      module: name + '.ts',
      sha256: createHash('sha256').update(original).digest('hex'),
      rawTypeScript: { exitCode: raw.status, diagnostic: raw.stderr.trim().split('\n')[0] || null },
      emittedJavaScript: {
        irOperations,
        roundTripSourceMap: sourceCoverage(
          ast,
          source,
          new SourceMap(JSON.parse(emission.sourceMapText)),
        ),
        constantPropagation: {
          emittedOutput: constants.trim().length > 0,
          catchEntryStates: [
            ...constants.matchAll(/^\s*jshir\.catch_clause\b.*\n\s*\^bb\d+:\n\s*\/\/ <([^>]+)>/gm),
          ].map((match) => match[1]),
        },
      },
    })
  }
  console.log(
    JSON.stringify(
      {
        engine: 'google/jsir',
        expectedRevision: revision,
        typescript: ts.version,
        modules,
        lifecycleVerdict: 'unknown',
      },
      null,
      2,
    ),
  )
} finally {
  rmSync(directory, { recursive: true, force: true })
}
