import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { dirname, relative, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'

const directory = dirname(fileURLToPath(import.meta.url))
const root = resolve(directory, '../..')
const configPath = resolve(directory, 'tsconfig.json')
const config = ts.readConfigFile(configPath, ts.sys.readFile)
assert.equal(config.error, undefined)
const parsed = ts.parseJsonConfigFileContent(config.config, ts.sys, directory)
assert.deepEqual(parsed.errors, [])
const program = ts.createProgram(parsed.fileNames, parsed.options)
assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
const sources = new Map(parsed.fileNames.map((file) => [file, program.getSourceFile(file)]))
const queried = new Map()
for (const [file, source] of sources) {
  const sha256 = createHash('sha256').update(readFileSync(file)).digest('hex')
  const visit = (node) => {
    if (ts.isCallExpression(node)) {
      const start = node.getStart(source)
      queried.set(JSON.stringify([file, start, node.getEnd()]), {
        span: { file, start, end: node.getEnd(), sha256 },
        expression: node.getText(source),
      })
    }
    ts.forEachChild(node, visit)
  }
  visit(source)
}
const engineDir = process.env.CORDIS_JELLY_ROOT
assert.ok(engineDir, 'Set CORDIS_JELLY_ROOT to the pinned built Jelly checkout.')
const reports = await analyzeJelly({
  engineDir,
  baseDir: root,
  projectConfig: configPath,
  entries: [resolve(directory, 'fixture/workflow.ts')],
  queries: [...queried.values()].map(({ span }) => span),
})
const describe = (span) => ({
  file: relative(directory, span.file),
  start: span.start,
  end: span.end,
})
console.log(
  JSON.stringify(
    {
      engine: reports.engine,
      diagnostics: {
        errors: reports.diagnostics.errors,
        warnings: reports.diagnostics.warnings,
        incomplete: reports.diagnostics.incomplete,
      },
      calls: reports.raw.map(({ site, targets, status, external, native }) => ({
        ...describe(site),
        expression: queried.get(JSON.stringify([site.file, site.start, site.end]))?.expression,
        status,
        targets: targets.map(describe),
        external,
        native,
      })),
    },
    null,
    2,
  ),
)
