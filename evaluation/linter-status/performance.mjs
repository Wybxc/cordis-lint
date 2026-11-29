import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { basename, dirname, extname, join, resolve } from 'node:path'
import { performance } from 'node:perf_hooks'
import parser from '@typescript-eslint/parser'
import { ESLint } from 'eslint'
import ts from 'typescript'
import {
  analyzer,
  checkCli,
  compilerConfig,
  corpus,
  git,
  plugin,
  programFor,
  relativeFile,
  requireHere,
  sourceFiles,
  timed,
  workspace,
  writeJson,
} from './corpus.mjs'

const analyze = analyzer.analyzeEffectsSource
const tsc = requireHere.resolve('typescript/bin/tsc')
const tsconfigNotebook = 'examples/notebook-tutorial/tsconfig.json'
const workloads = {
  'notebook-app': { file: 'notebook.ts', edit: 'show' },
  'lifecycle-effects': { file: 'app.ts', edit: 'createNotesApplication' },
  'agent-all': { file: 'app.ts', edit: 'createManagedHarness' },
}
const [sampleArg = '5', raw = 'evaluation/linter-status/raw/performance.json'] = process.argv.slice(2)
const samples = Number(sampleArg)
assert.ok(Number.isInteger(samples) && samples >= 3)
const warmQueries = 50

function unchangedResult(reports, expected) {
  assert.deepEqual(reports, expected)
}

function reportSize(reports) {
  return {
    components: reports.reduce((sum, report) => sum + report.components, 0),
    obligations: reports.reduce((sum, report) => sum + report.obligations.length, 0),
  }
}

function audit(program) {
  return sourceFiles(program).map((source) => analyze(program, source))
}

function diagnostics(program) {
  return ts
    .getPreEmitDiagnostics(program)
    .filter(({ category }) => category === ts.DiagnosticCategory.Error)
}

function command(args) {
  const result = spawnSync(process.execPath, args, { cwd: workspace, encoding: 'utf8' })
  if (result.error) throw result.error
  assert.equal(result.status, 0, result.stderr || result.stdout)
  return result.stdout
}

function statistics(values) {
  const sorted = values.toSorted((left, right) => left - right)
  const middle = Math.floor(sorted.length / 2)
  const median = sorted.length % 2 ? sorted[middle] : (sorted[middle - 1] + sorted[middle]) / 2
  return { median: Number(median.toFixed(3)), min: sorted[0], max: sorted.at(-1), samples: values }
}

function collect(results) {
  return Object.fromEntries(
    Object.keys(results[0]).map((key) => [key, statistics(results.map((result) => result[key]))]),
  )
}

function repeat(run, count) {
  let last
  for (let iteration = 0; iteration < count; iteration++) last = run()
  return last
}

function change(source, name) {
  assert.ok(source)
  const target = source.statements.find(
    (statement) => ts.isFunctionDeclaration(statement) && statement.name?.text === name,
  )
  assert.ok(target?.body, name)
  const offset = target.body.getStart(source) + 1
  return source.text.slice(0, offset) + '\n  void 0\n' + source.text.slice(offset)
}

function languageSession(parsed) {
  const snapshots = new Map()
  const changed = new Set()
  const service = ts.createLanguageService({
    getCompilationSettings: () => parsed.options,
    getCurrentDirectory: () => workspace,
    getDefaultLibFileName: ts.getDefaultLibFilePath,
    getScriptFileNames: () => parsed.fileNames,
    getScriptVersion: (file) => (changed.has(file) ? '1' : '0'),
    getScriptSnapshot(file) {
      if (snapshots.has(file)) return snapshots.get(file)
      const text = ts.sys.readFile(file)
      if (text === undefined) return undefined
      const snapshot = ts.ScriptSnapshot.fromString(text)
      snapshots.set(file, snapshot)
      return snapshot
    },
    fileExists: ts.sys.fileExists,
    readFile: ts.sys.readFile,
    readDirectory: ts.sys.readDirectory,
    directoryExists: ts.sys.directoryExists,
    getDirectories: ts.sys.getDirectories,
    realpath: ts.sys.realpath,
  })
  return {
    service,
    change(file, text) {
      changed.add(file)
      snapshots.set(file, ts.ScriptSnapshot.fromString(text))
    },
  }
}

function samplesFor(project, workload) {
  const parsed = compilerConfig(project.project)
  const target = parsed.fileNames.find((file) => basename(file) === workload.file)
  assert.ok(target)
  const typed = programFor(parsed)
  assert.deepEqual(diagnostics(typed), [])
  const edited = change(typed.getSourceFile(target), workload.edit)
  const expected = audit(typed)
  const reuseKeys = { oldProgramReusedAfterEdit: [], unchangedSourceIdentities: [] }
  const results = []
  function measure(index) {
    const cold = {}
    const typeScriptProcess = () => {
      cold.typeScriptCli = timed(() => command([tsc, '--noEmit', '--project', project.project])).ms
    }
    const cordisProcess = () => {
      const checked = checkCli(project, 'json')
      assert.equal(checked.exit, 0, JSON.stringify(checked.output.diagnostics))
      assert.equal(checked.output.obligations.length, reportSize(expected).obligations)
      cold.effectsCli = checked.ms
    }
    for (const run of index % 2
      ? [cordisProcess, typeScriptProcess]
      : [typeScriptProcess, cordisProcess])
      run()

    const fresh = timed(() => programFor(parsed))
    const base = timed(() => diagnostics(fresh.value))
    assert.deepEqual(base.value, [])
    const full = timed(() => audit(fresh.value))
    unchangedResult(full.value, expected)

    const oneFileProgram = programFor(parsed)
    assert.deepEqual(diagnostics(oneFileProgram), [])
    const oneFile = timed(() => analyze(oneFileProgram, oneFileProgram.getSourceFile(target)))

    const cached = timed(() => repeat(() => audit(typed), warmQueries))
    unchangedResult(cached.value, expected)

    const session = languageSession(parsed)
    try {
      const before = session.service.getProgram()
      assert.ok(before)
      assert.deepEqual(diagnostics(before), [])
      unchangedResult(audit(before), expected)
      session.change(target, edited)
      const rebuild = timed(() => session.service.getProgram())
      const after = rebuild.value
      assert.ok(after)
      const afterTypeScript = timed(() => diagnostics(after))
      assert.deepEqual(afterTypeScript.value, [])
      for (const source of sourceFiles(after)) {
        if (source.fileName === target) assert.equal(source.text, edited)
      }
      const afterAudit = timed(() => audit(after))
      assert.deepEqual(reportSize(afterAudit.value), reportSize(expected))
      reuseKeys.oldProgramReusedAfterEdit.push(after === before)
      reuseKeys.unchangedSourceIdentities.push(
        sourceFiles(after).filter(
          (source) => source.fileName !== target && source === before.getSourceFile(source.fileName),
        ).length,
      )
      return {
        ...cold,
        createProgram: fresh.ms,
        typeScriptDiagnosticsAfterBuild: base.ms,
        allSourceAuditAfterDiagnostics: full.ms,
        oneFileAuditAfterDiagnostics: oneFile.ms,
        unchangedAuditPerQuery: Number((cached.ms / warmQueries).toFixed(3)),
        programAfterOneFunctionEdit: rebuild.ms,
        typeScriptDiagnosticsAfterEdit: afterTypeScript.ms,
        allSourceAuditAfterEditAndDiagnostics: afterAudit.ms,
      }
    } finally {
      session.service.dispose()
    }
  }
  measure(0)
  for (const values of Object.values(reuseKeys)) values.length = 0
  for (let index = 0; index < samples; index++) results.push(measure(index))
  return {
    project: project.project,
    file: relativeFile(target),
    editFunction: workload.edit,
    sources: sourceFiles(typed).length,
    ...reportSize(expected),
    reuse: reuseKeys,
    timingMs: collect(results),
  }
}

async function editorProxy() {
  const parsed = compilerConfig(tsconfigNotebook)
  const program = programFor(parsed)
  const file = parsed.fileNames.find((path) => basename(path) === 'notebook.ts')
  const source = program.getSourceFile(file)
  const edit = change(source, 'show')
  const create = (rules, projectService) =>
    new ESLint({
      cwd: workspace,
      overrideConfigFile: true,
      overrideConfig: [
        {
          files: ['**/*.ts'],
          languageOptions: {
            parser,
            parserOptions: { projectService, tsconfigRootDir: workspace },
          },
          plugins: { cordis: plugin },
          rules,
        },
      ],
    })
  const syntax = create({}, false)
  const typed = create({}, true)
  const checked = create({ 'cordis/direct-effects': 'error' }, true)
  async function lint(instance, text) {
    const start = performance.now()
    const [report] = await instance.lintText(text, { filePath: file })
    const ms = Number((performance.now() - start).toFixed(3))
    assert.equal(report.fatalErrorCount, 0, JSON.stringify(report.messages))
    assert.deepEqual(report.messages, [])
    return ms
  }
  const firstTyped = await lint(typed, source.text)
  const firstRuleWithWarmParser = await lint(checked, source.text)
  const groups = []
  for (let index = 0; index < samples; index++) {
    const first = index % 2 === 0
    const order = first
      ? [
          [typed, 'typed'],
          [checked, 'typedWithRule'],
        ]
      : [
          [checked, 'typedWithRule'],
          [typed, 'typed'],
        ]
    const values = {
      syntaxOnlyUnchanged: await lint(syntax, source.text),
      ruleWithOneFunctionEdit: await lint(checked, edit),
    }
    for (const [instance, label] of order) values[label] = await lint(instance, source.text)
    groups.push(values)
  }
  return {
    file: relativeFile(file),
    config: tsconfigNotebook,
    firstTyped,
    firstRuleWithWarmParser,
    timingMs: collect(groups),
  }
}

function scaling(size, iterations) {
  const item = corpus.find(({ name }) => name === 'notebook-app')
  const parsed = compilerConfig(item.project)
  const source = programFor(parsed).getSourceFile(parsed.fileNames[0])
  const ext = extname(source.fileName)
  const copies = new Set(
    Array.from({ length: size }, (_, index) => {
      const file = join(dirname(source.fileName), '.measurement-copy-' + index + ext)
      assert.equal(existsSync(file), false)
      return file
    }),
  )
  function run() {
    const host = ts.createCompilerHost(parsed.options)
    const get = host.getSourceFile.bind(host)
    host.getSourceFile = (file, options, error, fresh) =>
      copies.has(file)
        ? ts.createSourceFile(file, source.text, options, true)
        : get(file, options, error, fresh)
    const build = timed(() => programFor({ ...parsed, fileNames: [...copies] }, host))
    const check = timed(() => diagnostics(build.value))
    assert.deepEqual(check.value, [])
    const effects = timed(() => audit(build.value))
    const sizeCounts = reportSize(effects.value)
    assert.deepEqual(sizeCounts, { components: 4 * size, obligations: 31 * size })
    return { createProgram: build.ms, typeScriptDiagnostics: check.ms, allSourceAudit: effects.ms }
  }
  run()
  return { virtualSourceFiles: size, timingMs: collect(Array.from({ length: iterations }, run)) }
}

const result = {
  checkout: git('rev-parse', 'HEAD'),
  sampleCount: samples,
  warmQueriesPerSample: warmQueries,
  workloads: Object.fromEntries(
    Object.entries(workloads).map(([name, detail]) => {
      console.log('Measuring', name)
      return [
        name,
        samplesFor(
          corpus.find((item) => item.name === name),
          detail,
        ),
      ]
    }),
  ),
  editorProxy: await editorProxy(),
  scale: [1, 4, 16, 64].map((size) => scaling(size, samples)),
  workerMaxRssKiB: process.resourceUsage().maxRSS,
}
writeJson(resolve(workspace, raw), result)
console.log('Saved', raw)
