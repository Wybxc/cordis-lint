import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs'
import { cpus } from 'node:os'
import { dirname, resolve } from 'node:path'
import { createRequire } from 'node:module'
import { pathToFileURL } from 'node:url'
import ts from 'typescript'
import {
  analyzer,
  checkCli,
  compilerConfig,
  corpus,
  git,
  programFor,
  relativeFile,
  requireHere,
  resolvedCase,
  sourceFiles,
  study,
  timed,
  workspace,
  writeJson,
} from './corpus.mjs'

const nativeControlPath = 'tests/integration/native-migration.test.mjs'
const baseline = '21c67073a7ecb70422e464a9f4c82c782a04dee6'
const measuredSource = [
  'packages/cordis-safe/src',
  'packages/eslint-plugin-cordis/src',
  'examples',
  nativeControlPath,
  'pnpm-lock.yaml',
]
const argv = process.argv.slice(2)
const output = resolve(workspace, argv[0] ?? 'evaluation/linter-status/raw')
const modeFor = {
  plan: analyzer.analyzeSource,
  effects: analyzer.analyzeEffectsSource,
  native: analyzer.analyzeNativeSource,
}
const lifecycleNames = new Set([
  'acquire',
  'bind',
  'cancel',
  'derive',
  'dispatch',
  'dispose',
  'emit',
  'implement',
  'install',
  'mount',
  'provide',
  'provideAsync',
  'publish',
  'restart',
  'retire',
  'spawn',
  'start',
  'use',
  'withComponent',
  'withPublication',
  'withScope',
])

function nativeControls() {
  const folder = mkdtempSync(resolve(study, '.native-controls-'))
  const fromExample = createRequire(resolve(workspace, 'examples/existing-cordis/package.json'))
  const native = resolve(folder, 'node_modules')
  mkdirSync(resolve(native, '@types'), { recursive: true })
  symlinkSync(dirname(dirname(fromExample.resolve('cordis'))), resolve(native, 'cordis'), 'junction')
  symlinkSync(
    dirname(requireHere.resolve('@types/node/package.json')),
    resolve(native, '@types/node'),
    'junction',
  )
  const source = ts.createSourceFile(
    nativeControlPath,
    readFileSync(resolve(workspace, nativeControlPath), 'utf8'),
    ts.ScriptTarget.Latest,
    true,
    ts.ScriptKind.JS,
  )
  const names = { legacySource: 'legacy.ts', ownedSource: 'owned.ts', lookalikeSource: 'lookalike.ts' }
  const files = []
  for (const statement of source.statements) {
    if (!ts.isVariableStatement(statement)) continue
    for (const { name, initializer } of statement.declarationList.declarations) {
      if (!ts.isIdentifier(name) || !Object.hasOwn(names, name.text)) continue
      assert.ok(initializer && ts.isNoSubstitutionTemplateLiteral(initializer))
      const file = names[name.text]
      writeFileSync(resolve(folder, file), initializer.text)
      files.push(file)
    }
  }
  assert.deepEqual(files, Object.values(names))
  writeJson(resolve(folder, 'package.json'), { type: 'module' })
  writeJson(resolve(folder, 'tsconfig.json'), {
    compilerOptions: {
      module: 'NodeNext',
      moduleResolution: 'NodeNext',
      target: 'ES2022',
      strict: true,
      skipLibCheck: true,
      types: ['node'],
    },
    files,
  })
  return folder
}

function diagnosticsOf(program, project) {
  return ts.getPreEmitDiagnostics(program).map((item) => {
    const point =
      item.file && item.start !== undefined ? item.file.getLineAndCharacterOfPosition(item.start) : null
    return {
      code: 'TS' + item.code,
      level: ts.DiagnosticCategory[item.category],
      file: item.file ? relativeFile(item.file.fileName) : project,
      line: point ? point.line + 1 : undefined,
      column: point ? point.character + 1 : undefined,
      message: ts.flattenDiagnosticMessageText(item.messageText, '\n'),
    }
  })
}

function sourceInventory(program, sources, report) {
  const checker = program.getTypeChecker()
  const rootNames = new Set(program.getRootFileNames().map(relativeFile))
  const location = (file, line, column) => [file, line, column].join(':')
  const directStarts = new Set(
    report.obligations
      .filter(({ kind, file, line, column }) => kind === 'direct-effects' && file && line && column)
      .map(({ file, line, column }) => location(file, line, column)),
  )
  const reportedFiles = new Set(
    [...report.obligations, ...report.diagnostics]
      .filter(({ file, line }) => file && line)
      .map(({ file }) => file),
  )
  const componentSites = new Set(
    (report.structuralWords ?? []).map(({ component: { file, offset } }) => file + ':' + offset),
  )
  const structuralSites = new Set(
    (report.structuralWords ?? []).flatMap((receipt) =>
      receipt.status === 'exact'
        ? receipt.steps.map(({ at: { file, offset } }) => file + ':' + offset)
        : [],
    ),
  )
  const structures = { provide: 0, provideAsync: 0, spawn: 0 }
  const files = sources.map((source) => {
    const file = relativeFile(source.fileName)
    const counts = {
      file,
      root: rootNames.delete(file),
      positionedDiagnosticOrObligation: reportedFiles.has(file),
      lines: source.getLineStarts().length,
      functionBodies: 0,
      exactFunctionObligationStarts: 0,
      callSites: 0,
      syntacticLifecycleCallSites: 0,
      componentConstructorCandidates: 0,
      constructorSitesWithStructuralWord: 0,
      syntacticStructuralCallSites: 0,
      structuralCallSitesInExactWords: 0,
    }
    function visit(node) {
      const key = file + ':' + node.getStart(source)
      if (ts.isFunctionLike(node) && node.body) {
        counts.functionBodies++
        const { line, character } = source.getLineAndCharacterOfPosition(node.getStart(source))
        if (directStarts.has(location(file, line + 1, character + 1)))
          counts.exactFunctionObligationStarts++
      }
      if (ts.isCallExpression(node)) {
        counts.callSites++
        const callee = ts.isPropertyAccessExpression(node.expression)
          ? node.expression.name
          : node.expression
        const name = ts.isIdentifier(callee) ? callee.text : ''
        if (lifecycleNames.has(name)) counts.syntacticLifecycleCallSites++
        if (Object.hasOwn(structures, name)) {
          counts.syntacticStructuralCallSites++
          if (structuralSites.has(key)) counts.structuralCallSitesInExactWords++
        }
        let symbol = checker.getSymbolAtLocation(callee)
        if (symbol && symbol.flags & ts.SymbolFlags.Alias) symbol = checker.getAliasedSymbol(symbol)
        if (name === 'defineComponent' || symbol?.name === 'defineComponent') {
          counts.componentConstructorCandidates++
          if (componentSites.has(key)) counts.constructorSitesWithStructuralWord++
        }
      }
      ts.forEachChild(node, visit)
    }
    visit(source)
    return counts
  })
  const sum = (key) => files.reduce((count, file) => count + Number(file[key]), 0)
  const totals = Object.fromEntries(
    Object.keys(files[0] ?? {})
      .filter((key) => key !== 'file')
      .map((key) => [key, sum(key)]),
  )
  const excluded = program.getSourceFiles().filter((source) => !sources.includes(source))
  return {
    totals,
    excludedDeclaredSources: excluded.filter(({ isDeclarationFile }) => isDeclarationFile).length,
    excludedExternalImplementationSources: excluded.filter(
      ({ isDeclarationFile }) => !isDeclarationFile,
    ).length,
    rootsOutsideSourceLoop: [...rootNames],
    files,
  }
}

function inspect(item, report) {
  const config = timed(() => compilerConfig(item.project))
  const build = timed(() => programFor(config.value))
  const program = build.value
  const typed = timed(() => diagnosticsOf(program, item.project))
  const sources = sourceFiles(program)
  assert.equal(sources.length, report.coverage.sources)
  const analyze = () => sources.map((source) => modeFor[item.mode](program, source))
  const analyzed = timed(analyze)
  const repeated = timed(() => {
    for (let iteration = 0; iteration < 20; iteration++) analyze()
  })
  const inventory = sourceInventory(program, sources, report)
  return {
    tsDiagnostics: typed.value,
    inventory,
    timingsMs: {
      readAndParseConfig: config.ms,
      createProgram: build.ms,
      typeScriptDiagnostics: typed.ms,
      firstSourcePass: analyzed.ms,
      averageOf20ReusedSourcePasses: Number((repeated.ms / 20).toFixed(3)),
    },
    workerMaxRssKiB: process.resourceUsage().maxRSS,
    workerResidentKiB: Math.round(process.memoryUsage().rss / 1024),
  }
}

function normalized(value, temporary) {
  let encoded = JSON.stringify(value)
    .replaceAll(pathToFileURL(workspace).href + '/', 'file:///WORKSPACE/')
    .replaceAll(workspace + '/', '')
  if (temporary) {
    encoded = encoded.replaceAll(
      relativeFile(temporary),
      'evaluation/linter-status/generated-native-controls',
    )
  }
  return JSON.parse(encoded)
}

function measure(item, temporary) {
  const command = checkCli(item, 'json')
  const strict = checkCli(item, 'json', true)
  assert.deepEqual(strict.output, { ...command.output, strict: true })
  const { obligations, diagnostics, structuralWords = [], verdict, coverage } = command.output
  const byObligation = {}
  for (const { kind, phase, check, verdict } of obligations) {
    const label = [kind, phase, check].filter(Boolean).join('/')
    const counts = (byObligation[label] ??= { verified: 0, refuted: 0, unknown: 0 })
    counts[verdict]++
  }
  const byDiagnostic = {}
  for (const { category, rule } of diagnostics) {
    const label = category + '/' + rule
    byDiagnostic[label] = (byDiagnostic[label] ?? 0) + 1
  }
  const data = {
    ...item,
    verdict,
    coverage,
    obligations: byObligation,
    diagnostics: byDiagnostic,
    structuralWords: {
      exact: structuralWords.filter(({ status }) => status === 'exact').length,
      unknown: structuralWords.filter(({ status }) => status === 'unknown').length,
    },
    cli: { args: command.args, exit: command.exit, strictExit: strict.exit, coldProcessMs: command.ms },
  }
  if (item.project) {
    const worker = spawnSync(
      process.execPath,
      [import.meta.filename, '--inspect', JSON.stringify(item)],
      {
        cwd: workspace,
        input: JSON.stringify(command.output),
        encoding: 'utf8',
        maxBuffer: 16 * 1024 * 1024,
      },
    )
    if (worker.error) throw worker.error
    assert.equal(worker.status, 0, worker.stderr)
    Object.assign(data, JSON.parse(worker.stdout))
  }
  const raw = resolve(output, item.name)
  writeJson(raw + '.json', normalized(command.output, temporary))
  if (['notebook-tutorial', 'native-controls', 'dsh-published-plugin'].includes(item.name)) {
    const sarif = checkCli(item, 'sarif')
    assert.equal(sarif.exit, command.exit)
    writeJson(raw + '.sarif', normalized(sarif.output, temporary))
  }
  return normalized(data, temporary)
}

function main() {
  const head = git('rev-parse', 'HEAD')
  assert.equal(
    git('diff', '--name-only', baseline, '--', ...measuredSource),
    '',
    'Measured source must match the stated baseline.',
  )
  mkdirSync(output, { recursive: true })
  const temporary = nativeControls()
  try {
    const results = corpus.map((original) => {
      const item = resolvedCase(original)
      if (item.omitted) return item
      if (item.name === 'native-controls')
        item.project = relativeFile(resolve(temporary, 'tsconfig.json'))
      const measured = measure(item, item.name === 'native-controls' ? temporary : undefined)
      console.log(item.name, measured.verdict, measured.coverage)
      return measured
    })
    writeJson(resolve(output, 'summary.json'), {
      analyzerAndCorpusCommit: baseline,
      checkoutHead: head,
      environment: {
        node: process.version,
        typeScript: ts.version,
        eslint: requireHere('eslint/package.json').version,
        parser: requireHere('@typescript-eslint/parser/package.json').version,
        platform: process.platform,
        release: process.release.name,
        arch: process.arch,
        cpu: cpus()[0]?.model,
      },
      results,
    })
  } finally {
    rmSync(temporary, { recursive: true, force: true })
  }
}

if (argv[0] === '--inspect') {
  const report = JSON.parse(readFileSync(0, 'utf8'))
  console.log(JSON.stringify(inspect(JSON.parse(argv[1]), report)))
} else {
  main()
}
