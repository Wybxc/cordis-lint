const assert = require('node:assert/strict')
const { createHash } = require('node:crypto')
const { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } = require('node:fs')
const { createRequire, SourceMap } = require('node:module')
const { tmpdir } = require('node:os')
const { join, resolve } = require('node:path')
const { performance } = require('node:perf_hooks')
const { parseArgs } = require('node:util')
const ts = require('typescript')

const pins = {
  '1.0.96':
    'sha512-L4HJYWeja+oAki7P8pPpF4cknoLYspB4An7XoQmskX1fM5na7efSCk9cesgfD1xH6t9Ao8US3Tx9Tju1vzG85w==',
  '2.0.0-beta.2':
    'sha512-/KMXXUu5645vfyQfDi5GnRc3ec27mNSiosSXMqbJWLCYbOcRP2Pz5OpZf1gjVQgawnBL2uPvMGuMrbd7Vs3ouA==',
}
const { values } = parseArgs({
  options: { install: { type: 'string' }, 'agent-harness': { type: 'boolean' } },
})
assert.ok(
  values.install,
  'Pass --install <directory containing npm-installed arkanalyzer and package-lock.json>.',
)
const install = resolve(values.install)
const lock = JSON.parse(readFileSync(join(install, 'package-lock.json'), 'utf8'))
const pinned = lock.packages['node_modules/arkanalyzer']
assert.equal(pinned?.integrity, pins[pinned?.version])
assert.ok(pinned?.integrity, 'Install a pinned ArkAnalyzer release listed in this probe.')
const engineRequire = createRequire(join(install, 'package.json'))
const manifest = engineRequire('arkanalyzer/package.json')
assert.equal(manifest.version, pinned.version)
const start = performance.now()
const { Scene, SceneConfig } = engineRequire('arkanalyzer')
const importMs = performance.now() - start

const corpus = values['agent-harness']
  ? {
      directory: '../../examples/agent-harness',
      files: [
        'app',
        'domain',
        'grouped-observation-evidence',
        'grouped-settlement-evidence',
        'native',
        'policy-startup-evidence',
        'prompt-publication-domain',
      ],
      entries: ['runGroupedSettlementEvidence'],
      methods:
        /^(observe|buildIndex|releaseIndex|runGroupedSettlementEvidence|%AM\d+\$runGroupedSettlementEvidence)$/,
      variants: ['raw-nodenext'],
    }
  : {
      directory: 'fixture',
      files: ['workflow', 'prepare'],
      entries: ['execute', 'repeated'],
      methods: /^(execute|repeated|prepare|bindNext|%AM0\$bindNext)$/,
      variants: ['raw-nodenext', 'emitted-es2022', 'extensionless-control'],
    }

const source = Object.fromEntries(
  corpus.files.map((name) => [
    name,
    readFileSync(join(__dirname, corpus.directory, name + '.ts'), 'utf8'),
  ]),
)
const fixtureSha256 = Object.fromEntries(
  Object.entries(source).map(([name, text]) => [
    name + '.ts',
    createHash('sha256').update(text).digest('hex'),
  ]),
)

function stage(directory, variant) {
  mkdirSync(directory)
  writeFileSync(join(directory, 'package.json'), '{"type":"module"}\n')
  writeFileSync(
    join(directory, 'tsconfig.json'),
    JSON.stringify({
      compilerOptions: {
        module: 'NodeNext',
        moduleResolution: 'NodeNext',
        target: 'ES2022',
        strict: true,
        allowJs: true,
      },
      include: ['*.ts', '*.js'],
    }),
  )
  const maps = new Map()
  for (const [name, text] of Object.entries(source)) {
    if (variant === 'emitted-es2022') {
      const emitted = ts.transpileModule(text, {
        fileName: name + '.ts',
        compilerOptions: {
          module: ts.ModuleKind.ES2022,
          target: ts.ScriptTarget.ES2022,
          sourceMap: true,
          inlineSources: true,
        },
      })
      writeFileSync(join(directory, name + '.js'), emitted.outputText)
      writeFileSync(join(directory, name + '.js.map'), emitted.sourceMapText)
      maps.set(name + '.js', new SourceMap(JSON.parse(emitted.sourceMapText)))
    } else {
      const input =
        variant === 'extensionless-control' ? text.replace("'./prepare.js'", "'./prepare'") : text
      writeFileSync(join(directory, name + '.ts'), input)
    }
  }
  return maps
}

function inspectMethod(method, maps) {
  const blocks = [...method.getCfg().getBlocks()]
  const ids = new Map(blocks.map((block, index) => [block, index]))
  const file = method.getDeclaringArkFile().getName()
  const indices = (neighbors) => neighbors?.map((block) => ids.get(block)) ?? []
  return {
    name: method.getName(),
    file,
    signature: method.getSignature().toString(),
    blocks: blocks.map((block, id) => ({
      id,
      normal: indices(block.getSuccessors()),
      exceptional: indices(block.getExceptionalSuccessorBlocks()),
      statements: block.getStmts().map((statement) => {
        const position = statement.getOriginPositionInfo()
        const line = position.getLineNo()
        const column = position.getColNo()
        const mapped = line > 0 && column > 0 && maps.get(file)?.findEntry(line - 1, column - 1)
        return {
          line,
          column,
          text: statement.toString(),
          target: statement.getInvokeExpr()?.getMethodSignature().toString(),
          ...(mapped?.originalSource && {
            authored: {
              file: mapped.originalSource,
              line: mapped.originalLine + 1,
              column: mapped.originalColumn + 1,
            },
          }),
        }
      }),
    })),
    traps:
      method
        .getBody()
        .getTraps()
        ?.map((trap) => ({
          protected: indices(trap.getTryBlocks()),
          handlers: indices(trap.getCatchBlocks()),
        })) ?? [],
  }
}

function inspect(directory, maps) {
  const begin = performance.now()
  const config = new SceneConfig()
  config.buildFromProjectDir(directory)
  const scene = new Scene()
  scene.buildSceneFromProjectDir(config)
  scene.inferTypes()
  const declared = scene.getMethods()
  const entry = declared.filter((method) => corpus.entries.includes(method.getName()))
  assert.equal(entry.length, corpus.entries.length)
  const methods = declared
    .filter((method) => method.getBody() && corpus.methods.test(method.getName()))
    .map((method) => inspectMethod(method, maps))
  const callGraph = Object.fromEntries(
    ['CHA', 'RTA'].map((mode) => {
      const graph = scene['makeCallGraph' + mode](entry.map((method) => method.getSignature()))
      return [
        mode,
        [...graph.getCallEdges()].map((edge) => ({
          source: edge.getSrcNode().getMethod().toString(),
          target: edge.getDstNode().getMethod().toString(),
          direct: edge.hasDirectCall(),
        })),
      ]
    }),
  )
  return {
    files: scene.getFiles().map((file) => file.getName()),
    methods,
    callGraph,
    elapsedMs: performance.now() - begin,
  }
}

const scratch = mkdtempSync(join(tmpdir(), 'cordis-ark-probe-'))
const previous = process.cwd()
try {
  process.chdir(scratch)
  const variants = Object.fromEntries(
    corpus.variants.map((variant) => {
      const directory = join(scratch, variant)
      return [variant, inspect(directory, stage(directory, variant))]
    }),
  )
  console.log(
    JSON.stringify(
      {
        version: manifest.version,
        integrity: pinned.integrity,
        environment: {
          node: process.versions.node,
          platform: process.platform,
          arch: process.arch,
          typescript: ts.version,
        },
        importMs,
        maxRssKiB: process.resourceUsage().maxRSS,
        fixtureSha256,
        variants,
      },
      null,
      2,
    ),
  )
} finally {
  process.chdir(previous)
  rmSync(scratch, { force: true, recursive: true })
}
