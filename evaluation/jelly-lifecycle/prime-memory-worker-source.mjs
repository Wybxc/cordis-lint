import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { mkdir, readFile, realpath, symlink, writeFile } from 'node:fs/promises'
import { dirname, join, posix } from 'node:path'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'

const root = new URL('../../', import.meta.url)
const packageName = 'dsh-prime-memory@0.26.72'
const workerFile = 'dist/store/memory-worker.js'
const manifestSha256 = 'aa8150a3f6b15ce24cee939ed2f218cfca81ab6eca149fea4a495ae49e033fc0'
// Hash of the sorted [archive-relative name, per-file SHA-256] pairs, reproduced
// from the npm tarball whose SHA-512 is pinned by the Prime Memory fixture lock.
const closureSha256 = '2fb98e712b3bce77060bb876540d28731796069e5f7a8f65f735de3520331639'
const sha256 = (value) => createHash('sha256').update(value).digest('hex')

export const installedPrimeMemory = fileURLToPath(
  new URL('examples/dsh-prime-memory-worker/fixture/node_modules/dsh-prime-memory/', root),
)

function location(source, node) {
  const start = node.getStart(source)
  const { line, character } = source.getLineAndCharacterOfPosition(start)
  return { file: source.fileName, start, end: node.end, line: line + 1, column: character + 1 }
}

function visit(node, inspect) {
  inspect(node)
  ts.forEachChild(node, (child) => visit(child, inspect))
}

function imports(source) {
  const dependencies = []
  visit(source, (node) => {
    let specifier
    if (ts.isImportDeclaration(node) || ts.isExportDeclaration(node)) {
      specifier = node.moduleSpecifier
    } else if (
      ts.isCallExpression(node) &&
      (node.expression.kind === ts.SyntaxKind.ImportKeyword ||
        (ts.isIdentifier(node.expression) && node.expression.text === 'require'))
    ) {
      specifier = node.arguments[0]
      assert.ok(specifier, node.getText(source))
    }
    if (!specifier) return
    assert.ok(ts.isStringLiteralLike(specifier), node.getText(source))
    dependencies.push({ specifier: specifier.text, ...location(source, node) })
  })
  return dependencies
}

function entrySites(sources) {
  const probes = [
    ['parent-port-and-worker-data', workerFile, 'import { parentPort, workerData }'],
    ['inbound-messages', workerFile, "port.on('message',"],
    ['reply', workerFile, 'port?.postMessage({ id, ok, value, error })'],
    ['database-open', workerFile, 'new MemoryDb(data.dbPath, data.dimensions ?? 0)'],
    ['durable-metadata-write', workerFile, 'handle.patchL1Metadata(String(args[0]), args[1])'],
    ['sqlite-binding', 'dist/store/sqlite.js', "require('node:sqlite')"],
    [
      'extension-enabled-database',
      'dist/store/sqlite.js',
      'new DbSync(dbPath, { allowExtension: true })',
    ],
    ['sqlite-extension-load', 'dist/store/sqlite.js', 'sqliteVec.load(this.db)'],
    ['native-tokenizer-load', 'dist/util/tokenizer.js', "require('@node-rs/jieba')"],
  ]
  return probes.map(([label, file, text]) => {
    const source = sources.get(file).ast
    const matches = []
    visit(source, (node) => {
      if (
        (ts.isImportDeclaration(node) || ts.isCallExpression(node) || ts.isNewExpression(node)) &&
        node.getText(source).startsWith(text)
      ) {
        matches.push(node)
      }
    })
    assert.equal(matches.length, 1, label)
    return { label, ...location(source, matches[0]), sha256: sources.get(file).sha256 }
  })
}

/** Authenticate and inspect bytes. This helper never imports any published module. */
export async function inspectPrimeMemoryWorkerArchive(packageDir = installedPrimeMemory) {
  const manifest = await readFile(join(packageDir, 'package.json'))
  assert.equal(sha256(manifest), manifestSha256, 'Prime Memory package.json')
  const sources = new Map()
  const external = []
  const todo = [workerFile]
  while (todo.length) {
    const file = todo.pop()
    if (sources.has(file)) continue
    const bytes = await readFile(join(packageDir, file))
    const ast = ts.createSourceFile(file, bytes.toString('utf8'), ts.ScriptTarget.Latest, true)
    const digest = sha256(bytes)
    sources.set(file, { bytes, ast, sha256: digest })
    for (const edge of imports(ast)) {
      if (edge.specifier.startsWith('.')) {
        const target = posix.join(posix.dirname(file), edge.specifier)
        assert.ok(target.startsWith('dist/') && target.endsWith('.js'), edge.specifier)
        todo.push(target)
      } else {
        external.push({ ...edge, sha256: digest })
      }
    }
  }
  const hashed = [...sources.keys()].sort().map((file) => [file, sources.get(file).sha256])
  assert.equal(hashed.length, 30)
  assert.equal(sha256(JSON.stringify(hashed)), closureSha256, 'Prime Memory Worker source closure')
  return {
    manifest,
    sources,
    witness: {
      package: packageName,
      manifestSha256,
      closureSha256,
      files: hashed.map(([file, sha256]) => ({ file, sha256 })),
      external: external.sort((left, right) =>
        left.file === right.file ? left.start - right.start : left.file.localeCompare(right.file),
      ),
      sites: entrySites(sources),
    },
  }
}

const controlSources = {
  'read-only.js':
    "import { readFileSync } from 'node:fs'\nreadFileSync('/__cordis_static_fixture__', 'utf8')\n",
  'durable-write.js':
    "import { writeFileSync } from 'node:fs'\nwriteFileSync('/__cordis_static_fixture__', 'test')\n",
  'opaque-import.js': "import * as opaque from 'unavailable-prime-memory-fixture'\nexport { opaque }\n",
}

/** Put the published Worker on disk unchanged and give the analyzer an authored root. */
export async function stagePrimeMemoryWorkerSource(packageDir, baseDir, { controls = true } = {}) {
  const { manifest, sources, witness } = await inspectPrimeMemoryWorkerArchive(packageDir)
  const entry = 'host.ts'
  const worker = 'package/' + workerFile
  const payloads = [worker]
  await mkdir(join(baseDir, 'package'), { recursive: true })
  await writeFile(join(baseDir, 'package/package.json'), manifest)
  for (const [file, source] of sources) {
    const output = join(baseDir, 'package', file)
    await mkdir(dirname(output), { recursive: true })
    await writeFile(output, source.bytes)
  }
  if (controls) {
    await mkdir(join(baseDir, 'controls'))
    for (const [name, source] of Object.entries(controlSources)) {
      const path = 'controls/' + name
      await writeFile(join(baseDir, path), source)
      payloads.push(path)
    }
  }
  await writeFile(join(baseDir, 'package.json'), JSON.stringify({ type: 'module' }))
  await symlink(
    await realpath(fileURLToPath(new URL('node_modules/', root))),
    join(baseDir, 'node_modules'),
    'junction',
  )
  for (const [index, file] of payloads.entries()) {
    const component = `export const Owner${index} = defineComponent({ name: 'Worker owner ${index}' }, ctx => {
  ctx.start(async startup => {
    await startup.acquire(workerDriver(new URL('./${file}', import.meta.url)))
  })
})`
    const hostModule = index === 0 ? entry : `host-control-${index}.ts`
    const imports =
      index === 0
        ? payloads
            .slice(1)
            .map((_, offset) => `export * from './host-control-${offset + 1}.js'`)
            .join('\n')
        : ''
    await writeFile(
      join(baseDir, hostModule),
      `import { defineComponent } from 'cordis-safe'\nimport { workerDriver } from 'cordis-safe/worker'\n${imports}\n${component}\n`,
    )
  }
  const projectConfig = join(baseDir, 'tsconfig.json')
  await writeFile(
    projectConfig,
    JSON.stringify({
      compilerOptions: {
        strict: true,
        allowJs: true,
        checkJs: false,
        noEmit: true,
        skipLibCheck: true,
        module: 'NodeNext',
        target: 'ES2022',
        types: ['node'],
      },
      files: [entry, ...payloads].map((file) => join(baseDir, file)),
    }),
  )
  return { entry, worker, projectConfig, witness, controls: payloads.slice(1) }
}
