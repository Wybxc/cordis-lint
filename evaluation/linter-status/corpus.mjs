import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { existsSync, readFileSync, realpathSync, writeFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { dirname, isAbsolute, relative, resolve } from 'node:path'
import { performance } from 'node:perf_hooks'
import { fileURLToPath, pathToFileURL } from 'node:url'
import ts from 'typescript'

export const study = dirname(fileURLToPath(import.meta.url))
export const workspace = resolve(study, '../..')
export const cli = 'packages/eslint-plugin-cordis/bin/cordis-lint.mjs'
export const requireHere = createRequire(import.meta.url)
const requirePlugin = createRequire(resolve(workspace, 'packages/eslint-plugin-cordis/package.json'))
assert.equal(
  realpathSync(requireHere.resolve('typescript')),
  realpathSync(requirePlugin.resolve('typescript')),
)
export const analyzer = await import(
  pathToFileURL(requirePlugin.resolve('eslint-plugin-cordis/analyzer')).href
)
export const plugin = (await import(pathToFileURL(requirePlugin.resolve('eslint-plugin-cordis')).href))
  .default

const config = (name) => 'evaluation/linter-status/configs/' + name + '.json'
export const corpus = [
  { name: 'notebook-app', mode: 'effects', project: config('notebook-app') },
  { name: 'notebook-tutorial', mode: 'effects', project: 'examples/notebook-tutorial/tsconfig.json' },
  { name: 'agent-harness', mode: 'effects', project: 'examples/agent-harness/tsconfig.json' },
  { name: 'agent-all', mode: 'effects', project: config('agent-all') },
  { name: 'lifecycle-effects', mode: 'effects', project: 'examples/lifecycle-effects/tsconfig.json' },
  { name: 'async-resources', mode: 'effects', project: config('async-resources') },
  { name: 'hot-reload', mode: 'effects', project: config('hot-reload') },
  { name: 'http-server-source', mode: 'effects', project: config('http-server') },
  { name: 'plugin-system-source', mode: 'effects', project: config('plugin-system') },
  { name: 'basic-plan', mode: 'plan', project: 'examples/basic/tsconfig.json' },
  { name: 'http-server-plan', mode: 'plan', plan: 'examples/http-server/routes.json' },
  { name: 'plugin-system-plan', mode: 'scoped', plan: 'examples/plugin-system/scoped.json' },
  { name: 'native-existing', mode: 'native', project: config('native-existing') },
  { name: 'native-agent', mode: 'native', project: config('native-agent') },
  { name: 'native-controls', mode: 'native', project: null },
  {
    name: 'dsh-cache',
    mode: 'effects',
    project: config('dsh-cache'),
    releaseRoot: 'examples/dsh-free-search-cache/fixture',
  },
  {
    name: 'dsh-settings-adapters',
    mode: 'effects',
    project: config('dsh-settings-adapters'),
    releaseRoot: 'examples/dsh-free-search-settings/fixture',
  },
  {
    name: 'dsh-settings',
    mode: 'effects',
    project: config('dsh-settings'),
    releaseRoot: 'examples/dsh-free-search-settings/fixture',
  },
  {
    name: 'dsh-published-plugin',
    mode: 'native',
    project: config('dsh-published-plugin'),
    releaseRoot: 'examples/dsh-free-search-settings/fixture',
  },
  {
    name: 'dsh-published-config-editor',
    mode: 'native',
    project: config('dsh-published-config-editor'),
    releaseRoot: 'examples/dsh-free-search-settings/fixture',
  },
]

export function relativeFile(file) {
  return relative(workspace, isAbsolute(file) ? file : resolve(workspace, file)).replaceAll('\\', '/')
}

export function timed(run) {
  const start = performance.now()
  const value = run()
  return { value, ms: Number((performance.now() - start).toFixed(3)) }
}

export function git(...args) {
  const command = spawnSync('git', args, { cwd: workspace, encoding: 'utf8' })
  if (command.error) throw command.error
  assert.equal(command.status, 0, command.stderr)
  return command.stdout.trim()
}

export function resolvedCase(item) {
  if (!item.releaseRoot) return item
  const root = resolve(workspace, item.releaseRoot)
  const manifest = JSON.parse(readFileSync(resolve(root, 'package.json'), 'utf8'))
  const versions = Object.fromEntries(
    ['dsh-free-search', '@deepseek-ai/cordis', '@deepseek-ai/dsh-config-editor'].flatMap((name) => {
      if (!manifest.dependencies[name]) return []
      const path = resolve(root, 'node_modules', name, 'package.json')
      return [[name, existsSync(path) ? JSON.parse(readFileSync(path, 'utf8')).version : null]]
    }),
  )
  if (Object.entries(versions).some(([name, version]) => manifest.dependencies[name] !== version)) {
    return {
      ...item,
      omitted: 'Run npm ci in ' + item.releaseRoot + ' to install the locked package releases.',
      versions,
    }
  }
  return { ...item, versions }
}

export function compilerConfig(path) {
  const project = resolve(workspace, path)
  const config = ts.readConfigFile(project, ts.sys.readFile)
  assert.equal(config.error, undefined)
  const parsed = ts.parseJsonConfigFileContent(
    config.config,
    ts.sys,
    dirname(project),
    { noEmit: true },
    project,
  )
  assert.deepEqual(parsed.errors, [])
  assert.equal(parsed.projectReferences?.length ?? 0, 0, 'Corpus projects are measured individually.')
  return parsed
}

export function programFor(parsed, host, oldProgram) {
  return ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    host,
    oldProgram,
  })
}

export function sourceFiles(program) {
  return program
    .getSourceFiles()
    .filter((source) => !source.isDeclarationFile && !program.isSourceFileFromExternalLibrary(source))
}

export function writeJson(path, value) {
  writeFileSync(path, JSON.stringify(value, null, 2) + '\n')
}

export function checkCli(item, format, strict = false) {
  const args = [
    cli,
    'check',
    ...(item.mode !== 'plan' ? ['--' + item.mode] : []),
    ...(item.plan !== undefined ? [item.plan] : ['--project', item.project]),
    ...(strict ? ['--strict'] : []),
    '--format',
    format,
  ]
  return runCli(args.slice(1))
}

export function runCli(flags) {
  const args = [cli, ...flags]
  const elapsed = timed(() =>
    spawnSync(process.execPath, args, {
      cwd: workspace,
      encoding: 'utf8',
      maxBuffer: 16 * 1024 * 1024,
    }),
  )
  const result = elapsed.value
  if (result.error) throw result.error
  assert.ok(result.status === 0 || result.status === 1, result.stderr || result.stdout)
  assert.equal(result.stderr, '')
  return { args, ms: elapsed.ms, exit: result.status, output: JSON.parse(result.stdout) }
}
