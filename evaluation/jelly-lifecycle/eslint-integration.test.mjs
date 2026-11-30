import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { copyFile, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { realpathSync } from 'node:fs'
import { join, relative, resolve } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import parser from '@typescript-eslint/parser'
import { ESLint } from 'eslint'
import { renderDiagnostic } from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import { createJellyEffectsConfig } from '../../packages/eslint-plugin-cordis/lib/eslint/index.js'

const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const engineDir = process.env.CORDIS_JELLY_ROOT && resolve(root, process.env.CORDIS_JELLY_ROOT)
const pinned = { skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly ESLint tests' }
const notebook = 'examples/lifecycle-effects'
const project = join(root, notebook, 'tsconfig.json')
const application = join(notebook, 'app.ts')
const entry = join(notebook, 'main.ts')
const unrelated = 'evaluation/jelly-lifecycle/provider-entry.mjs'
const guardedRule = 'cordis-jelly/effects'

function runCli(entrypoint, flags = [], projectPath = project) {
  const result = spawnSync(
    process.execPath,
    [
      'packages/eslint-plugin-cordis/bin/cordis-lint.mjs',
      'check',
      '--effects',
      '--strict',
      '--format',
      'json',
      '--jelly',
      engineDir,
      '--project',
      projectPath,
      '--base-dir',
      root,
      '--entry',
      entrypoint,
      ...flags,
    ],
    { cwd: root, encoding: 'utf8' },
  )
  if (result.error) throw result.error
  assert.equal(result.status, 1, result.stderr)
  return JSON.parse(result.stdout)
}

async function guarded(options = {}, eslintOptions = {}) {
  const config = await createJellyEffectsConfig({
    project,
    parser,
    engineDir,
    baseDir: root,
    entry,
    files: [notebook + '/*.ts'],
    ...options,
  })
  return new ESLint({
    cwd: root,
    overrideConfigFile: true,
    overrideConfig: [config],
    ...eslintOptions,
  })
}

function messages(result, code) {
  return result.messages.filter(
    ({ ruleId, message }) => ruleId === guardedRule && message.startsWith(code + ' '),
  )
}

test('pinned Jelly ESLint and CLI audit the same Notebook resource paths', pinned, async () => {
  const complete = runCli(entry)
  const [protectedHandoff] = complete.obligations.filter(
    ({ check }) => check === 'native-resource-handoff',
  )
  assert.equal(protectedHandoff.verdict, 'verified')
  assert.deepEqual(protectedHandoff.jellyCoverage, { verdict: 'covered' })

  const healthy = await guarded()
  const [app, main] = await healthy.lintFiles([application, entry])
  assert.equal(app.filePath, join(root, application))
  assert.equal(main.filePath, join(root, entry))
  assert.deepEqual(messages(app, 'CL6018'), [])
  assert.deepEqual(messages(app, 'CL6019'), [])
  assert.deepEqual(messages(main, 'CL6019'), [])
  assert.ok(messages(app, 'CL6020').length, 'Strict lint reports uncovered obligations.')

  const incomplete = runCli(unrelated)
  const [openHandoff] = incomplete.obligations.filter(
    ({ check }) => check === 'native-resource-handoff',
  )
  assert.equal(openHandoff.verdict, 'unknown')
  assert.deepEqual(openHandoff.jellyCoverage, { verdict: 'unknown', missing: 'startup-task' })
  const [issue] = incomplete.diagnostics.filter(({ code }) => code === 'CL6018')
  assert.equal(issue.file, application)
  const lint = await guarded({ entry: unrelated })
  const [inspected] = await lint.lintFiles([application])
  const observed = messages(inspected, 'CL6018')
  assert.equal(observed.length, 1)
  assert.deepEqual(
    observed.map(({ message, line, column, endLine, endColumn, severity }) => ({
      message,
      line,
      column,
      endLine,
      endColumn,
      severity,
    })),
    [
      {
        message: renderDiagnostic({ ...issue, stableCode: issue.code }),
        line: issue.line,
        column: issue.column,
        endLine: issue.endLine,
        endColumn: issue.endColumn,
        severity: 2,
      },
    ],
  )
})

test(
  'pinned Jelly ESLint rejects an editor buffer without hiding its source refusal',
  pinned,
  async () => {
    const parserWithoutFallbackProject = {
      ...parser,
      parseForESLint(text, options) {
        const input = options?.programs ? options : { ...options, project: false }
        return parser.parseForESLint(text, input)
      },
    }
    const eslint = await guarded({ parser: parserWithoutFallbackProject })
    const original = await readFile(join(root, application), 'utf8')
    const anchor = 'const lease = { connection, generation }'
    const changed = original.replace(anchor, 'throw "editor failure"\n          ' + anchor)
    assert.notEqual(changed, original)

    const [result] = await eslint.lintText(changed, { filePath: application })
    assert.equal(messages(result, 'CL6019').length, 1)
    const refusals = messages(result, 'CL6017')
    assert.equal(refusals.length, 1)
    assert.equal(
      refusals[0].line,
      changed.split('\n').findIndex((line) => line.includes('throw "editor failure"')) + 1,
    )
    assert.equal(refusals[0].severity, 2)
  },
)

async function scratchNotebook(context) {
  const directory = await mkdtemp(join(root, 'evaluation/jelly-lifecycle/eslint-snapshot-'))
  context.after(() => rm(directory, { recursive: true, force: true }))
  const scratch = relative(root, directory)
  const project = join(directory, 'tsconfig.json')
  await Promise.all([
    copyFile(join(root, application), join(directory, 'app.ts')),
    copyFile(join(root, entry), join(directory, 'main.ts')),
    writeFile(
      project,
      JSON.stringify({
        extends: join(root, 'tsconfig.base.json'),
        compilerOptions: { noEmit: true },
        files: ['app.ts', 'main.ts'],
      }),
    ),
  ])
  return { directory, scratch, project, app: join(scratch, 'app.ts'), files: [scratch + '/*.ts'] }
}

test(
  'a saved TypeScript entry edit invalidates the pinned Jelly snapshot for an unchanged file',
  pinned,
  async (context) => {
    const { directory, scratch, project, app, files } = await scratchNotebook(context)
    const eslint = await guarded({ project, entry: join(scratch, 'main.ts'), files })
    const [fresh] = await eslint.lintFiles([app])
    assert.deepEqual(messages(fresh, 'CL6018'), [])
    assert.deepEqual(messages(fresh, 'CL6019'), [])

    const savedEntry = join(directory, 'main.ts')
    const before = await readFile(savedEntry, 'utf8')
    await writeFile(savedEntry, before + '\n// The entry changed after the solver finished.\n')
    const [stale] = await eslint.lintFiles([app])
    assert.equal(stale.source, await readFile(join(root, application), 'utf8'))
    assert.equal(messages(stale, 'CL6019').length, 1)
  },
)

test(
  'a saved Jelly-only dependency invalidates old evidence and a refreshed ESLint file cache',
  pinned,
  async (context) => {
    const { directory, scratch, project, app, files } = await scratchNotebook(context)
    // The TS program contains only app.ts and main.ts. Jelly reaches them through this JS entry.
    const savedEntry = join(directory, 'entry.mjs')
    await writeFile(savedEntry, "import './main.ts'\n")
    const options = { project, entry: join(scratch, 'entry.mjs'), files }
    const cache = { cache: true, cacheLocation: join(directory, '.lint-cache') }
    const baseline = await guarded(options, cache)
    const [fresh] = await baseline.lintFiles([app])
    assert.deepEqual(messages(fresh, 'CL6018'), [])
    assert.deepEqual(messages(fresh, 'CL6019'), [])
    assert.ok(messages(fresh, 'CL6020').length)
    assert.match(await readFile(cache.cacheLocation, 'utf8'), /CL6020/)
    const reused = await guarded(options)

    await writeFile(savedEntry, 'export const unrelated = true\n')
    const [stale] = await reused.lintFiles([app])
    assert.equal(messages(stale, 'CL6019').length, 1)

    const refreshed = await guarded(options, cache)
    const [after] = await refreshed.lintFiles([app])
    assert.deepEqual(messages(after, 'CL6019'), [])
    assert.equal(messages(after, 'CL6018').length, 1)
  },
)

test(
  'ESLint and the CLI keep a missing multicast route open at the same source range',
  pinned,
  async () => {
    const selected = 'evaluation/jelly-lifecycle/multicast-entry.mjs'
    const flags = ['--multicast']
    const [covered] = runCli(selected, flags).obligations.filter(
      ({ kind }) => kind === 'multicast-routing',
    )
    assert.equal(covered.verdict, 'verified')
    assert.equal(covered.evidence.conditionalOn, 'runtime-admits-exact-multicast-listeners')
    assert.equal(covered.evidence.coveredSlots, 4)

    const incomplete = runCli(unrelated, flags)
    const [open] = incomplete.obligations.filter(({ kind }) => kind === 'multicast-routing')
    assert.equal(open.verdict, 'unknown')
    const [issue] = incomplete.diagnostics.filter(({ code }) => code === 'CL6022')
    assert.equal(issue.file, application)

    const lint = await guarded({ entry: unrelated, multicast: true })
    const [result] = await lint.lintFiles([application])
    assert.deepEqual(
      messages(result, 'CL6022').map(({ line, column, endLine, endColumn, severity }) => ({
        line,
        column,
        endLine,
        endColumn,
        severity,
      })),
      [
        {
          line: issue.line,
          column: issue.column,
          endLine: issue.endLine,
          endColumn: issue.endColumn,
          severity: 2,
        },
      ],
    )
  },
)

test(
  'an exhausted Jelly budget keeps saved source refusals visible in CLI and ESLint',
  pinned,
  async (context) => {
    const clock = ['--jelly-timeout', '0.001']
    const incomplete = runCli(entry, clock)
    const [handoff] = incomplete.obligations.filter(({ check }) => check === 'native-resource-handoff')
    assert.ok(handoff, JSON.stringify(incomplete.diagnostics))
    assert.equal(handoff.verdict, 'unknown')
    assert.equal(handoff.jellyCoverage.verdict, 'unknown')
    assert.ok(incomplete.diagnostics.some(({ code }) => code === 'CL6023'))

    const { directory, scratch, project, app, files } = await scratchNotebook(context)
    const appFile = join(directory, 'app.ts')
    const original = await readFile(appFile, 'utf8')
    const anchor = 'const lease = { connection, generation }'
    const changed = original.replace(anchor, 'throw "forced rollback failure"\n          ' + anchor)
    assert.notEqual(changed, original)
    await writeFile(appFile, changed)

    const selected = join(scratch, 'main.ts')
    const check = runCli(selected, clock, project)
    const [refusal] = check.diagnostics.filter(({ code }) => code === 'CL6017')
    assert.equal(refusal.file, app)
    assert.equal(refusal.category, 'refusal')
    assert.ok(check.diagnostics.some(({ code }) => code === 'CL6023'))
    assert.ok(
      check.obligations.some(
        ({ check, verdict }) => check === 'native-resource-handoff' && verdict === 'refuted',
      ),
    )

    const cache = { cache: true, cacheLocation: join(directory, '.budget-cache') }
    const lint = await guarded({ project, entry: selected, files, timeoutSeconds: 0.001 }, cache)
    const [inspectedApp, inspectedEntry] = await lint.lintFiles([app, selected])
    const [preserved] = messages(inspectedApp, 'CL6017')
    assert.equal(preserved?.line, refusal.line)
    assert.equal(preserved.column, refusal.column)
    assert.equal(preserved.severity, 2)
    const [budgetIssue] = messages(inspectedEntry, 'CL6023')
    assert.match(budgetIssue?.message, /0\.001/)
    assert.equal(messages(inspectedApp, 'CL6023').length, 1)
    assert.deepEqual(messages(inspectedApp, 'CL6019'), [])
    assert.deepEqual(messages(inspectedEntry, 'CL6019'), [])
    assert.match(await readFile(cache.cacheLocation, 'utf8'), /0\.001/)

    const refreshed = await guarded({ project, entry: selected, files, timeoutSeconds: 0.002 }, cache)
    const [after] = await refreshed.lintFiles([selected])
    const [nextIssue] = messages(after, 'CL6023')
    assert.match(nextIssue?.message, /0\.002/)
  },
)

test(
  'pinned Jelly shares process handoff coverage between strict CLI and typed ESLint',
  pinned,
  async () => {
    const application = 'examples/managed-process/app.ts'
    const project = join(root, 'examples/managed-process/tsconfig.json')
    const options = { project, files: [application], entry: application }
    const builtIn = ({ obligations }) => {
      const matches = obligations.filter(({ evidence }) => evidence.builtInDriver)
      assert.equal(matches.length, 1)
      return matches[0]
    }
    const complete = runCli(application, [], project)
    const { jellyCoverage: covered, ...sourceFact } = builtIn(complete)
    assert.deepEqual(covered, { verdict: 'covered' })
    assert.equal(sourceFact.verdict, 'verified')
    assert.equal(sourceFact.conditionalOn, 'admitted-invocation')
    assert.equal(sourceFact.evidence.builtInDriver.kind, 'node-child-process')
    assert.ok(!complete.diagnostics.some(({ code }) => code === 'CL6025'))

    const prepared = await guarded(options)
    const [healthy] = await prepared.lintFiles([application])
    assert.deepEqual(messages(healthy, 'CL6025'), [])
    const saved = await readFile(join(root, application), 'utf8')
    const [edited] = await prepared.lintText(saved + '\n// unsaved edit\n', { filePath: application })
    assert.equal(messages(edited, 'CL6019').length, 1)
    assert.deepEqual(messages(edited, 'CL6025'), [])

    const incomplete = runCli(unrelated, [], project)
    const { jellyCoverage: withheld, ...independentSourceFact } = builtIn(incomplete)
    assert.deepEqual(independentSourceFact, sourceFact)
    assert.deepEqual(withheld, { verdict: 'unknown', missing: 'factory' })
    const [issue] = incomplete.diagnostics.filter(({ code }) => code === 'CL6025')
    assert.equal(issue.category, 'unknown')
    assert.equal(issue.file, application)
    assert.equal(issue.line, sourceFact.evidence.site.line)
    assert.equal(issue.column, sourceFact.evidence.site.column)

    const fallback = await guarded({ ...options, entry: unrelated })
    const [inspected] = await fallback.lintFiles([application])
    assert.deepEqual(
      messages(inspected, 'CL6025').map(({ message, line, column, severity }) => ({
        message,
        line,
        column,
        severity,
      })),
      [
        {
          message: renderDiagnostic({ ...issue, stableCode: issue.code }),
          line: issue.line,
          column: issue.column,
          severity: 2,
        },
      ],
    )
  },
)
