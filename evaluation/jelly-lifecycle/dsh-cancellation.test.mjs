import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { writeFileSync } from 'node:fs'
import { join, resolve } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import parser from '@typescript-eslint/parser'
import { ESLint } from 'eslint'
import ts from 'typescript'
import cordis from '../../packages/eslint-plugin-cordis/lib/eslint/index.js'
import { inspectJellyProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import { nativeCancellationSlices } from '../../packages/eslint-plugin-cordis/lib/analyzer/native-cancellation.js'
import {
  runPublishedCancellationControls,
  withPublishedCancellationControls,
} from '../../examples/dsh-windows-mcp/fixture/cancellation-fence.mjs'

const engineDir = process.env.CORDIS_JELLY_ROOT && resolve(process.env.CORDIS_JELLY_ROOT)
const cli = fileURLToPath(
  new URL('../../packages/eslint-plugin-cordis/bin/cordis-lint.mjs', import.meta.url),
)
const installer = 'lib/updater.js'
const paths = ['first-iteration', 'next-iteration']
const cases = {
  original: ['unfenced', 'unfenced'],
  loopGuard: ['fenced', 'fenced'],
  unrelatedGuard: ['unresolved', 'unresolved'],
  probeOnly: ['fenced', 'unfenced'],
  opaqueMutation: ['unresolved', 'unresolved'],
}

const options = {
  allowJs: true,
  checkJs: false,
  noEmit: true,
  module: ts.ModuleKind.NodeNext,
  target: ts.ScriptTarget.ES2022,
  types: [],
}

const enabled = { skip: !engineDir && 'Set CORDIS_JELLY_ROOT and install the published fixture.' }

test(
  'native cancellation audit checks the exact phase and both resumptions of the published updater',
  enabled,
  async () => {
    await withPublishedCancellationControls(async (roots) => {
      for (const [name, expected] of Object.entries(cases)) {
        const file = join(roots[name], installer)
        const program = ts.createProgram({ rootNames: [file], options })
        const slices = nativeCancellationSlices(program, program.getSourceFile(file))
        assert.deepEqual(
          slices.map(({ path, status }) => [path, status]),
          paths.map((path, i) => [path, expected[i]]),
          name,
        )
        assert.ok(slices.every((slice) => slice.field === 'phase' && slice.stop.file === file))
      }

      const baseDir = roots.original
      const config = join(baseDir, 'tsconfig.json')
      writeFileSync(
        config,
        JSON.stringify({
          compilerOptions: { ...options, module: 'NodeNext', target: 'ES2022' },
          include: ['lib/**/*.js'],
        }),
      )

      const checked = spawnSync(
        process.execPath,
        [cli, 'check', '--native', '--strict', '--project', config, '--format', 'json'],
        {
          cwd: baseDir,
          encoding: 'utf8',
          timeout: 20_000,
        },
      )
      assert.ifError(checked.error)
      assert.equal(checked.status, 1, checked.stderr)
      const audit = JSON.parse(checked.stdout)
      assert.deepEqual(
        audit.diagnostics.filter(({ code }) => code === 'CL4005').map(({ file, line }) => [file, line]),
        [
          [installer, 468],
          [installer, 478],
        ],
      )
      assert.deepEqual(
        audit.obligations
          .filter(({ kind }) => kind === 'native-cancellation')
          .map(({ verdict, evidence }) => [verdict, evidence.path, evidence.operation.file]),
        paths.map((path) => ['unknown', path, installer]),
      )
      const eslint = new ESLint({
        cwd: baseDir,
        overrideConfigFile: true,
        overrideConfig: [
          {
            ...cordis.configs.native,
            files: ['**/*.js'],
            languageOptions: { parser, parserOptions: { project: config, tsconfigRootDir: baseDir } },
          },
        ],
      })
      const [linted] = await eslint.lintFiles([installer])
      assert.deepEqual(
        linted.messages
          .filter(({ message }) => message.startsWith('CL4005 '))
          .map(({ line, severity }) => [line, severity]),
        [
          [468, 1],
          [478, 1],
        ],
      )

      for (const [entry, candidate] of [
        ['lib/index.js', 'exact'],
        ['lib/pypi.js', 'unknown'],
      ]) {
        const report = await inspectJellyProject(config, { engineDir, baseDir, entry })
        assert.deepEqual(
          report.nativeCancellation.map(({ source, helperCandidate, verdict }) => [
            source.path,
            helperCandidate,
            verdict,
          ]),
          paths.map((path) => [path, candidate, 'unknown']),
        )
        assert.equal(report.coverage.status, 'unknown')
      }
    })
  },
)

test('the same-owner loop guard changes both real subprocess outcomes', enabled, async () => {
  const result = await runPublishedCancellationControls()
  assert.deepEqual(
    Object.fromEntries(
      Object.entries(result).map(([name, { cancelledDuringProbe, cancelledDuringActiveChild }]) => [
        name,
        [!!cancelledDuringProbe.late, !!cancelledDuringActiveChild.retry],
      ]),
    ),
    {
      original: [true, true],
      loopGuard: [false, false],
      unrelatedGuard: [true, true],
      probeOnly: [false, true],
      opaqueMutation: [false, false],
    },
  )
})
