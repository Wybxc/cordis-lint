import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { basename, dirname, join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'

const engineDir = process.env.CORDIS_JELLY_ROOT
const plugin = new URL('../../packages/eslint-plugin-cordis/', import.meta.url)

test(
  'pinned Jelly receives only the exact declared projection for the closed invocation owner',
  { skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge' },
  (context) => {
    const source = fileURLToPath(new URL('test/framework-authority.fixture.ts', plugin))
    const code = readFileSync(source, 'utf8')
    const sha256 = createHash('sha256').update(code).digest('hex')
    const directory = mkdtempSync(join(tmpdir(), 'cordis-jelly-authority-'))
    context.after(() => rmSync(directory, { force: true, recursive: true }))
    const config = join(directory, 'tsconfig.json')
    writeFileSync(
      config,
      JSON.stringify({
        compilerOptions: { target: 'ES2022', module: 'NodeNext', strict: true, skipLibCheck: true },
        files: [source],
      }),
    )
    const cli = fileURLToPath(new URL('bin/cordis-lint.mjs', plugin))
    const report = JSON.parse(
      execFileSync(
        process.execPath,
        [
          cli,
          'candidates',
          '--jelly',
          engineDir,
          '--project',
          config,
          '--base-dir',
          dirname(source),
          '--entry',
          basename(source),
          '--format',
          'json',
        ],
        { encoding: 'utf8', timeout: 60_000, maxBuffer: 4 * 1024 * 1024 },
      ),
    )

    const text = ({ start, end }) => code.slice(start, end)
    const denied = 'scope.use(Other).access()'
    const allowed = 'scope.use(Alias).access()'
    const providerCalls = report.engine.modeledCalls.filter(({ kind }) => kind === 'provider-operation')
    assert.equal(report.engine.diagnostics.incomplete, false)
    assert.deepEqual(
      providerCalls.filter(({ site }) => text(site) === allowed).map(({ site }) => site.sha256),
      [sha256],
    )
    assert.ok(!providerCalls.some(({ site }) => text(site) === denied))
    assert.ok(
      report.model.unresolved.some(
        ({ site, reason }) => text(site) === denied && reason === 'open-authority',
      ),
    )
  },
)
