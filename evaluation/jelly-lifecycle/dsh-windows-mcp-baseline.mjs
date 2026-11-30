import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { basename, join, relative } from 'node:path'
import { parseArgs } from 'node:util'
import ts from 'typescript'
import {
  analyzeProject,
  inspectJellyProject,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import {
  jellySourceSpan,
  jellySpanKey,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-coverage.js'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'
import { makeReport } from '../../packages/eslint-plugin-cordis/lib/cli/output.js'

const published = {
  'package.json': '81b308338a3406da72cb76400c42f1a0841c93991019cc57ed31b37d87a61b6f',
  'lib/client.js': 'd3755ab60c5e25d9d66202244370852527dab3c15de86cc2e77d647a19397b86',
  'lib/dependency.js': '73d9640e54981a1ed4a2a4d7b44a68d12ff62555b6f162ab225a1f146148e673',
  'lib/desktop-probe.js': 'c348693ab3b30e8f0262d3294041ca565e8a5b6dc6d5ab4447dc8b291500b85f',
  'lib/index.js': 'af6c11d10e20b576815db67abbc3ac09c8913203ebac282290682f05588f17c4',
  'lib/installs.js': '22503d7f944a8b3fd12de8695034ea096dd3a5c4aa621df079242e00f199d571',
  'lib/mirrors.js': 'ba21e40e26292734d9f8924593145240463dd66849f2bc48b78fef424dbb324f',
  'lib/processes.js': '33605bc1cebe05666de4bcda447e3bfd203a5422fa177104f0e22570905c51b0',
  'lib/pypi.js': '43de574a579669410409f375697254ae3d77c495631397d45f486fef5ecd92f1',
  'lib/settings.js': '0f7dc6b0ec3ae11a4644c2d3ca97a4aad163dcd8349b2f0be48aeefeb6962fec',
  'lib/updater.js': 'e2fa83d0ae3f5479b87b821c90ddbe1932a31b454f64d174f13365f78bdefacd',
}

// These locators identify exact occurrences in the frozen specimen. They supply
// no call targets, framework rules, or claims about which branches can execute.
const selectedCalls = [
  ['host-injection', 'index.js', 982, 'ctx.inject'],
  ['prepare-install', 'index.js', 1213, 'updater.installVersion'],
  ['request-cancel', 'index.js', 1240, 'updater.cancel'],
  ['prepare-registration', 'index.js', 1410, 'scoped.webServer.register'],
  ['updater-factory', 'index.js', 1432, 'createUpdater'],
  ['route-installation', 'index.js', 1446, 'registerStateRoute'],
  ['start-install', 'updater.js', 369, 'startInstall'],
  ['attempt-error-listener', 'updater.js', 382, 'running.on'],
  ['attempt-close-listener', 'updater.js', 383, 'running.on'],
  ['preflight', 'updater.js', 452, 'preflight'],
  ['mirror-probe', 'updater.js', 468, 'probe'],
  ['mirror-order', 'updater.js', 473, 'mirrorOrder'],
  ['mirror-attempt', 'updater.js', 478, 'installAttempt'],
  ['cancel-child', 'updater.js', 545, 'child.kill'],
  ['spawn-child', 'dependency.js', 257, 'spawn'],
]

function locateCall(source, line, callee) {
  const matches = []
  function visit(node) {
    if (
      ts.isCallExpression(node) &&
      source.getLineAndCharacterOfPosition(node.getStart(source)).line === line - 1 &&
      node.expression.getText(source).replace(/\s+/gu, '') === callee
    ) {
      matches.push(node)
    }
    ts.forEachChild(node, visit)
  }
  visit(source)
  assert.equal(matches.length, 1, basename(source.fileName) + ':' + line)
  return jellySourceSpan(matches[0])
}

async function inspect(packageDir, engineDir) {
  const baseDir = await realpath(await mkdtemp(join(tmpdir(), 'cordis-wmcp-static-')))
  try {
    const files = new Map()
    await mkdir(join(baseDir, 'package', 'lib'), { recursive: true })
    for (const [name, digest] of Object.entries(published)) {
      const data = await readFile(join(packageDir, name))
      assert.equal(createHash('sha256').update(data).digest('hex'), digest, name)
      const file = join(baseDir, 'package', name)
      await writeFile(file, data)
      if (file.endsWith('.js')) {
        files.set(file, ts.createSourceFile(file, data.toString('utf8'), ts.ScriptTarget.Latest, true))
      }
    }

    const projectConfig = join(baseDir, 'tsconfig.json')
    await writeFile(
      projectConfig,
      JSON.stringify({
        compilerOptions: {
          allowJs: true,
          checkJs: false,
          noEmit: true,
          module: 'NodeNext',
          target: 'ES2022',
          types: [],
        },
        include: ['package/lib/**/*.js'],
      }),
    )
    const entry = 'package/lib/index.js'
    const program = { engineDir, baseDir, entry }
    const native = makeReport([analyzeProject(projectConfig, { mode: 'native' })], true, baseDir)
    const effects = makeReport([analyzeProject(projectConfig, { mode: 'effects' })], true, baseDir)
    const candidates = await inspectJellyProject(projectConfig, program)
    const queries = new Map(
      selectedCalls.map(([label, basename, line, callee]) => {
        const source = files.get(join(baseDir, 'package', 'lib', basename))
        const site = locateCall(source, line, callee)
        return [jellySpanKey(site), { label, site }]
      }),
    )
    const raw = await analyzeJelly({
      engineDir,
      baseDir,
      projectConfig,
      entries: [entry],
      queries: [...queries.values()].map(({ site }) => site),
    })
    const location = ({ file, start, end, sha256 }) => {
      const source = files.get(file)
      assert.ok(source, file)
      const point = source.getLineAndCharacterOfPosition(start)
      return {
        file: relative(baseDir, file),
        line: point.line + 1,
        column: point.character + 1,
        start,
        end,
        sha256,
      }
    }
    return {
      input: { package: 'dsh-windows-mcp@0.2.11', node: process.versions.node, files: published },
      native,
      effects,
      framework: {
        calls: candidates.model.calls.length,
        unresolved: candidates.model.unresolved.length,
        coverage: candidates.coverage,
        nativeCancellation: candidates.nativeCancellation,
      },
      rawJelly: {
        pin: raw.engine,
        diagnostics: raw.diagnostics,
        probes: raw.raw.map(({ site, targets, ...entry }) => ({
          label: queries.get(jellySpanKey(site)).label,
          site: location(site),
          ...entry,
          targets: targets.map(location),
        })),
      },
    }
  } finally {
    await rm(baseDir, { recursive: true, force: true })
  }
}

const { values } = parseArgs({ options: { package: { type: 'string' }, jelly: { type: 'string' } } })
if (!values.package || !values.jelly) {
  throw new Error('Pass --package <installed dsh-windows-mcp package> and --jelly <pinned root>.')
}
console.log(JSON.stringify(await inspect(values.package, values.jelly), null, 2))
