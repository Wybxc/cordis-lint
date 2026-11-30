import assert from 'node:assert/strict'
import { mkdtemp, realpath, rm } from 'node:fs/promises'
import { isAbsolute, join, relative, sep } from 'node:path'
import { fileURLToPath } from 'node:url'
import { parseArgs } from 'node:util'
import {
  analyzeProject,
  inspectJellyProject,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'
import { stagePrimeMemoryWorkerSource } from './prime-memory-worker-source.mjs'

const omittedNativePackages = ['sqlite-vec', '@node-rs/jieba']
const repository = await realpath(fileURLToPath(new URL('../../', import.meta.url)))

function relocate(base, data) {
  return JSON.parse(
    JSON.stringify(data, (_, value) =>
      typeof value === 'string' && isAbsolute(value) && value.startsWith(base + sep)
        ? relative(base, value)
        : value,
    ),
  )
}

/** Compare ordinary source checking and raw Jelly with the lexical Worker binding. */
export async function comparePrimeMemoryWorker(engineDir, { packageDir, controls = false } = {}) {
  const stage = await mkdtemp(join(repository, 'evaluation/jelly-lifecycle/.cordis-test-prime-worker-'))
  const baseDir = repository
  try {
    const staged = await stagePrimeMemoryWorkerSource(packageDir, stage, { controls })
    const { entry, worker, projectConfig, witness } = staged
    const baseline = analyzeProject(projectConfig, { mode: 'effects' })
    const host = join(stage, entry)
    const rawQueries = witness.sites
      .filter(({ label }) => label !== 'parent-port-and-worker-data')
      .map(({ file, start, end, sha256 }) => ({
        file: join(stage, 'package', file),
        start,
        end,
        sha256,
      }))
    const raw = await analyzeJelly({
      engineDir,
      baseDir,
      projectConfig,
      entries: [host],
      observeInputs: true,
      queries: rawQueries,
    })
    const configured = await inspectJellyProject(projectConfig, {
      engineDir,
      baseDir,
      entry: host,
      workers: true,
    })
    const { workerPayloads } = configured
    assert.ok(workerPayloads?.length, 'Expected the supported authored Worker binding.')
    function payload(file) {
      const match = workerPayloads.filter(
        ({ entry }) => entry.status === 'bound' && entry.file === join(stage, file),
      )
      assert.equal(match.length, 1, file)
      return match[0]
    }
    const published = payload(worker)
    assert.equal(
      published.entry.sha256,
      witness.files.find(({ file }) => 'package/' + file === worker).sha256,
    )
    assert.equal(published.launch, 'covered')
    assert.equal(published.readOnly.verdict, 'unknown')
    assert.equal(published.verdict, 'unknown')
    assert.ok(
      published.graph?.inputs.some(
        ({ canonical, sha256 }) =>
          canonical === published.entry.file && sha256 === published.entry.sha256,
      ),
      'Jelly must parse the exact archived Worker',
    )
    assert.ok(
      published.graph.loads.some(
        ({ specifier, kind }) => specifier === 'node:worker_threads' && kind === 'builtin',
      ),
      'Jelly must observe the Worker message port builtin load',
    )
    assert.ok(
      published.graph.loads.some(
        ({ specifier, kind, file }) =>
          specifier === './sqlite.js' &&
          kind === 'resolved' &&
          file === join(stage, 'package/dist/store/sqlite.js'),
      ),
      'Jelly must observe the archived SQLite implementation load',
    )
    if (controls) {
      const reader = payload('controls/read-only.js')
      const writer = payload('controls/durable-write.js')
      const opaque = payload('controls/opaque-import.js')
      assert.equal(reader.readOnly.verdict, 'verified')
      assert.equal(reader.verdict, 'verified')
      assert.equal(writer.readOnly.verdict, 'refuted')
      assert.equal(writer.verdict, 'unknown')
      assert.equal(writer.readOnly.witness.kind, 'filesystem-write')
      assert.equal(opaque.readOnly.verdict, 'unknown')
      assert.equal(opaque.verdict, 'unknown')
    }
    return relocate(stage, {
      input: {
        entry,
        publishedWorker: worker,
        node: process.versions.node,
        witness,
        controls: staged.controls,
        omittedNativePackages,
      },
      sourceOnly: { verdict: baseline.verdict, coverage: baseline.coverage },
      rawJelly: {
        pin: raw.engine,
        diagnostics: raw.diagnostics,
        parsedPublishedWorker: raw.inputs?.some(({ canonical }) => canonical === join(stage, worker)),
        probes: raw.raw,
      },
      framework: {
        diagnostics: configured.engine.diagnostics,
        launchCoverage: configured.builtInResources,
        workerPayloads,
      },
    })
  } finally {
    await rm(stage, { recursive: true, force: true })
  }
}

if (
  process.argv[1] &&
  (await realpath(process.argv[1]).catch(() => undefined)) === fileURLToPath(import.meta.url)
) {
  const { values } = parseArgs({
    options: { package: { type: 'string' }, jelly: { type: 'string' }, controls: { type: 'boolean' } },
  })
  if (!values.jelly) throw new TypeError('Pass --jelly <pinned Jelly checkout>.')
  console.log(
    JSON.stringify(
      await comparePrimeMemoryWorker(values.jelly, {
        packageDir: values.package,
        controls: values.controls,
      }),
      null,
      2,
    ),
  )
}
