import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { existsSync } from 'node:fs'
import { appendFile, mkdtemp, readFile, realpath, rm } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'
import ts from 'typescript'
import {
  inspectPrimeMemoryWorkerArchive,
  installedPrimeMemory,
  stagePrimeMemoryWorkerSource,
} from './prime-memory-worker-source.mjs'

const fixtureInstalled = existsSync(join(installedPrimeMemory, 'package.json'))
const absentFixture = !fixtureInstalled && 'Install the pinned Prime Memory fixture first.'

test(
  'stage the authenticated Prime Memory Worker closure without executing it',
  { skip: absentFixture },
  async () => {
    const base = await realpath(await mkdtemp(join(tmpdir(), 'cordis-prime-worker-source-test-')))
    try {
      const { entry, projectConfig, worker, witness, controls } = await stagePrimeMemoryWorkerSource(
        undefined,
        base,
      )
      assert.equal(witness.files.length, 30)
      for (const { file, sha256 } of witness.files) {
        const staged = await readFile(join(base, 'package', file))
        assert.equal(createHash('sha256').update(staged).digest('hex'), sha256)
      }
      assert.deepEqual([...new Set(witness.external.map(({ specifier }) => specifier))].sort(), [
        '@node-rs/jieba',
        '@node-rs/jieba/dict',
        'node:async_hooks',
        'node:crypto',
        'node:fs',
        'node:module',
        'node:path',
        'node:sqlite',
        'node:worker_threads',
        'sqlite-vec',
      ])
      assert.deepEqual(controls, [
        'controls/read-only.js',
        'controls/durable-write.js',
        'controls/opaque-import.js',
      ])
      const config = ts.getParsedCommandLineOfConfigFile(
        projectConfig,
        {},
        {
          ...ts.sys,
          onUnRecoverableConfigFileDiagnostic: ({ messageText }) => assert.fail(String(messageText)),
        },
      )
      const project = ts.createProgram(config.fileNames, config.options)
      assert.ok(project.getSourceFile(join(base, entry)))
      assert.ok(project.getSourceFile(join(base, worker)))
      assert.deepEqual(ts.getPreEmitDiagnostics(project), [])
      await appendFile(join(base, worker), '\n// controlled mutation of the staged copy\n')
      await assert.rejects(inspectPrimeMemoryWorkerArchive(join(base, 'package')), /source closure/)
    } finally {
      await rm(base, { recursive: true, force: true })
    }
  },
)

const jelly = process.env.CORDIS_JELLY_ROOT

test(
  'compare pinned Jelly Worker coverage with the Prime Memory source inventory',
  {
    skip: absentFixture || (!jelly && 'Set CORDIS_JELLY_ROOT to the pinned built engine.'),
    timeout: 120_000,
  },
  async () => {
    const { comparePrimeMemoryWorker } = await import('./prime-memory-worker-compare.mjs')
    const comparison = await comparePrimeMemoryWorker(jelly, { controls: true })
    assert.equal(comparison.rawJelly.parsedPublishedWorker, false)
    assert.equal(comparison.rawJelly.probes.length, 8)
    assert.ok(comparison.rawJelly.probes.every(({ status }) => status === 'unmapped'))
    assert.equal(comparison.framework.workerPayloads.length, 4)
  },
)
