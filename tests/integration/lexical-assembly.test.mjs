import assert from 'node:assert/strict'
import { test } from 'node:test'
import { runLexicalRankEvidence } from '../../examples/agent-harness/lexical-assembly-evidence.mjs'

test(
  'lexical SQLite providers agree after hot replacement and fresh assembly',
  { timeout: 20_000 },
  async () => {
    const evidence = await runLexicalRankEvidence()
    assert.equal(evidence.nominal.eligible, false)
    assert.equal(evidence.specialized.rankBound, 2)
    assert.deepEqual(evidence.physical.rootManifest, evidence.staticPhysical.rootManifest)
    assert.deepEqual(evidence.dynamic.observations, evidence.staticAssembly.observations)
  },
)
