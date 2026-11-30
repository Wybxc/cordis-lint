import assert from 'node:assert/strict'
import { realpathSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { auditJellyCoverageFacts } from '../lib/analyzer/jelly-coverage.js'
import { inspectMulticastCoverage, refineMulticasts } from '../lib/analyzer/jelly-multicast-coverage.js'
import { parseProject } from '../lib/analyzer/project.js'

const root = realpathSync(
  fileURLToPath(new URL('../../../examples/lifecycle-effects/', import.meta.url)),
)
const app = join(root, 'app.ts')

function inspect(edit) {
  const parsed = parseProject(join(root, 'tsconfig.json'))
  const host = ts.createCompilerHost(parsed.options)
  if (edit) {
    const read = host.readFile.bind(host)
    host.readFile = (path) => {
      const bytes = read(path)
      return path === app && bytes !== undefined ? edit(bytes) : bytes
    }
  }
  return inspectMulticastCoverage(
    ts.createProgram({ rootNames: parsed.fileNames, options: parsed.options, host }),
  )
}

test('authored multicast demands bind two registered listeners to one provider call', () => {
  const { flows, demands, multicasts } = inspect()
  assert.equal(flows.length, 1)
  assert.equal(flows[0].member, 'created')
  assert.equal(flows[0].provider.member, 'insert')
  assert.equal(flows[0].registrations.length, 2)
  assert.notDeepEqual(flows[0].service, flows[0].definition)
  assert.equal(demands.filter(({ relation }) => relation === 'multicast-registration').length, 2)
  assert.equal(demands.filter(({ relation }) => relation === 'multicast-dispatch').length, 2)
  assert.deepEqual(
    refineMulticasts(multicasts, auditJellyCoverageFacts(demands, demands)).map(
      ({ verdict }) => verdict,
    ),
    ['verified'],
  )
  const passive = demands.filter(({ relation }) => relation === 'multicast-registration')
  assert.equal(
    refineMulticasts(multicasts, auditJellyCoverageFacts(demands, passive))[0].verdict,
    'unknown',
  )

  const swapped = demands.map((demand, index) =>
    index === 1 ? { ...demand, evidence: demands[3].evidence } : demand,
  )
  const audit = auditJellyCoverageFacts(swapped, swapped)
  assert.equal(audit.status, 'covered')
  assert.equal(refineMulticasts(multicasts, audit)[0].verdict, 'unknown')
  const [source] = multicasts
  const truncated = { ...source, demands: source.demands.slice(0, 2) }
  assert.equal(
    refineMulticasts([truncated], auditJellyCoverageFacts(truncated.demands, truncated.demands))[0]
      .missing,
    'source',
  )
})

test('a same-spelled local self does not identify an admitted multicast', () => {
  const fake = inspect((bytes) =>
    bytes.replace(
      'await scope.self(Notes).created(note)',
      'const counterfeit = { self: (_: typeof Notes) => ({ created: (_: Note) => {} }) }\n          await counterfeit.self(Notes).created(note)',
    ),
  )
  assert.deepEqual(fake.flows, [])
})
