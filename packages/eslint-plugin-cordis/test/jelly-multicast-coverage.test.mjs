import assert from 'node:assert/strict'
import { realpathSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { auditJellyCoverageFacts } from '../lib/analyzer/jelly-coverage.js'
import { inspectMulticastCoverage, refineMulticasts } from '../lib/analyzer/jelly-multicast-coverage.js'
import { parseProject } from '../lib/analyzer/project.js'

const examples = realpathSync(fileURLToPath(new URL('../../../examples/', import.meta.url)))

function inspect(edit, { example = 'lifecycle-effects', entry, edited = 'app.ts' } = {}) {
  const root = join(examples, example)
  const parsed = parseProject(join(root, 'tsconfig.json'))
  const host = ts.createCompilerHost(parsed.options)
  if (edit) {
    const read = host.readFile.bind(host)
    host.readFile = (path) => {
      const bytes = read(path)
      return path === join(root, edited) && bytes !== undefined ? edit(bytes) : bytes
    }
  }
  return inspectMulticastCoverage(
    ts.createProgram({ rootNames: parsed.fileNames, options: parsed.options, host }),
    entry && join(root, entry),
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

const agent = { example: 'agent-harness', entry: 'app.ts' }

test('projected multicast binds distinct grants, the child scope and an imported helper call', () => {
  const { flows, demands, multicasts } = inspect(undefined, agent)
  assert.equal(flows.length, 1)
  const [{ publisher, registrations }] = flows
  assert.equal(registrations.length, 1)
  const [observer] = registrations
  assert.equal(publisher.root.member, 'run')
  assert.equal(publisher.scopes.length, 1)
  assert.notDeepEqual(publisher.projection, observer.projection)
  assert.equal(publisher.port.call.file, publisher.context.file)
  assert.equal(publisher.port.methodCall.file, publisher.port.helper.file)
  assert.notEqual(publisher.context.file, publisher.port.helper.file)
  assert.equal(demands.length, 2)
  for (const demand of demands) {
    assert.ok(demand.callers.includes(publisher.projection))
    assert.ok(demand.callers.includes(observer.projection))
    assert.ok(demand.callers.includes(publisher.scopes[0].entry))
    assert.ok(demand.callers.includes(publisher.port.methodCall))
  }

  const detached = demands.map((demand) => ({
    ...demand,
    callers: demand.callers.filter((span) => span !== publisher.port.methodCall),
  }))
  const missingPort = auditJellyCoverageFacts(detached, detached)
  assert.equal(missingPort.status, 'covered')
  assert.equal(refineMulticasts(multicasts, missingPort)[0].verdict, 'unknown')

  const withAuthority = inspect(undefined, { ...agent, entry: 'authority.ts' })
  assert.equal(withAuthority.flows.length, 1)
  assert.equal(withAuthority.flows[0].registrations.length, 2)
  assert.ok(
    withAuthority.flows[0].registrations.some(({ site }) => site.file.endsWith('/authority.ts')),
  )
})

test('similar but undeclared permission and an escaped helper port stay unknown', () => {
  const wrongPhase = inspect(
    (bytes) =>
      bytes.replace('turn.use(SessionPublish).completed', 'turn.use(SessionSubscribe).completed'),
    agent,
  )
  assert.equal(wrongPhase.flows.length, 0)
  assert.equal(wrongPhase.multicasts.length, 1)
  assert.ok('reason' in wrongPhase.multicasts[0])

  const sameMask = inspect(
    (bytes) =>
      bytes
        .replace(
          'const SessionPublish = select(Tools,',
          "const Counterfeit = select(Tools, { invoke: ['completed'] })\nconst SessionPublish = select(Tools,",
        )
        .replace('turn.use(SessionPublish).completed', 'turn.use(Counterfeit).completed'),
    agent,
  )
  assert.equal(sameMask.flows.length, 0)
  assert.equal(sameMask.multicasts.length, 1)

  const delegated = inspect(
    (bytes) =>
      bytes.replace(
        'await port.complete(record)',
        'const complete = port.complete\n  await complete(record)',
      ),
    { ...agent, edited: 'domain.ts' },
  )
  assert.equal(delegated.flows.length, 0)
  assert.equal(delegated.multicasts.length, 1)
  assert.ok('reason' in delegated.multicasts[0])
})
