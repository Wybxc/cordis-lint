import assert from 'node:assert/strict'
import { realpathSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { auditJellyCoverageFacts } from '../lib/analyzer/jelly-coverage.js'
import {
  inspectMiddlewareCoverage,
  refineMiddleware,
} from '../lib/analyzer/jelly-middleware-coverage.js'
import { parseProject } from '../lib/analyzer/project.js'

const root = realpathSync(fileURLToPath(new URL('../../../examples/agent-harness/', import.meta.url)))
const app = join(root, 'app.ts')
const entry = join(root, 'main.ts')
const helper = join(root, 'domain.ts')

function agent(edit) {
  const parsed = parseProject(join(root, 'tsconfig.json'))
  const host = ts.createCompilerHost(parsed.options)
  if (edit) {
    const readFile = host.readFile.bind(host)
    host.readFile = (path) => {
      const bytes = readFile(path)
      return path === edit.file && bytes !== undefined ? bytes.replace(edit.before, edit.after) : bytes
    }
  }
  return ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
    host,
  })
}

function agentMiddleware(program, selectedEntry = app) {
  const result = inspectMiddlewareCoverage(program, selectedEntry)
  assert.equal(result.middleware.length, 1)
  return result
}

test('authored Agent middleware requires the exact registration, dispatch and adjacent continuation roles', () => {
  const program = agent()
  assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
  const { demands, middleware, flows } = agentMiddleware(program)
  assert.deepEqual(agentMiddleware(program, entry).demands, demands)
  assert.equal(flows.length, 1)
  const [flow] = flows
  const source = program.getSourceFile(app).text
  const authored = ({ start, end }) => source.slice(start, end)
  assert.equal(authored(flow.site), "turn.use(PipelineRun).pipeline('tool', job)")
  assert.ok(authored(flow.scopeSite).startsWith('scope.withScope('))
  assert.equal(authored(flow.service).split('\n')[0], "defineService('agent tool environment', {")
  assert.deepEqual(
    flow.registrations.map(({ orderKey, priority, next }) => [orderKey, priority, next?.explicitInput]),
    [
      ['permission', 100, true],
      ['audit', 10, false],
      ['invoke', 0, undefined],
    ],
  )
  assert.deepEqual(
    demands.map(({ relation, evidence }) => [relation, evidence.middleware]),
    [
      ['middleware-registration', { orderKey: 'permission', priority: 100 }],
      ['middleware-registration', { orderKey: 'audit', priority: 10 }],
      ['middleware-registration', { orderKey: 'invoke', priority: 0 }],
      ['middleware-dispatch', { orderKey: 'permission', priority: 100 }],
      ['middleware-next', { orderKey: 'audit', priority: 10, explicitInput: true }],
      ['middleware-next', { orderKey: 'invoke', priority: 0, explicitInput: false }],
    ],
  )
  assert.deepEqual(
    demands.slice(4).map(({ site }) => authored(site)),
    ['next({ ...job, byteLimit: rule.value.byteLimit })', 'next()'],
  )

  const [verified] = refineMiddleware(middleware, auditJellyCoverageFacts(demands, demands))
  assert.equal(verified.verdict, 'verified')
  assert.equal(verified.conditionalOn, 'runtime-selects-exact-middleware-plan')
  assert.deepEqual(verified.assumptions, ['exact-cordis-api', 'runtime-admits-exact-dispatch'])
  for (const absent of demands) {
    const retained = demands.filter((row) => row !== absent)
    const [unknown] = refineMiddleware(middleware, auditJellyCoverageFacts(demands, retained))
    assert.equal(unknown.verdict, 'unknown')
    assert.equal(unknown.missing, absent.relation)
  }
  const impostor = demands.map((row, index) =>
    index === 4
      ? {
          ...row,
          evidence: {
            ...row.evidence,
            middleware: { ...row.evidence.middleware, explicitInput: false },
          },
        }
      : row,
  )
  const [wrongInput] = refineMiddleware(middleware, auditJellyCoverageFacts(demands, impostor))
  assert.equal(wrongInput.verdict, 'unknown')
  assert.equal(wrongInput.missing, 'middleware-next')
})

test('selecting another entry retains its distinct candidate composition or an explicit source gap', () => {
  const program = agent()
  for (const selected of [join(root, 'policy-startup-evidence.ts'), join(root, 'unbound.mjs')]) {
    const { flows, middleware, demands } = inspectMiddlewareCoverage(program, selected)
    assert.deepEqual(flows, [])
    assert.equal(middleware.length, 1)
    assert.equal(demands[0].evidence.kind, 'open')
    const [decision] = refineMiddleware(middleware, auditJellyCoverageFacts(demands, demands))
    assert.equal(decision.verdict, 'unknown')
    assert.equal(decision.missing, 'source')
  }
})

test('duplicate coordinates, escaped helper ports and reused continuations stay outside middleware coverage', () => {
  for (const edit of [
    {
      file: app,
      before: "key: 'audit', priority: 10",
      after: "key: 'permission', priority: 100",
      reason: /duplicate ordering coordinates/,
    },
    {
      file: helper,
      before: 'const decision = port.infer(input.prompt, await port.discover())',
      after:
        'const readPort = () => port\n  const decision = port.infer(input.prompt, await port.discover())',
      reason: /authored child scope/,
    },
    {
      file: app,
      before: 'return await next()',
      after: 'await next()\n        return await next()',
      reason: /affine continuation/,
    },
  ]) {
    const { flows, middleware, demands } = agentMiddleware(agent(edit))
    assert.deepEqual(flows, [])
    assert.equal(demands[0].evidence.kind, 'open')
    assert.match(middleware[0].reason, edit.reason)
  }
})

test('a short-circuit leaves every registration addressable and demands only its possible entered prefix', () => {
  const { flows, demands } = agentMiddleware(
    agent({
      file: app,
      before: 'return next({ ...job, byteLimit: rule.value.byteLimit })',
      after: "return value(denied('short circuit'))",
    }),
  )
  const [flow] = flows
  assert.equal(flow.registrations.length, 3)
  assert.equal(flow.registrations[0].next, undefined)
  assert.ok(flow.registrations[1].next)
  assert.deepEqual(
    demands.map(({ relation }) => relation),
    [
      'middleware-registration',
      'middleware-registration',
      'middleware-registration',
      'middleware-dispatch',
    ],
  )
})
