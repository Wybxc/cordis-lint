import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import test from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeEffectsSource, classifyLifecycleObligation } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const declarations = `
import { callback, defineComponent, defineService, operation } from 'cordis-safe'
const Search = defineService('search', { read: operation<() => Promise<string>>() })
const Routes = defineService('routes', { go: callback<[], string, string>() })
`

function fixture(context, body) {
  const directory = mkdtempSync(
    join(fileURLToPath(new URL('.', import.meta.url)), '.cordis-test-publication-'),
  )
  context.after(() => rmSync(directory, { recursive: true, force: true }))
  const source = declarations + body
  const file = join(directory, 'main.ts')
  writeFileSync(file, source)
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
    types: ['node'],
  })
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map((item) => item.messageText),
    [],
  )
  return {
    report: analyzeEffectsSource(program, program.getSourceFile(file)),
    lines: source.split('\n'),
  }
}

test('publication work belongs to the admitted invocation even if the return value is ignored', (context) => {
  const { report, lines } = fixture(
    context,
    `
defineComponent({ name: 'owner', requires: [Routes, Search] }, ctx => {
  const routes = ctx.use(Routes)
  routes.go(async (_request, scope) => {
    void scope.withPublication(Search, async operations => operations.read())
    return 'accepted'
  })
})
`,
  )
  const ownership = report.obligations.filter(({ check }) => check === 'async-work-ownership')
  assert.equal(ownership.length, 1)
  const [obligation] = ownership
  assert.equal(obligation.verdict, 'verified')
  assert.equal(obligation.phase, 'handler')
  assert.equal(obligation.conditionalOn, 'admitted-invocation')
  assert.equal(obligation.evidence.kind, 'async-work-ownership')
  assert.equal(obligation.evidence.ownership, 'framework-publication')
  assert.equal(obligation.evidence.admission, 'conditional-on-success')
  assert.match(lines[obligation.evidence.site.line - 1], /scope\.withPublication\(Search/)
  assert.equal(classifyLifecycleObligation(obligation).claim, 'admitted-framework-work-at-site')
  assert.equal(
    report.obligations.filter(
      ({ phase, check }) => phase === 'publication-scope' && check === 'scope-lifetime',
    ).length,
    1,
  )
})

test('immutable publication operations retain their phase through helper arguments and own fields', (context) => {
  const { report, lines } = fixture(
    context,
    `
let escaped: unknown
defineComponent({ name: 'owner', requires: [Routes, Search] }, ctx => {
  ctx.use(Routes).go((_request, scope) => {
    const { withPublication: open } = scope
    const owned = { open }
    const call = (lease: typeof open) => lease(Search, async operations => {
      escaped = operations
      return operations.read()
    })
    return call(owned.open)
  })
})
`,
  )
  const ownership = report.obligations.find(({ check }) => check === 'async-work-ownership')
  assert.equal(ownership.verdict, 'verified')
  assert.equal(ownership.evidence.ownership, 'framework-publication')
  assert.match(lines[ownership.line - 1], /return call\(owned\.open\)/)
  assert.match(lines[ownership.evidence.site.line - 1], /lease\(Search/)
  assert.equal(ownership.evidence.helpers.length, 1)
  assert.ok(
    report.obligations.some(
      ({ phase, check, verdict }) =>
        phase === 'publication-scope' && check === 'scope-lifetime' && verdict === 'refuted',
    ),
  )
  assert.ok(report.diagnostics.some(({ stableCode }) => stableCode === 'CL6002'))
})

test('a structurally typed or replaced publication method cannot certify ownership', (context) => {
  const { report } = fixture(
    context,
    `
defineComponent({ name: 'owner', requires: [Routes, Search] }, ctx => {
  const routes = ctx.use(Routes)
  routes.go((_request, scope) => {
    const substitute = { withPublication: scope.withPublication } as typeof scope
    substitute.withPublication = async () => { throw new Error('external') }
    return substitute.withPublication(Search, operations => operations.read())
  })
  routes.go((_request, scope) => {
    let open = scope.withPublication
    open = async () => { throw new Error('external') }
    return open(Search, operations => operations.read())
  })
})
`,
  )
  const facts = report.obligations.filter(({ check }) => check === 'async-work-ownership')
  assert.ok(facts.some(({ verdict }) => verdict === 'unknown'))
  assert.ok(facts.every(({ verdict }) => verdict === 'unknown'))
  assert.ok(report.obligations.every(({ phase }) => phase !== 'publication-scope'))
})
