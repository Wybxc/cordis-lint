import assert from 'node:assert/strict'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'

const engineDir = process.env.CORDIS_JELLY_ROOT

test(
  'the ordered Jelly bridge passes a replacement through the exact implicit successor',
  { skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge' },
  async (context) => {
    const baseDir = await mkdtemp(join(tmpdir(), 'cordis-jelly-middleware-flow-'))
    context.after(() => rm(baseDir, { recursive: true, force: true }))
    const file = join(baseDir, 'middleware.mjs')
    const service = "makeService('service', {})"
    const read = "select(Service, { invoke: ['pipeline'] })"
    const write = "select(Service, { activate: ['pipeline'] })"
    const use = 'turn.use(Read)'
    const dispatch = use + ".pipeline('entry', original)"
    const scopeEntry = '(turn) => ' + dispatch
    const scopeSite = 'scope.withScope(' + scopeEntry + ')'
    const rows = [
      ['first', 100, '(job, next) => next(replacement)', 'next(replacement)'],
      ['second', 10, '(job, next) => next()', 'next()'],
      ['last', 0, '(job) => job()', undefined],
    ].map(([orderKey, priority, entry, next]) => {
      const order = "{ key: '" + orderKey + "', priority: " + priority + ' }'
      const lookup = 'ctx.use(Write)'
      const site = lookup + ".pipeline('entry', " + order + ', ' + entry + ')'
      const activation = '(ctx) => ' + site
      return {
        orderKey,
        priority,
        entry,
        next,
        order,
        lookup,
        site,
        activation,
        component: 'define({}, ' + activation + ')',
      }
    })
    const source = [
      'const makeService = () => ({})',
      'const select = () => ({})',
      'const define = () => ({})',
      'const Service = ' + service,
      'const Read = ' + read,
      'const Write = ' + write,
      'function original() {}',
      'function replacement() {}',
      ...rows.map(({ component }) => component),
      'export const route = (scope) => ' + scopeSite,
    ].join('\n')
    await writeFile(file, source)
    function span(text, within = source, base = 0) {
      const start = within.indexOf(text)
      assert.ok(start >= 0 && start === within.lastIndexOf(text), text)
      return { file, start: base + start, end: base + start + text.length }
    }
    const flow = {
      site: span(dispatch),
      use: span(use),
      scopeSite: span(scopeSite),
      scopeEntry: span(scopeEntry),
      service: span(service),
      projection: span(read),
      member: 'pipeline',
      selector: span("'entry'", dispatch, span(dispatch).start),
      key: 'entry',
      registrations: rows.map(
        ({ orderKey, priority, entry, next, order, lookup, site, activation, component }) => {
          const operand = (text) => span(text, site, span(site).start)
          return {
            site: span(site),
            use: operand(lookup),
            component: span(component),
            activation: span(activation),
            entry: span(entry),
            projection: span(write),
            selector: operand("'entry'"),
            order: span(order),
            orderKey,
            priority,
            ...(next && { next: { site: span(next), explicitInput: orderKey === 'first' } }),
          }
        },
      ),
    }
    async function run(middlewareFlow) {
      const queries = [flow.site, span('next(replacement)'), span('next()'), span('job()')]
      return analyzeJelly({
        engineDir,
        baseDir,
        entries: [file],
        middlewareFlows: [middlewareFlow],
        queries,
      })
    }
    const report = await run(flow)
    assert.equal(report.diagnostics.incomplete, false)
    assert.equal(report.middlewareDeliveries[0].status, 'flowed')
    assert.deepEqual(
      report.augmented.map(({ targets }) => targets.map(({ start }) => start)),
      [
        [flow.registrations[0].entry.start],
        [flow.registrations[1].entry.start],
        [flow.registrations[2].entry.start],
        [span('function replacement() {}').start],
      ],
    )
    const [first, ...rest] = flow.registrations
    const mistakenRepeat = await run({
      ...flow,
      registrations: [{ ...first, next: { ...first.next, explicitInput: false } }, ...rest],
    })
    assert.equal(mistakenRepeat.middlewareDeliveries[0].registrations[0].nextStatus, 'open')
    assert.deepEqual(
      mistakenRepeat.augmented.slice(1).map(({ targets }) => targets),
      [[], [], []],
    )
  },
)
