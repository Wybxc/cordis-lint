import assert from 'node:assert/strict'
import { createLifecycleRuntime } from 'cordis-safe'
import {
  Exporter,
  Http,
  releaseOld,
  Realm,
  Router,
  SQLite,
  Store,
} from '../../verification/conformance/fixtures/provider-source-http.ts'

const placement = { realm: Realm }
const runtime = createLifecycleRuntime({
  roots: [Router, SQLite, Store, Exporter].map((component) => ({ ...placement, component })),
  traceLifecycle: true,
})
let storageClosed = false
const handles = [
  runtime.install(Router, undefined, placement),
  runtime.install(
    SQLite,
    { filename: ':memory:', label: 'Jelly study', closed: () => (storageClosed = true) },
    placement,
  ),
  runtime.install(Store, undefined, placement),
  runtime.install(Exporter, undefined, placement),
]
try {
  await runtime.settle()
  releaseOld.resolve()
  for (const hold of [false, true]) {
    const response = await runtime.bind(Http, placement).get('/report', hold)
    assert.deepEqual(response, { kind: 'value', value: 'Jelly study / Jelly study' })
    assert.equal(storageClosed, false)
  }
} finally {
  for (const handle of handles.reverse()) await runtime.dispose(handle)
}
assert.equal(storageClosed, true)
process.stdout.write(JSON.stringify(runtime.takeLifecycleTrace()) + '\n')
