import { readFileSync } from 'node:fs'
import { createRuntime, definePlan } from '@cordis-lint/runtime'
import { createRouteServer } from './http-host.mjs'

const port = Number(process.argv[2] ?? '4173')
if (!Number.isInteger(port) || port < 0 || port > 65_535) {
  throw new RangeError('The port must be an integer between 0 and 65535.')
}

const input = JSON.parse(readFileSync(new URL('./routes.json', import.meta.url), 'utf8'))
const runtime = createRuntime(definePlan(input))
for (const component of ['web', 'marketplace', 'support']) runtime.install(component)
runtime.settle()

const server = createRouteServer((path) => runtime.read('web.routes', path))
server.listen(port, '127.0.0.1', () => {
  console.log(`Managed routes at http://127.0.0.1:${server.address().port}`)
})
