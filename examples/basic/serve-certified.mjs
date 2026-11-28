import { readFileSync, realpathSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { createRuntime, createScopedRuntime, definePlan, defineScopedPlan } from 'cordis-safe'
import { createRouteServer } from '../http-server/http-host.mjs'

function startSite(runtime, providerName, extensionName) {
  const provider = runtime.install(providerName)
  const extension = runtime.install(extensionName)
  runtime.settle()
  const server = createRouteServer((path) => runtime.read('routes', path))
  return { runtime, server, provider, extension }
}

export function createCertifiedSite(declaration) {
  return startSite(createRuntime(definePlan(declaration)), 'web', 'extension')
}

export function createCertifiedScopedSite(declaration) {
  return startSite(createScopedRuntime(defineScopedPlan(declaration)), 'primary', 'client')
}

function main() {
  const path = process.argv[2]
  const port = Number(process.argv[3] ?? '4173')
  if (!path) throw new Error('Pass the compiled JSON plan path as the first argument.')
  if (!Number.isSafeInteger(port) || port < 0 || port > 65_535) {
    throw new RangeError('The port must be an integer between 0 and 65535.')
  }
  const declaration = JSON.parse(readFileSync(path, 'utf8'))
  const { runtime, server, provider, extension } = Object.hasOwn(declaration, 'roots')
    ? createCertifiedScopedSite(declaration)
    : createCertifiedSite(declaration)
  server.listen(port, '127.0.0.1', () => {
    console.log(`Certified site at http://127.0.0.1:${server.address().port}`)
  })
  let closing = false
  function close() {
    if (closing) return
    closing = true
    runtime.dispose(extension)
    runtime.dispose(provider)
    runtime.settle()
    server.close()
  }
  process.once('SIGINT', close)
  process.once('SIGTERM', close)
}

if (process.argv[1] && realpathSync(process.argv[1]) === fileURLToPath(import.meta.url)) main()
