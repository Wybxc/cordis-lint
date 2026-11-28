import { realpathSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { createRuntime, definePlan } from '@cordis-lint/runtime'
import { Context } from 'cordis'

export const managedRoutesService = 'cordisLintRoutes'

const routesPlan = definePlan({
  components: {
    routes: {
      requires: [],
      provides: ['routes'],
      program: [{ op: 'provide', key: 'routes', initial: { home: '/' } }],
    },
    docs: {
      requires: ['routes'],
      provides: [],
      program: [{ op: 'put', key: 'routes', slot: 'docs', value: '/docs' }],
    },
  },
})

export function attachManagedRoutes(host) {
  const runtime = createRuntime(routesPlan)
  const routes = Object.freeze({ read: (slot) => runtime.read('routes', slot) })
  const fiber = host.use((ctx) => {
    ctx.effect(() => {
      const owned = []

      function disposeRoutes() {
        for (let index = owned.length - 1; index >= 0; index -= 1) runtime.dispose(owned[index])
        runtime.settle()
      }

      try {
        owned.push(runtime.install('routes'))
        owned.push(runtime.install('docs'))
        runtime.settle()
      } catch (error) {
        disposeRoutes()
        throw error
      }
      return disposeRoutes
    }, 'managed routes')
    ctx.provide(managedRoutesService, routes)
  })

  return Object.freeze({ fiber, snapshot: () => runtime.snapshot() })
}

async function main() {
  const host = new Context()
  const existing = host.use((ctx) => {
    ctx.provide('legacyRoute', '/legacy')
  })
  await existing

  const installed = attachManagedRoutes(host)
  try {
    await installed.fiber
    const route = host.get(managedRoutesService).read('docs')
    console.log(JSON.stringify({ event: 'installed', route, legacy: host.get('legacyRoute') }))
  } finally {
    await installed.fiber.dispose()
    console.log(
      JSON.stringify({
        event: 'removed',
        visible: host.get(managedRoutesService) !== undefined,
        managedServices: installed.snapshot().services.length,
        legacy: host.get('legacyRoute'),
      }),
    )
    await existing.dispose()
  }
}

if (process.argv[1] && realpathSync(process.argv[1]) === fileURLToPath(import.meta.url)) await main()
