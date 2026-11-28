import { defineComponent, defineService, operation } from '../lib/index.js'

const Log = defineService('log', { write: operation<(message: string) => void>() })
const Database = defineService('database', { read: operation<(key: string) => Promise<number>>() })
const Unrelated = defineService('unrelated', { value: operation<() => string>() })
const driver = {
  acquire: async () => new Map<string, number>(),
  release: (lease: Map<string, number>) => lease.clear(),
}

export const Component = defineComponent(
  { name: 'database', exports: [Database], requires: [Log] },
  (ctx) => {
    ctx.start({ acquire: () => 5, release: (lease) => void lease.toFixed() })
    ctx.start(async (startup) => {
      const table = await startup.acquire(driver)
      // @ts-expect-error Startup scope cannot provision an unrelated service.
      startup.provide(Unrelated, { value: () => 'undeclared' })
      // @ts-expect-error Startup scope is not an invocation capability.
      startup.use(Log)
      startup.provide(Database, {
        read: startup.implement(async (scope, key: string) => {
          scope.use(Log).write(key)
          // @ts-expect-error Unrelated service is not captured for provider invocation.
          scope.use(Unrelated)
          return table.get(key) ?? 0
        }),
      })
    })
  },
)
