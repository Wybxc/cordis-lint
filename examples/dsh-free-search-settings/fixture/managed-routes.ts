import type { IncomingMessage, ServerResponse } from 'node:http'
import type { HostConnectionService } from '@deepseek-ai/dsh-client-connection'
import type { SettingsForms } from '@deepseek-ai/dsh-settings'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  operation,
  type LifecycleOptions,
} from '../../../packages/cordis-safe/lib/index.js'

export const namespace = 'web-search-free'
const prefix = '/api/dsh-free-search-settings/'
export const routes = Object.freeze({ describe: prefix + 'describe', mutate: prefix + 'mutate' })
type Route = (typeof routes)[keyof typeof routes]
type Request = { request: IncomingMessage; response: ServerResponse }
type SettingsAPI = Pick<SettingsForms, 'describe' | 'mutate' | 'writable'>
type ConnectionAPI = Pick<HostConnectionService, 'admit'>

type BridgeFactory = (
  settings: SettingsAPI,
  search: undefined,
  testEngine: undefined,
  credentials: undefined,
  config: () => { provider?: string },
  doctor: undefined,
  connection: () => ConnectionAPI,
) => readonly {
  kind: 'exact'
  path: string
  handler(request: IncomingMessage, response: ServerResponse): Promise<void>
}[]

const Router = defineService('settings bridge exact routes', {
  handle: callback<[path: Route], Request, void>(),
})
const Settings = defineService('DSH profile settings', {
  describe: operation<SettingsAPI['describe']>(),
  mutate: operation<SettingsAPI['mutate']>(),
  writable: operation<() => boolean>(),
})
const Connection = defineService('DSH connection admission', {
  admit: operation<ConnectionAPI['admit']>(),
})

const Ingress = defineComponent({ name: 'settings bridge ingress', exports: [Router] }, (ctx) => {
  ctx.provide(Router)
})
type Ports = { settings: SettingsAPI; connection: ConnectionAPI; onMutation(): void }
const Profile = defineComponent(
  { name: 'profile ports', exports: [Settings, Connection] },
  (ctx, { settings, connection, onMutation }: Ports) => {
    ctx.provide(Settings, {
      describe: (options) => settings.describe(options),
      mutate(...args) {
        onMutation()
        return settings.mutate(...args)
      },
      writable: () => settings.writable,
    })
    ctx.provide(Connection, { admit: (request) => connection.admit(request) })
  },
)

const Editor = defineComponent(
  { name: 'free-search settings editor', requires: [Router, Settings, Connection] },
  (ctx, makeRoutes: BridgeFactory) => {
    for (const path of Object.values(routes)) {
      ctx.use(Router).handle(path, async ({ request, response }, scope) => {
        const settings = scope.use(Settings)
        const connection = scope.use(Connection)
        const handler = makeRoutes(
          {
            describe: settings.describe,
            mutate: settings.mutate,
            get writable() {
              return settings.writable()
            },
          },
          undefined,
          undefined,
          undefined,
          () => {
            const config = settings
              .describe({ redactSecrets: true })
              .find(({ ns }) => ns === namespace)?.value
            if (config && typeof config === 'object' && 'provider' in config) {
              const { provider } = config
              if (typeof provider === 'string') return { provider }
            }
            return {}
          },
          undefined,
          () => connection,
        ).find((route) => route.path === path)?.handler
        if (!handler) throw new Error('Expected the published settings route ' + path)
        await handler(request, response)
      })
    }
  },
)
const Competitor = defineComponent(
  { name: 'competing settings route', requires: [Router] },
  (ctx, onRequest: () => void) => {
    ctx.use(Router).handle(routes.mutate, ({ response }) => {
      onRequest()
      response.writeHead(418).end('competing handler')
    })
  },
)

export async function managedBridge(
  ports: Ports,
  factory: BridgeFactory,
  additionalRoots: LifecycleOptions['roots'] = [],
  { traceChronological = false } = {},
) {
  const runtime = createLifecycleRuntime({
    roots: [Ingress, Profile, Editor, Competitor, ...additionalRoots],
    traceChronological,
  })
  const ingress = runtime.install(Ingress, undefined)
  const profile = runtime.install(Profile, ports)
  const facade = runtime.bind(Router)
  await runtime.settle()
  return {
    runtime,
    async dispatch(path: Route, request: IncomingMessage, response: ServerResponse) {
      const answer = await facade.handle(path, { request, response })
      if (answer.kind !== 'value') {
        response.writeHead(answer.kind === 'conflict' ? 409 : 404).end(answer.kind)
      }
    },
    async mount() {
      const handle = runtime.install(Editor, factory)
      await runtime.settle()
      return () => runtime.dispose(handle)
    },
    async compete(onRequest: () => void) {
      const handle = runtime.install(Competitor, onRequest)
      await runtime.settle()
      return () => runtime.dispose(handle)
    },
    restart: () => runtime.restart(profile),
    inspect: () => runtime.inspect(),
    async close() {
      await runtime.dispose(profile)
      await runtime.dispose(ingress)
    },
  }
}
