import { configurationInput, createScopedComponentAuthoring, defineRenderService } from 'cordis-safe'

type PageResponse = { readonly status: string }
type Page = { readonly path: string; readonly response: PageResponse }
type DeploymentConfig = {
  readonly banner: string
  readonly primaryPages: readonly Page[]
  readonly standbyPages: readonly Page[]
}

const routes = defineRenderService('routes', {
  register: (path: string, value: PageResponse) => ({ slot: path, value }),
})
const memo = defineRenderService('memo', {
  set: (slot: string, value: string) => ({ slot, value }),
})
const site = createScopedComponentAuthoring({ routes, memo })

function registerPages(
  service: { register(path: string, response: PageResponse): void },
  pages: readonly Page[],
) {
  for (const page of pages) service.register(page.path, page.response)
}

const primary = site.defineComponent(
  { private: ['memo'], exports: { routes: 5 } },
  (ctx, config: DeploymentConfig) => {
    ctx.provide('routes')
    ctx.provide('memo', { owner: 'primary' })
    registerPages(ctx.use('routes'), config.primaryPages)
    ctx.spawn('memoWriter')
  },
)
const standby = site.defineComponent(
  { private: ['memo'], exports: { routes: 5 } },
  (ctx, config: DeploymentConfig) => {
    ctx.provide('routes')
    ctx.provide('memo', { owner: 'standby' })
    registerPages(ctx.use('routes'), config.standbyPages)
    ctx.spawn('memoWriter')
  },
)
const memoWriter = site.defineComponent(
  { requires: [{ kind: 'local', key: 'memo' }] },
  (ctx, config: DeploymentConfig) => {
    ctx.use('memo').set('deployment', config.banner)
  },
)
const client = site.defineComponent(
  { requires: [{ kind: 'global', key: 'routes' }] },
  (ctx, config: DeploymentConfig) => {
    ctx.use('routes').register('/ready', { status: config.banner })
  },
)

const monitor = site.defineComponent(
  { requires: [{ kind: 'global', key: 'routes' }], reactions: { refresh: 'client' } },
  (ctx) => ctx.spawn('client'),
)

export const sitePlan = site.elaboratePlan(
  {
    roots: ['primary', 'standby', 'client', 'monitor'],
    config: configurationInput<DeploymentConfig>(),
    components: { primary, standby, client, memoWriter, monitor },
  },
  { trust: 'execute-render-callbacks' },
)
