import { createComponentAuthoring, defineRenderService } from 'cordis-safe'

type PageResponse = { readonly status: string }
type Page = { readonly path: string; readonly response: PageResponse }
type SiteConfig = { readonly pages: readonly Page[]; readonly searchLabel: string }

const routes = defineRenderService('routes', {
  register: (path: string, value: PageResponse) => ({ slot: path, value }),
})
const search = defineRenderService('search', {
  index: (label: string) => ({ slot: 'queryable', value: label }),
})
const site = createComponentAuthoring({ routes, search })

function registerPages(
  service: { register(path: string, response: PageResponse): void },
  pages: readonly Page[],
) {
  for (const page of pages) service.register(page.path, page.response)
}

const web = site.defineComponent({ provides: ['routes'] }, (ctx) => ctx.provide('routes'))
const searchProvider = site.defineComponent({ provides: ['search'] }, (ctx) => ctx.provide('search'))
const extension = site.defineComponent(
  { requires: ['routes'], optional: ['search'] },
  (ctx, config: SiteConfig) => {
    const http = ctx.use('routes')
    registerPages(http, config.pages)
    const searchIndex = ctx.optional('search')
    if (searchIndex) {
      searchIndex.index(config.searchLabel)
      http.register('/search', { status: 'search enabled' })
    } else {
      http.register('/search', { status: 'local lookup' })
    }
  },
)

const config = {
  pages: [
    { path: '/ready', response: { status: 'ready' } },
    { path: '/help', response: { status: 'help' } },
  ],
  searchLabel: 'available',
} as const

export const sitePlan = site.elaboratePlan(
  { config, components: { web, searchProvider, extension } },
  { trust: 'execute-render-callbacks' },
)
