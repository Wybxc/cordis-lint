import {
  callback,
  defineComponent,
  defineService,
  executable,
  local,
  operation,
  orderedContinuations,
  type Continuation,
  type DispatchResult,
} from 'cordis-safe'

export const Desktop = defineService('desktop widget routing', {
  page: callback<[path: string], string, string>(),
  request: executable<[], string, string>(orderedContinuations()),
})
const WidgetState = defineService('private widget state', {
  label: operation<() => string>(),
})

export const Router = defineComponent(
  { name: 'desktop router', exports: [Desktop], maxEffects: 1 },
  (ctx) => {
    ctx.provide(Desktop)
  },
)

export const Worker = defineComponent(
  { name: 'weather widget worker', requires: [Desktop, local(WidgetState)], maxEffects: 1 },
  (ctx) => {
    ctx.use(Desktop).page('/widget', (station, scope) => scope.use(WidgetState).label() + ':' + station)
  },
)

export const WidgetBranch = defineComponent(
  {
    name: 'weather widget',
    requires: [Desktop],
    provides: [WidgetState],
    children: [Worker],
    maxEffects: 3,
  },
  (ctx) => {
    const desktop = ctx.use(Desktop)
    const currentVersion = () => version
    const version = 3
    const useWidget = () => {
      ctx.provide(WidgetState, { label: () => 'cached weather' })
      ctx.spawn(Worker, undefined)
      return false
    }
    const capturedVersion = currentVersion()
    if (typeof capturedVersion === 'number') {
      if (capturedVersion > 2) {
        if (useWidget() && true) desktop.page('/unselected', (station) => station)
      }
    }
    desktop.page('/status', (station) => 'widget ready:' + station)
  },
)

export const AbortedWidget = defineComponent(
  { name: 'aborted widget', requires: [Desktop], maxEffects: 2 },
  (ctx) => {
    const desktop = ctx.use(Desktop)
    desktop.page('/tentative', (station) => station)
    const factory = (invoke: boolean, prior?: () => boolean) => {
      const read = () => ready
      if (!invoke) return read
      const ready = true
      if (prior && prior()) desktop.page('/wrong-frame', (station) => station)
      return read
    }
    const incomplete = factory(false)
    factory(true, incomplete)
  },
)

type Reply = DispatchResult<string>
type Another = Continuation<string, string>
type Use = (step: Another) => Reply | Promise<Reply>

export const Terminal = defineComponent(
  { name: 'served weather page', requires: [Desktop], maxEffects: 1 },
  (ctx, log: string[]) => {
    ctx.use(Desktop).request({ key: 'terminal', priority: 0 }, (station) => {
      log.push(station)
      return { kind: 'value', value: 'forecast:' + station }
    })
  },
)

export const CachedRequest = defineComponent(
  { name: 'cached request', requires: [Desktop], maxEffects: 1 },
  (ctx) => {
    ctx.use(Desktop).request({ key: 'cache', priority: 10 }, (_, next) => {
      const fallback = (): Reply => ({ kind: 'value', value: 'offline widget' })
      const create = (refresh: boolean, invoke: boolean, prior: Use): Use | Reply | Promise<Reply> => {
        if (invoke) return prior(next)
        return (step) => {
          if (typeof refresh === 'boolean' && refresh) return step()
          return fallback()
        }
      }
      const saved = create(false, false, fallback) as Use
      return create(true, true, saved) as ReturnType<Use>
    })
  },
)

export const DuplicateRequest = defineComponent(
  { name: 'duplicate request', requires: [Desktop], maxEffects: 1 },
  (ctx) => {
    ctx.use(Desktop).request({ key: 'retry', priority: 10 }, (_, next) => {
      const fallback = (): Reply => ({ kind: 'value', value: 'offline widget' })
      const create = (refresh: boolean, invoke: boolean, prior: Use): Use | Reply | Promise<Reply> => {
        if (invoke) return prior(next)
        return (step) => {
          if (typeof refresh === 'boolean' && refresh) {
            void step()
            return step()
          }
          return fallback()
        }
      }
      const saved = create(true, false, fallback) as Use
      return create(false, true, saved) as ReturnType<Use>
    })
  },
)
