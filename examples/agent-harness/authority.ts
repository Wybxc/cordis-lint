import assert from 'node:assert/strict'
import { defineComponent, select, type LifecycleTraceEvent } from 'cordis-safe'
import { CatalogRead, SessionSubscribe, Tools } from './app.ts'

export const UndeclaredCatalogRead = select(Tools, { invoke: ['directory'] })
const Counterfeit = Object.freeze(
  Object.create(Object.getPrototypeOf(CatalogRead), Object.getOwnPropertyDescriptors(CatalogRead)),
) as typeof CatalogRead

export function createCatalogAuthorityAudit(observed: string[]) {
  return defineComponent(
    { name: 'read-only session auditor', requires: [CatalogRead, SessionSubscribe] },
    (ctx) => {
      assert.notEqual(Counterfeit, CatalogRead)
      assert.deepEqual(Reflect.ownKeys(Counterfeit), Reflect.ownKeys(CatalogRead))
      const catalog = ctx.use(CatalogRead)
      assert.throws(
        // @ts-expect-error Observing the directory cannot register a tool.
        () => catalog.directory('tools', { name: 'forged', description: 'unauthorized' }),
        TypeError,
      )
      ctx.use(SessionSubscribe).completed(async (record, scope) => {
        if (record.session !== 'fresh') return
        const notices = scope.use(SessionSubscribe)
        assert.throws(
          // @ts-expect-error A subscriber cannot emit the event it observes.
          () => notices.completed(record),
          TypeError,
        )
        assert.throws(
          // @ts-expect-error The full service reference is outside this observer's grant.
          () => scope.use(Tools),
          TypeError,
        )
        assert.throws(() => scope.use(Counterfeit), TypeError)
        assert.throws(() => scope.use(UndeclaredCatalogRead), TypeError)
        const directory = await scope.use(CatalogRead).directory('tools')
        assert.equal(directory.kind, 'value')
        observed.push(...directory.value.map(({ value }) => value.name).sort())
      })
    },
  )
}

type Probe = { index: number; event: LifecycleTraceEvent; reason: string }
type CallStart = Extract<LifecycleTraceEvent, { kind: 'invocation' }> & {
  action: Extract<
    Extract<LifecycleTraceEvent, { kind: 'invocation' }>['action'],
    { kind: 'call-start' }
  >
}

export function projectionProbes(
  trace: readonly LifecycleTraceEvent[],
  fresh: readonly [number, number],
): readonly Probe[] {
  const entries = trace.map((event, index) => ({ event, index }))
  const hostEntry = entries.find(({ event }) => event.kind === 'projection-observe')
  assert.ok(hostEntry && hostEntry.event.kind === 'projection-observe')
  const hostedTwin = hostEntry.event
  const hostAuthority = hostedTwin.authority
  assert.ok(hostAuthority)
  assert.equal(hostedTwin.result, 'value')
  const otherProvider = trace.find(
    (event) =>
      event.kind === 'provide' &&
      event.service !== hostedTwin.service &&
      event.generation !== hostedTwin.generation,
  )
  assert.ok(otherProvider && otherProvider.kind === 'provide')
  const otherCalls = entries.filter(
    ({ event }) =>
      event.kind === 'invocation' &&
      event.action.kind === 'call-start' &&
      event.action.authority?.member === hostAuthority.member &&
      event.action.authority.projection !== hostAuthority.projection,
  )
  assert.ok(otherCalls.length > 0, 'Expected the declared catalog read authorization.')
  const catalog = otherCalls[0].event as CallStart
  assert.ok(catalog.action.authority)
  const twin = trace.find(
    (event) => event.kind === 'projection' && event.projection === hostAuthority.projection,
  )
  const allowed = trace.find(
    (event) => event.kind === 'projection' && event.projection === catalog.action.authority?.projection,
  )
  assert.ok(twin && twin.kind === 'projection' && allowed && allowed.kind === 'projection')
  assert.deepEqual(
    [allowed.service, allowed.activate, allowed.invoke],
    [twin.service, twin.activate, twin.invoke],
  )

  const registered = entries.find(({ event }) => event.kind === 'own' && event.authority)
  assert.ok(registered && registered.event.kind === 'own')
  const routed = entries.find(
    ({ event }) => event.kind === 'route' && event.caller !== null && event.authority,
  )
  assert.ok(routed && routed.event.kind === 'route' && routed.event.authority)
  const freshRoute = entries.find(
    ({ index, event }) =>
      index >= fresh[0] &&
      index < fresh[1] &&
      event.kind === 'route' &&
      event.mode === 'selection' &&
      event.authority,
  )
  assert.ok(freshRoute && freshRoute.event.kind === 'route' && freshRoute.event.authority)
  const request = freshRoute.event.request
  const winner = trace.find((event) => event.kind === 'call' && event.request === request)
  assert.ok(winner && winner.kind === 'call')
  assert.equal(winner.registry, freshRoute.event.generation)
  assert.notEqual(winner.owner, winner.registry)

  const published = trace.find(
    (event) => event.kind === 'route' && event.mode === 'broadcast' && event.authority,
  )
  assert.ok(published && published.kind === 'route' && published.authority)
  const subscribe = trace.find(
    (event) =>
      event.kind === 'projection' &&
      event.service === published.service &&
      event.activate.includes(published.authority!.member) &&
      event.invoke.length === 0,
  )
  assert.ok(subscribe && subscribe.kind === 'projection')

  const observerGrant = trace.find(
    (event) =>
      event.kind === 'declare' &&
      event.projectionGrants?.projections.includes(subscribe.projection) &&
      event.projectionGrants?.projections.includes(allowed.projection),
  )
  assert.ok(observerGrant && observerGrant.kind === 'declare')
  const observerRoot = trace.find(
    (event) => event.kind === 'root' && event.component === observerGrant.component,
  )
  assert.ok(observerRoot && observerRoot.kind === 'root')
  const observer = trace.find(
    (event) => event.kind === 'begin' && event.instance === observerRoot.instance,
  )
  assert.ok(observer && observer.kind === 'begin')
  const callback = trace.find((event) => event.kind === 'call' && event.owner === observer.generation)
  assert.ok(callback && callback.kind === 'call')
  const observation = otherCalls.find(
    ({ event }) => event.kind === 'invocation' && event.call === callback.call,
  )
  const activeObservation = otherCalls.find(
    ({ event }) =>
      event.kind === 'invocation' &&
      trace.some(
        (row) => row.kind === 'call' && row.call === event.call && row.owner === observer.generation,
      ),
  )
  assert.ok(
    activeObservation && observation === undefined,
    'Only the live fresh delivery reads its directory.',
  )
  const read = activeObservation.event as CallStart

  return [
    {
      index: hostEntry.index,
      event: { ...hostedTwin, generation: otherProvider.generation },
      reason: 'report an unrelated active generation for an authorized host observation',
    },
    {
      index: freshRoute.index,
      event: { ...freshRoute.event, generation: winner.owner },
      reason: 'substitute the live Green tool owner for the projected registry generation',
    },
    {
      index: registered.index,
      event: { ...registered.event, authority: undefined },
      reason: 'register a member with the physical base but omit the required projection stamp',
    },
    {
      index: otherCalls[0].index,
      event: { ...catalog, action: { ...catalog.action, authority: hostAuthority } },
      reason: 'substitute an authentic equal-mask alias that the caller was not granted',
    },
    {
      index: activeObservation.index,
      event: {
        ...read,
        action: {
          ...read.action,
          authority: { projection: subscribe.projection, member: published.authority.member },
        },
      },
      reason: 'use the subscriber’s activation-only authority to emit a completed turn',
    },
    {
      index: routed.index,
      event: { ...routed.event, authority: undefined },
      reason: 'bypass the nested tracked projection by making an unstamped direct route',
    },
    {
      index: routed.index,
      event: { ...routed.event, authority: hostAuthority },
      reason: 'replace the tracked route’s member and alias while preserving its base binding',
    },
  ]
}
