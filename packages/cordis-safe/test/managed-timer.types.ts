import { defineComponent, defineService, operation, select } from 'cordis-safe'

const Source = defineService('timer source', {
  read: operation<() => Promise<number>>(),
  write: operation<(value: number) => Promise<void>>(),
})
const Reader = select(Source, { invoke: ['read'] })
const Driver = defineService('timer driver', { check: operation<() => string>() })

defineComponent({ name: 'worker', requires: [Reader], resources: [Driver] }, (ctx) => {
  const result: void = ctx.timeout(0, async (scope) => {
    const value: number = await scope.use(Reader).read()
    const handle = await scope.acquire(Driver, {
      acquire: () => ({ check: () => String(value) }),
      release: () => {},
    })
    const result: string = handle.check()
    await scope.withScope(async (child) => {
      const value: number = await child.use(Reader).read()
      void value
    })
    // @ts-expect-error the exact projection does not grant the service itself
    scope.use(Source)
    // @ts-expect-error the projection grants only read
    scope.use(Reader).write(2)
    // @ts-expect-error timers are activation effects
    scope.timeout(0, () => {})
    void result
  })
  ctx.interval(
    1,
    (scope) => {
      const signal: AbortSignal = scope.signal
      void signal
    },
    { ref: false },
  )
  ctx.start((startup) => {
    // @ts-expect-error the startup scope cannot register timers
    startup.interval(5, () => {})
  })
  void result
})
