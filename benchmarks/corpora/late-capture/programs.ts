import {
  createLifecycleRuntime,
  defineComponent,
  defineService,
  executable,
  orderedContinuations,
  type ComponentRef,
  type Continuation,
  type DispatchResult,
} from 'cordis-safe'
type Step = Continuation<string, string>
type Reply = DispatchResult<string>
type Held = (step: Step) => Reply | Promise<Reply>
const Registry = defineService('late lexical weather', {
  receive: executable<[], string, string>(orderedContinuations()),
})
const Router = defineComponent({ name: 'router', exports: [Registry] }, (ctx) => {
  ctx.provide(Registry)
})
const Tail = defineComponent(
  { name: 'weather backend', requires: [Registry] },
  (ctx, calls: string[]) => {
    ctx.use(Registry).receive({ key: 'weather' }, (input) => {
      calls.push(input)
      return { kind: 'value', value: 'live weather:' + input }
    })
  },
)

export const Subject0 = defineComponent({ name: 'early-zero', requires: [Registry] }, (ctx) => {
  ctx.use(Registry).receive({ key: 'screen', priority: 5 }, (job0, next) => {
    const offline = (): Reply => ({ kind: 'value', value: 'cached weather' })

    const build = (setting: boolean, start: boolean, previous: Held): Held | Reply | Promise<Reply> => {
      const enabled = setting
      const held: Held = (active) => {
        const run = active
        if (typeof enabled === 'boolean' && enabled) {
          void run()
          return run()
        }
        return offline()
      }

      if (!start) return held
      return previous(next)
    }
    const saved = build(false, false, offline) as Held
    return build(true, true, saved) as ReturnType<Held>
  })
})

export const Subject1 = defineComponent({ name: 'late-zero', requires: [Registry] }, (ctx) => {
  ctx.use(Registry).receive({ key: 'screen', priority: 5 }, (job1, next) => {
    const offline = (): Reply => ({ kind: 'value', value: 'cached weather' })

    const build = (setting: boolean, start: boolean, previous: Held): Held | Reply | Promise<Reply> => {
      const held: Held = (active) => {
        const run = active
        if (typeof enabled === 'boolean' && enabled) {
          void run()
          return run()
        }
        return offline()
      }

      const enabled = setting
      if (!start) return held
      return previous(next)
    }
    const saved = build(false, false, offline) as Held
    return build(true, true, saved) as ReturnType<Held>
  })
})

export const Subject2 = defineComponent({ name: 'early-repeat', requires: [Registry] }, (ctx) => {
  ctx.use(Registry).receive({ key: 'screen', priority: 5 }, (job2, next) => {
    const offline = (): Reply => ({ kind: 'value', value: 'cached weather' })

    const build = (setting: boolean, start: boolean, previous: Held): Held | Reply | Promise<Reply> => {
      const enabled = setting
      const held: Held = (active) => {
        const run = active
        if (typeof enabled === 'boolean' && enabled) {
          void run()
          return run()
        }
        return offline()
      }

      if (!start) return held
      return previous(next)
    }
    const saved = build(true, false, offline) as Held
    return build(false, true, saved) as ReturnType<Held>
  })
})

export const Subject3 = defineComponent({ name: 'late-repeat', requires: [Registry] }, (ctx) => {
  ctx.use(Registry).receive({ key: 'screen', priority: 5 }, (job3, next) => {
    const offline = (): Reply => ({ kind: 'value', value: 'cached weather' })

    const build = (setting: boolean, start: boolean, previous: Held): Held | Reply | Promise<Reply> => {
      const held: Held = (active) => {
        const run = active
        if (typeof enabled === 'boolean' && enabled) {
          void run()
          return run()
        }
        return offline()
      }

      const enabled = setting
      if (!start) return held
      return previous(next)
    }
    const saved = build(true, false, offline) as Held
    return build(false, true, saved) as ReturnType<Held>
  })
})

export const Subject4 = defineComponent(
  { name: 'late-single-forward', requires: [Registry] },
  (ctx) => {
    ctx.use(Registry).receive({ key: 'screen', priority: 5 }, (job4, next) => {
      const offline = (): Reply => ({ kind: 'value', value: 'cached weather' })

      const build = (
        setting: boolean,
        start: boolean,
        previous: Held,
      ): Held | Reply | Promise<Reply> => {
        const held: Held = (active) => {
          const run = active
          if (typeof enabled === 'boolean' && enabled) {
            return run()
          }
          return offline()
        }

        const enabled = setting
        if (!start) return held
        return previous(next)
      }
      const saved = build(true, false, offline) as Held
      return build(false, true, saved) as ReturnType<Held>
    })
  },
)

export const Subject5 = defineComponent({ name: 'late-aliased-zero', requires: [Registry] }, (ctx) => {
  ctx.use(Registry).receive({ key: 'screen', priority: 5 }, (job5, next) => {
    const offline = (): Reply => ({ kind: 'value', value: 'cached weather' })
    const first = (locked: Held, continuation: Step) => locked(continuation)
    const second = (locked: Held, continuation: Step) => first(locked, continuation)
    const build = (setting: boolean, start: boolean, previous: Held): Held | Reply | Promise<Reply> => {
      const held: Held = (active) => {
        const run = active
        if (typeof enabled === 'boolean' && enabled) {
          void run()
          return run()
        }
        return offline()
      }

      const enabled = setting
      if (!start) return held
      const transfer = second
      return transfer(previous, next)
    }
    const saved = build(false, false, offline) as Held
    return build(true, true, saved) as ReturnType<Held>
  })
})

export const Subject6 = defineComponent(
  { name: 'late-aliased-repeat', requires: [Registry] },
  (ctx) => {
    ctx.use(Registry).receive({ key: 'screen', priority: 5 }, (job6, next) => {
      const offline = (): Reply => ({ kind: 'value', value: 'cached weather' })
      const first = (locked: Held, continuation: Step) => locked(continuation)
      const second = (locked: Held, continuation: Step) => first(locked, continuation)
      const build = (
        setting: boolean,
        start: boolean,
        previous: Held,
      ): Held | Reply | Promise<Reply> => {
        const held: Held = (active) => {
          const run = active
          if (typeof enabled === 'boolean' && enabled) {
            void run()
            return run()
          }
          return offline()
        }

        const enabled = setting
        if (!start) return held
        const transfer = second
        return transfer(previous, next)
      }
      const saved = build(true, false, offline) as Held
      return build(false, true, saved) as ReturnType<Held>
    })
  },
)

export const Subject7 = defineComponent(
  { name: 'late-destructured-zero', requires: [Registry] },
  (ctx) => {
    ctx.use(Registry).receive({ key: 'screen', priority: 5 }, (job7, next) => {
      const offline = (): Reply => ({ kind: 'value', value: 'cached weather' })

      const build = (
        setting: boolean,
        start: boolean,
        previous: Held,
      ): Held | Reply | Promise<Reply> => {
        const held: Held = (active) => {
          const { run } = { run: active }
          if (typeof enabled === 'boolean' && enabled) {
            void run()
            return run()
          }
          return offline()
        }

        const enabled = setting
        if (!start) return held
        return previous(next)
      }
      const saved = build(false, false, offline) as Held
      return build(true, true, saved) as ReturnType<Held>
    })
  },
)

export const Subject8 = defineComponent(
  { name: 'late-destructured-repeat', requires: [Registry] },
  (ctx) => {
    ctx.use(Registry).receive({ key: 'screen', priority: 5 }, (job8, next) => {
      const offline = (): Reply => ({ kind: 'value', value: 'cached weather' })

      const build = (
        setting: boolean,
        start: boolean,
        previous: Held,
      ): Held | Reply | Promise<Reply> => {
        const held: Held = (active) => {
          const { run } = { run: active }
          if (typeof enabled === 'boolean' && enabled) {
            void run()
            return run()
          }
          return offline()
        }

        const enabled = setting
        if (!start) return held
        return previous(next)
      }
      const saved = build(true, false, offline) as Held
      return build(false, true, saved) as ReturnType<Held>
    })
  },
)

export const Subject9 = defineComponent({ name: 'late-shadowed-zero', requires: [Registry] }, (ctx) => {
  ctx.use(Registry).receive({ key: 'screen', priority: 5 }, (job9, next) => {
    const offline = (): Reply => ({ kind: 'value', value: 'cached weather' })
    const first = (locked: Held, continuation: Step) => locked(continuation)
    const second = (locked: Held, continuation: Step) => first(locked, continuation)

    const dispatch = (locked: Held, continuation: Step) => {
      const enabled = true
      if (enabled) return second(locked, continuation)
      return offline()
    }
    const build = (setting: boolean, start: boolean, previous: Held): Held | Reply | Promise<Reply> => {
      const held: Held = (active) => {
        const run = active
        if (typeof enabled === 'boolean' && enabled) {
          void run()
          return run()
        }
        return offline()
      }

      const enabled = setting
      if (!start) return held
      return dispatch(previous, next)
    }
    const saved = build(false, false, offline) as Held
    return build(true, true, saved) as ReturnType<Held>
  })
})

export const Subject10 = defineComponent(
  { name: 'late-shadowed-repeat', requires: [Registry] },
  (ctx) => {
    ctx.use(Registry).receive({ key: 'screen', priority: 5 }, (job10, next) => {
      const offline = (): Reply => ({ kind: 'value', value: 'cached weather' })
      const first = (locked: Held, continuation: Step) => locked(continuation)
      const second = (locked: Held, continuation: Step) => first(locked, continuation)

      const dispatch = (locked: Held, continuation: Step) => {
        const enabled = true
        if (enabled) return second(locked, continuation)
        return offline()
      }
      const build = (
        setting: boolean,
        start: boolean,
        previous: Held,
      ): Held | Reply | Promise<Reply> => {
        const held: Held = (active) => {
          const run = active
          if (typeof enabled === 'boolean' && enabled) {
            void run()
            return run()
          }
          return offline()
        }

        const enabled = setting
        if (!start) return held
        return dispatch(previous, next)
      }
      const saved = build(true, false, offline) as Held
      return build(false, true, saved) as ReturnType<Held>
    })
  },
)

export const Subject11 = defineComponent(
  { name: 'returned-before-init', requires: [Registry] },
  (ctx) => {
    ctx.use(Registry).receive({ key: 'screen', priority: 5 }, (job11, next) => {
      const offline = (): Reply => ({ kind: 'value', value: 'cached weather' })
      const first = (locked: Held, continuation: Step) => locked(continuation)
      const second = (locked: Held, continuation: Step) => first(locked, continuation)
      const build = (
        setting: boolean,
        start: boolean,
        previous: Held,
      ): Held | Reply | Promise<Reply> => {
        const held: Held = (active) => {
          const run = active
          if (typeof enabled === 'boolean' && enabled) {
            void run()
            return run()
          }
          return offline()
        }
        if (!start) return held
        const enabled = setting

        const transfer = second
        return transfer(previous, next)
      }
      const saved = build(true, false, offline) as Held
      return build(false, true, saved) as ReturnType<Held>
    })
  },
)
export const specimens = {
  'early-zero': Subject0,
  'late-zero': Subject1,
  'early-repeat': Subject2,
  'late-repeat': Subject3,
  'late-single-forward': Subject4,
  'late-aliased-zero': Subject5,
  'late-aliased-repeat': Subject6,
  'late-destructured-zero': Subject7,
  'late-destructured-repeat': Subject8,
  'late-shadowed-zero': Subject9,
  'late-shadowed-repeat': Subject10,
  'returned-before-init': Subject11,
}

export async function observe(subject: ComponentRef<undefined>) {
  const engine = createLifecycleRuntime({ roots: [Router, Tail, subject], traceLifecycle: true })
  const calls: string[] = []
  const roots = [
    engine.install(Router, undefined),
    engine.install(Tail, calls),
    engine.install(subject, undefined),
  ]
  let result, failure
  try {
    await engine.settle()
    result = await engine.bind(Registry).receive('SFO')
  } catch (error) {
    failure = error
  } finally {
    for (const root of roots.reverse()) await engine.dispose(root)
  }
  return { result, failure, calls, trace: engine.takeLifecycleTrace() }
}
