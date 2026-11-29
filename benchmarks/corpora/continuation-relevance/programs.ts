import {
  createLifecycleRuntime,
  defineComponent,
  defineService,
  executable,
  orderedContinuations,
  type Continuation,
  type DispatchResult,
} from 'cordis-safe'
import { checkTariff, checkTwoLegs, pass, passAfterCheck, type Job } from './business.ts'

const Shipping = defineService('shipping', {
  route: executable<[], Job, string>(orderedContinuations()),
})
const Router = defineComponent({ name: 'shipping router', exports: [Shipping] }, (ctx) => {
  ctx.provide(Shipping)
})
const Carrier = defineComponent({ name: 'carrier', requires: [Shipping] }, (ctx, shipped: string[]) => {
  ctx.use(Shipping).route({ key: 'carrier' }, (job) => {
    shipped.push(job.shipment)
    return { kind: 'value', value: 'shipped:' + job.shipment }
  })
})
type Step = Continuation<Job, string>
type Reply = DispatchResult<string>
type Outcome = Reply | Promise<Reply>
type Policy = (pass: () => Outcome) => Outcome

export const DirectOnce = defineComponent({ name: 'direct-once', requires: [Shipping] }, (ctx) => {
  ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (directOnceJob, next) => {
    return next()
  })
})

export const DirectTwice = defineComponent({ name: 'direct-twice', requires: [Shipping] }, (ctx) => {
  ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (directTwiceJob, next) => {
    void next()
    return next()
  })
})

export const ClosureOnce = defineComponent({ name: 'closure-once', requires: [Shipping] }, (ctx) => {
  ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (closureOnceJob, next) => {
    const make = (step: Step) => () => step()
    const proceed = make(next)
    return proceed()
  })
})

export const ClosureTwice = defineComponent({ name: 'closure-twice', requires: [Shipping] }, (ctx) => {
  ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (closureTwiceJob, next) => {
    const make = (step: Step) => () => step()
    const proceed = make(next)
    void proceed()
    return proceed()
  })
})

export const RecordOnce = defineComponent({ name: 'record-once', requires: [Shipping] }, (ctx) => {
  ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (recordOnceJob, next) => {
    const selected = { advance: next, shipment: recordOnceJob.shipment } as const
    const { advance: proceed } = selected
    return proceed()
  })
})

export const RecordTwice = defineComponent({ name: 'record-twice', requires: [Shipping] }, (ctx) => {
  ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (recordTwiceJob, next) => {
    const selected = { advance: next, shipment: recordTwiceJob.shipment } as const
    const { advance: proceed } = selected
    void selected.advance()
    return proceed()
  })
})

export const ModuleOnce = defineComponent({ name: 'module-once', requires: [Shipping] }, (ctx) => {
  ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (moduleOnceJob, next) => {
    const forward = (step: Step) => step()
    return pass(next, forward)
  })
})

export const ModuleTwice = defineComponent({ name: 'module-twice', requires: [Shipping] }, (ctx) => {
  ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (moduleTwiceJob, next) => {
    const forward = (step: Step) => step()
    void pass(next, forward)
    return pass(next, forward)
  })
})

export const JoinedOnce = defineComponent({ name: 'joined-once', requires: [Shipping] }, (ctx) => {
  ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (joinedOnceJob, next) => {
    return passAfterCheck(next, (step) => step())
  })
})

export const JoinedTwice = defineComponent({ name: 'joined-twice', requires: [Shipping] }, (ctx) => {
  ctx.use(Shipping).route({ key: 'screen', priority: 10 }, async (joinedTwiceJob, next) => {
    await passAfterCheck(next, (step) => step())
    return passAfterCheck(next, (step) => step())
  })
})

export const TariffOnce = defineComponent({ name: 'tariff-once', requires: [Shipping] }, (ctx) => {
  ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (tariffOnceJob, next) => {
    if (checkTariff(tariffOnceJob)) {
      void checkTariff(tariffOnceJob)
    } else {
      void checkTariff(tariffOnceJob)
    }
    return next()
  })
})

export const TariffChain = defineComponent({ name: 'tariff-chain', requires: [Shipping] }, (ctx) => {
  ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (tariffChainJob, next) => {
    if (checkTariff(tariffChainJob)) {
      void checkTariff(tariffChainJob)
    } else {
      void checkTariff(tariffChainJob)
    }
    if (checkTariff(tariffChainJob)) {
      void checkTariff(tariffChainJob)
    } else {
      void checkTariff(tariffChainJob)
    }
    if (checkTariff(tariffChainJob)) {
      void checkTariff(tariffChainJob)
    } else {
      void checkTariff(tariffChainJob)
    }
    if (checkTariff(tariffChainJob)) {
      void checkTariff(tariffChainJob)
    } else {
      void checkTariff(tariffChainJob)
    }
    if (checkTariff(tariffChainJob)) {
      void checkTariff(tariffChainJob)
    } else {
      void checkTariff(tariffChainJob)
    }
    if (checkTariff(tariffChainJob)) {
      void checkTariff(tariffChainJob)
    } else {
      void checkTariff(tariffChainJob)
    }
    if (checkTariff(tariffChainJob)) {
      void checkTariff(tariffChainJob)
    } else {
      void checkTariff(tariffChainJob)
    }
    if (checkTariff(tariffChainJob)) {
      void checkTariff(tariffChainJob)
    } else {
      void checkTariff(tariffChainJob)
    }
    if (checkTariff(tariffChainJob)) {
      void checkTariff(tariffChainJob)
    } else {
      void checkTariff(tariffChainJob)
    }
    return next()
  })
})

export const TariffRepeat = defineComponent({ name: 'tariff-repeat', requires: [Shipping] }, (ctx) => {
  ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (tariffRepeatJob, next) => {
    if (checkTariff(tariffRepeatJob)) {
      void checkTariff(tariffRepeatJob)
    } else {
      void checkTariff(tariffRepeatJob)
    }
    if (checkTariff(tariffRepeatJob)) {
      void checkTariff(tariffRepeatJob)
    } else {
      void checkTariff(tariffRepeatJob)
    }
    if (checkTariff(tariffRepeatJob)) {
      void checkTariff(tariffRepeatJob)
    } else {
      void checkTariff(tariffRepeatJob)
    }
    if (checkTariff(tariffRepeatJob)) {
      void checkTariff(tariffRepeatJob)
    } else {
      void checkTariff(tariffRepeatJob)
    }
    if (checkTariff(tariffRepeatJob)) {
      void checkTariff(tariffRepeatJob)
    } else {
      void checkTariff(tariffRepeatJob)
    }
    if (checkTariff(tariffRepeatJob)) {
      void checkTariff(tariffRepeatJob)
    } else {
      void checkTariff(tariffRepeatJob)
    }
    if (checkTariff(tariffRepeatJob)) {
      void checkTariff(tariffRepeatJob)
    } else {
      void checkTariff(tariffRepeatJob)
    }
    if (checkTariff(tariffRepeatJob)) {
      void checkTariff(tariffRepeatJob)
    } else {
      void checkTariff(tariffRepeatJob)
    }
    if (checkTariff(tariffRepeatJob)) {
      void checkTariff(tariffRepeatJob)
    } else {
      void checkTariff(tariffRepeatJob)
    }
    void next()
    return next()
  })
})

export const RepeatBeforeTariff = defineComponent(
  { name: 'repeat-before-tariff', requires: [Shipping] },
  (ctx) => {
    ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (repeatBeforeTariffJob, next) => {
      void next()
      void next()
      if (checkTariff(repeatBeforeTariffJob)) {
        void checkTariff(repeatBeforeTariffJob)
      } else {
        void checkTariff(repeatBeforeTariffJob)
      }
      if (checkTariff(repeatBeforeTariffJob)) {
        void checkTariff(repeatBeforeTariffJob)
      } else {
        void checkTariff(repeatBeforeTariffJob)
      }
      if (checkTariff(repeatBeforeTariffJob)) {
        void checkTariff(repeatBeforeTariffJob)
      } else {
        void checkTariff(repeatBeforeTariffJob)
      }
      if (checkTariff(repeatBeforeTariffJob)) {
        void checkTariff(repeatBeforeTariffJob)
      } else {
        void checkTariff(repeatBeforeTariffJob)
      }
      if (checkTariff(repeatBeforeTariffJob)) {
        void checkTariff(repeatBeforeTariffJob)
      } else {
        void checkTariff(repeatBeforeTariffJob)
      }
      if (checkTariff(repeatBeforeTariffJob)) {
        void checkTariff(repeatBeforeTariffJob)
      } else {
        void checkTariff(repeatBeforeTariffJob)
      }
      if (checkTariff(repeatBeforeTariffJob)) {
        void checkTariff(repeatBeforeTariffJob)
      } else {
        void checkTariff(repeatBeforeTariffJob)
      }
      if (checkTariff(repeatBeforeTariffJob)) {
        void checkTariff(repeatBeforeTariffJob)
      } else {
        void checkTariff(repeatBeforeTariffJob)
      }
      if (checkTariff(repeatBeforeTariffJob)) {
        void checkTariff(repeatBeforeTariffJob)
      } else {
        void checkTariff(repeatBeforeTariffJob)
      }
      return { kind: 'value', value: 'unexpected' }
    })
  },
)

export const EscapedTariff = defineComponent(
  { name: 'escaped-tariff', requires: [Shipping] },
  (ctx) => {
    ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (escapedTariffJob, next) => {
      const advance = () => next()
      return checkTwoLegs(escapedTariffJob, advance)
    })
  },
)

export const ExclusiveTariff = defineComponent(
  { name: 'exclusive-tariff', requires: [Shipping] },
  (ctx) => {
    ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (exclusiveTariffJob, next) => {
      if (checkTariff(exclusiveTariffJob)) {
        return next()
      }
      return next()
    })
  },
)

export const ConfiguredTariff = defineComponent(
  { name: 'configured-tariff', requires: [Shipping] },
  (ctx, policy: Policy) => {
    ctx.use(Shipping).route({ key: 'screen', priority: 10 }, (configuredTariffJob, next) => {
      const advance = () => next()
      return policy(advance)
    })
  },
)

export const specimens = {
  DirectOnce,
  DirectTwice,
  ClosureOnce,
  ClosureTwice,
  RecordOnce,
  RecordTwice,
  ModuleOnce,
  ModuleTwice,
  JoinedOnce,
  JoinedTwice,
  TariffOnce,
  TariffChain,
  TariffRepeat,
  RepeatBeforeTariff,
  EscapedTariff,
  ExclusiveTariff,
  ConfiguredTariff,
}

export async function exercise(name: keyof typeof specimens, job: Job, policy: Policy) {
  const subject = specimens[name]
  const shipped: string[] = []
  const runtime = createLifecycleRuntime({ roots: [Router, Carrier, subject], traceLifecycle: true })
  const router = runtime.install(Router, undefined)
  const carrier = runtime.install(Carrier, shipped)
  const screen =
    name === 'ConfiguredTariff'
      ? runtime.install(ConfiguredTariff, policy)
      : runtime.install(specimens[name], undefined)
  await runtime.settle()
  let result: Reply | undefined
  let failure: unknown
  try {
    result = await runtime.bind(Shipping).route(job)
  } catch (error) {
    failure = error
  } finally {
    await runtime.dispose(screen)
    await runtime.dispose(carrier)
    await runtime.dispose(router)
  }
  return { result, failure, shipped, trace: runtime.takeLifecycleTrace() }
}
