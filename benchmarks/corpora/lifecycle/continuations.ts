import {
  createLifecycleRuntime,
  defineComponent,
  defineService,
  executable,
  orderedContinuations,
  type ComponentRef,
  type DispatchResult,
} from 'cordis-safe'
import { crossAsync, crossModule } from './helpers.ts'

type Reply = DispatchResult<number>
type Next = (input: number) => Promise<Reply>
type External = (continuation: Next, input: number) => Promise<Reply>
type Mailbox = { forward?: Next }
type MailboxClient = (box: Mailbox, input: number) => Promise<Reply>

const Flow = defineService('corpus pipeline', {
  route: executable<[position: 'run'], number, number>(orderedContinuations()),
})
const Provider = defineComponent({ name: 'corpus provider', exports: [Flow] }, (ctx) => {
  ctx.provide(Flow)
})
const Terminal = defineComponent(
  { name: 'corpus terminal', requires: [Flow] },
  (ctx, log: number[]) => {
    ctx.use(Flow).route('run', { key: 'terminal', priority: 0 }, (input) => {
      log.push(input)
      return reply(input)
    })
  },
)
const reply = (value: number): Reply => ({ kind: 'value', value })
const apply = <Argument, Result>(fn: (value: Argument) => Result, argument: Argument): Result =>
  fn(argument)

const DirectOnce = defineComponent({ name: 'direct-once', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (safeDirect, next) => {
    if (safeDirect <= 0) return reply(safeDirect)
    return next(safeDirect)
  })
})

const DirectTwice = defineComponent({ name: 'direct-twice', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (badDirect, next) => {
    if (badDirect <= 0) return reply(badDirect)
    await next(badDirect)
    return next(badDirect)
  })
})

const AliasOnce = defineComponent({ name: 'alias-once', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (safeAlias, next) => {
    const forward = next
    if (safeAlias <= 0) return reply(safeAlias)
    return forward(safeAlias)
  })
})

const AliasTwice = defineComponent({ name: 'alias-twice', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (badAlias, next) => {
    const forward = next
    if (badAlias <= 0) return reply(badAlias)
    await forward(badAlias)
    return forward(badAlias)
  })
})

const ObjectOnce = defineComponent({ name: 'object-once', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (safeObject, next) => {
    const pipeline = { forward: next }
    if (safeObject <= 0) return reply(safeObject)
    return pipeline.forward(safeObject)
  })
})

const ObjectTwice = defineComponent({ name: 'object-twice', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (badObject, next) => {
    const pipeline = { forward: next }
    if (badObject <= 0) return reply(badObject)
    await pipeline.forward(badObject)
    return pipeline.forward(badObject)
  })
})

const DestructureOnce = defineComponent({ name: 'destructure-once', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (safeDestructure, next) => {
    const { forward: proceed } = { forward: next }
    if (safeDestructure <= 0) return reply(safeDestructure)
    return proceed(safeDestructure)
  })
})

const DestructureTwice = defineComponent({ name: 'destructure-twice', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (badDestructure, next) => {
    const { forward: proceed } = { forward: next }
    if (badDestructure <= 0) return reply(badDestructure)
    await proceed(badDestructure)
    return proceed(badDestructure)
  })
})

const ClosureOnce = defineComponent({ name: 'closure-once', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (safeClosure, next) => {
    const advance = () => next(safeClosure)
    if (safeClosure <= 0) return reply(safeClosure)
    return advance()
  })
})

const ClosureTwice = defineComponent({ name: 'closure-twice', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (badClosure, next) => {
    const advance = () => next(badClosure)
    if (badClosure <= 0) return reply(badClosure)
    await advance()
    return advance()
  })
})

const GenericOnce = defineComponent({ name: 'generic-once', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (safeGeneric, next) => {
    if (safeGeneric <= 0) return reply(safeGeneric)
    return apply(next, safeGeneric)
  })
})

const GenericTwice = defineComponent({ name: 'generic-twice', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (badGeneric, next) => {
    if (badGeneric <= 0) return reply(badGeneric)
    await apply(next, badGeneric)
    return apply(next, badGeneric)
  })
})

const CrossModuleOnce = defineComponent({ name: 'cross-module-once', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (safeCrossModule, next) => {
    if (safeCrossModule <= 0) return reply(safeCrossModule)
    return crossModule(next, safeCrossModule)
  })
})

const CrossModuleTwice = defineComponent({ name: 'cross-module-twice', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (badCrossModule, next) => {
    if (badCrossModule <= 0) return reply(badCrossModule)
    await crossModule(next, badCrossModule)
    return crossModule(next, badCrossModule)
  })
})

const AsyncWrapperOnce = defineComponent({ name: 'async-wrapper-once', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (safeAsyncWrapper, next) => {
    if (safeAsyncWrapper <= 0) return reply(safeAsyncWrapper)
    return crossAsync(next, safeAsyncWrapper)
  })
})

const AsyncWrapperTwice = defineComponent({ name: 'async-wrapper-twice', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (badAsyncWrapper, next) => {
    if (badAsyncWrapper <= 0) return reply(badAsyncWrapper)
    await crossAsync(next, badAsyncWrapper)
    return crossAsync(next, badAsyncWrapper)
  })
})

const ExclusiveBranches = defineComponent({ name: 'exclusive-branches', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (exclusive, next) => {
    if (exclusive > 0) await next(exclusive)
    if (exclusive <= 0) return next(exclusive)
    return reply(exclusive)
  })
})

const OpaqueBusinessOnce = defineComponent(
  { name: 'opaque-business-once', requires: [Flow] },
  (ctx) => {
    ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (opaque, next) => {
      const score = Math.sin(opaque * 123.5)
      const decision = JSON.parse(JSON.stringify({ take: Number.isFinite(score) })) as { take: boolean }
      if (decision.take) return next(opaque)
      return reply(opaque)
    })
  },
)

const ConfigForwarder = defineComponent(
  { name: 'config-forwarder', requires: [Flow] },
  (ctx, external: External) => {
    ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (delegated, next) => {
      return external(next, delegated)
    })
  },
)

const ConfigSharedObject = defineComponent(
  { name: 'config-shared-object', requires: [Flow] },
  (ctx, external: MailboxClient) => {
    ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (shared, next) => {
      const box: Mailbox = { forward: next }
      return external(box, shared)
    })
  },
)

const OrdinarySameName = defineComponent({ name: 'ordinary-same-name', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (ordinary, _downstream) => {
    const next = (input: number) => reply(input)
    next(ordinary)
    return next(ordinary)
  })
})

const FinallyMasksThrow = defineComponent(
  { name: 'target-finally-masks-throw', requires: [Flow] },
  (ctx) => {
    ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, (masked, next) => {
      const helper = () => {
        try {
          void next(masked)
          throw new Error('interrupted helper')
        } finally {
          // This return deliberately masks the throw.
          return
        }
      }
      helper()
      return next(masked)
    })
  },
)

const LoopReturns = defineComponent({ name: 'target-loop-returns', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, (looped, next) => {
    const helper = () => {
      void next(looped)
      for (;;) {
        return
      }
      // eslint-disable-next-line no-unreachable -- The regression depends on this dead suffix.
      throw new Error('unreachable loop suffix')
    }
    helper()
    return next(looped)
  })
})

const RolledBack = defineComponent(
  { name: 'target-registration-rolls-back', requires: [Flow] },
  (ctx) => {
    ctx.use(Flow).route('run', { key: 'subject', priority: 10 }, async (rolledBack, next) => {
      await next(rolledBack)
      return next(rolledBack)
    })
    throw new Error('activation always rolls back')
  },
)

export function ordinaryHost(next: (input: number) => void) {
  next(1)
  next(2)
}

export const specimens = {
  'target-finally-masks-throw': FinallyMasksThrow,
  'target-loop-returns': LoopReturns,
  'target-registration-rolls-back': RolledBack,
  'direct-once': DirectOnce,
  'direct-twice': DirectTwice,
  'alias-once': AliasOnce,
  'alias-twice': AliasTwice,
  'object-once': ObjectOnce,
  'object-twice': ObjectTwice,
  'destructure-once': DestructureOnce,
  'destructure-twice': DestructureTwice,
  'closure-once': ClosureOnce,
  'closure-twice': ClosureTwice,
  'generic-once': GenericOnce,
  'generic-twice': GenericTwice,
  'cross-module-once': CrossModuleOnce,
  'cross-module-twice': CrossModuleTwice,
  'async-wrapper-once': AsyncWrapperOnce,
  'async-wrapper-twice': AsyncWrapperTwice,
  'exclusive-branches': ExclusiveBranches,
  'opaque-business-once': OpaqueBusinessOnce,
  'config-forwarder': ConfigForwarder,
  'config-shared-object': ConfigSharedObject,
  'ordinary-same-name': OrdinarySameName,
}

export async function runContinuation<Config>(
  component: ComponentRef<Config>,
  config: Config,
  input: number,
  observe?: (trace: readonly import('cordis-safe').LifecycleTraceEvent[]) => void,
) {
  const log: number[] = []
  const runtime = createLifecycleRuntime({
    roots: [Provider, Terminal, component],
    traceLifecycle: observe !== undefined,
  })
  const provider = runtime.install(Provider, undefined)
  const terminal = runtime.install(Terminal, log)
  const owner = runtime.install(component, config)
  try {
    await runtime.settle()
    const phase = runtime.inspect().instances.at(-1)?.phase
    try {
      return {
        outcome: 'returned' as const,
        value: await runtime.bind(Flow).route('run', input),
        log,
        phase,
      }
    } catch (error) {
      return { outcome: 'threw' as const, message: String(error), log, phase }
    }
  } finally {
    await runtime.dispose(owner)
    await runtime.dispose(terminal)
    await runtime.dispose(provider)
    if (observe) observe(runtime.takeLifecycleTrace())
  }
}
