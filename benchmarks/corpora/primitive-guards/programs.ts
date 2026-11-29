import {
  createLifecycleRuntime,
  defineComponent,
  defineService,
  executable,
  orderedContinuations,
  type ComponentRef,
} from 'cordis-safe'

const Flow = defineService('primitive guard pipeline', {
  route: executable<[], unknown, string>(orderedContinuations()),
})
const Provider = defineComponent({ name: 'guard provider', exports: [Flow] }, (ctx) =>
  ctx.provide(Flow),
)
const Terminal = defineComponent(
  { name: 'guard terminal', requires: [Flow] },
  (ctx, log: unknown[]) => {
    ctx.use(Flow).route({ key: 'terminal' }, (input) => {
      log.push(input)
      return { kind: 'value', value: 'downstream' }
    })
  },
)
const skip = () => ({ kind: 'value', value: 'short circuit' }) as const

const SignedZero = defineComponent({ name: 'signed-zero', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route({ key: 'subject', priority: 10 }, (signedZero, next) => {
    if (typeof signedZero !== 'number') return skip()
    if (signedZero > -0) void next(signedZero)
    if (signedZero <= 0) return next(signedZero)
    return skip()
  })
})

const ReversedAlias = defineComponent({ name: 'reversed-alias', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route({ key: 'subject', priority: 10 }, (reversedInput, next) => {
    const alias = reversedInput
    if (typeof alias !== 'number') return skip()
    if (0 < alias) void next(alias)
    if (-0 >= (reversedInput as number)) return next(reversedInput)
    return skip()
  })
})

const EqualityComplement = defineComponent({ name: 'equality-complement', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route({ key: 'subject', priority: 10 }, (equalityInput, next) => {
    if (typeof equalityInput !== 'number') return skip()
    if (equalityInput === -0) void next(equalityInput)
    if (0 !== equalityInput) return next(equalityInput)
    return skip()
  })
})

const ShortCircuit = defineComponent({ name: 'short-circuit-complement', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route({ key: 'subject', priority: 10 }, (shortInput, next) => {
    if (typeof shortInput !== 'number') return skip()
    const equal = shortInput === 0
    void (equal && next(shortInput))
    if (!equal) return next(shortInput)
    return skip()
  })
})

const Disjunction = defineComponent({ name: 'disjunction-complement', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route({ key: 'subject', priority: 10 }, (disjunctive, next) => {
    if (typeof disjunctive !== 'number') return skip()
    if (disjunctive < 0 || disjunctive > 0) void next(disjunctive)
    if (!(disjunctive < 0 || disjunctive > 0)) return next(disjunctive)
    return skip()
  })
})

const DifferentPivots = defineComponent({ name: 'different-pivots', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route({ key: 'subject', priority: 10 }, (twoPivots, next) => {
    if (typeof twoPivots !== 'number') return skip()
    if (twoPivots < -1) void next(twoPivots)
    if (twoPivots >= 1) return next(twoPivots)
    return skip()
  })
})

const InlineGuard = defineComponent({ name: 'inline-type-guard', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route({ key: 'subject', priority: 10 }, (inlineType, next) => {
    if (typeof inlineType === 'number' && inlineType > 0) void next(inlineType)
    if (typeof inlineType === 'number' && inlineType <= 0) return next(inlineType)
    return skip()
  })
})

const ZeroOverlap = defineComponent({ name: 'zero-overlap', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route({ key: 'subject', priority: 10 }, (zeroOverlap, next) => {
    if (typeof zeroOverlap !== 'number') return skip()
    if (zeroOverlap >= -0) void next(zeroOverlap)
    if (zeroOverlap <= 0) return next(zeroOverlap)
    return skip()
  })
})

const UnorderedOverlap = defineComponent({ name: 'unordered-overlap', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route({ key: 'subject', priority: 10 }, (unorderedInput, next) => {
    if (typeof unorderedInput !== 'number') return skip()
    if (!(unorderedInput < 0)) void next(unorderedInput)
    if (!(unorderedInput >= 0)) return next(unorderedInput)
    return skip()
  })
})

const ShortRepeat = defineComponent({ name: 'short-circuit-repeat', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route({ key: 'subject', priority: 10 }, (guardedNumber, next) => {
    if (typeof guardedNumber !== 'number') return skip()
    void (guardedNumber > 0 && next(guardedNumber))
    if (guardedNumber >= 0) return next(guardedNumber)
    return skip()
  })
})

const TypeAssertionOnly = defineComponent(
  { name: 'erased-number-contract', requires: [Flow] },
  (ctx) => {
    ctx.use(Flow).route({ key: 'subject', priority: 10 }, (typedOnly, next) => {
      const value: number = typedOnly as number
      if (value > 0) void next(value)
      if (value <= 0) return next(value)
      return skip()
    })
  },
)

const GetterSnapshot = defineComponent({ name: 'getter-snapshot', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route({ key: 'subject', priority: 10 }, (boxedSnapshot, next) => {
    if (typeof boxedSnapshot !== 'object' || boxedSnapshot === null || !('sample' in boxedSnapshot))
      return skip()
    const sample = boxedSnapshot.sample
    if (typeof sample !== 'number') return skip()
    if (sample > 0) void next(sample)
    if (sample <= 0) return next(sample)
    return skip()
  })
})

const GetterTwice = defineComponent({ name: 'getter-twice', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route({ key: 'subject', priority: 10 }, (boxedTwice, next) => {
    if (typeof boxedTwice !== 'object' || boxedTwice === null || !('sample' in boxedTwice))
      return skip()
    const first = boxedTwice.sample
    if (typeof first === 'number' && first > 0) void next(first)
    const second = boxedTwice.sample
    if (typeof second === 'number' && second <= 0) return next(second)
    return skip()
  })
})

const WrittenPredicate = defineComponent({ name: 'written-predicate', requires: [Flow] }, (ctx) => {
  ctx.use(Flow).route({ key: 'subject', priority: 10 }, (recordInput, next) => {
    const decision = { first: false }
    decision.first = true
    if (decision.first) void next(recordInput)
    return next(recordInput)
  })
})

export const specimens = {
  'signed-zero': SignedZero,
  'reversed-alias': ReversedAlias,
  'equality-complement': EqualityComplement,
  'short-circuit-complement': ShortCircuit,
  'disjunction-complement': Disjunction,
  'different-pivots': DifferentPivots,
  'inline-type-guard': InlineGuard,
  'zero-overlap': ZeroOverlap,
  'unordered-overlap': UnorderedOverlap,
  'short-circuit-repeat': ShortRepeat,
  'erased-number-contract': TypeAssertionOnly,
  'getter-snapshot': GetterSnapshot,
  'getter-twice': GetterTwice,
  'written-predicate': WrittenPredicate,
}

export async function runProgram(component: ComponentRef<undefined>, input: unknown) {
  const log: unknown[] = []
  const runtime = createLifecycleRuntime({
    roots: [Provider, Terminal, component],
    traceLifecycle: true,
  })
  const handles = [
    runtime.install(Provider, undefined),
    runtime.install(Terminal, log),
    runtime.install(component, undefined),
  ]
  let result: unknown
  let thrown: unknown
  try {
    await runtime.settle()
    result = await runtime.bind(Flow).route(input)
  } catch (error) {
    thrown = error
  } finally {
    for (const handle of handles.reverse()) await runtime.dispose(handle)
  }
  return { result, thrown, log, trace: runtime.takeLifecycleTrace() }
}
