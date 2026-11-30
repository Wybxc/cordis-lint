import { open, type FileHandle } from 'node:fs/promises'
import { callback, defineComponent, defineService } from 'cordis-safe'

const Routes = defineService('joins', {
  read: callback<[string], string, string>(),
  foreign: callback<[string], Promise<FileHandle>, string>(),
  foreignClose: callback<[string], Promise<void>, string>(),
})

async function join<T>(pending: Promise<T>, _hint?: number) {
  const box = { nested: { pending } }
  const { pending: job } = box.nested
  return await job
}

async function adopt<T>(pending: Promise<T>) {
  const { pending: job } = { pending }
  return job
}

function forward<T>(pending: Promise<T>) {
  const box = { pending }
  try {
    return box.pending
  } catch {
    return undefined
  }
}

function discardedByFinally<T>(pending: Promise<T>) {
  try {
    return pending
  } finally {
    return undefined
  }
}

async function unchangedThroughFinally<T>(pending: Promise<T>) {
  try {
    return pending
  } finally {
    if (false) return undefined
  }
}

async function adoptedAfterCatch<T>(pending: Promise<T>) {
  try {
    throw 12
  } catch {
    return pending
  } finally {
  }
}

async function opaqueCatch<T>(pending: Promise<T>) {
  try {
    throw 12
  } catch {
    void halt()
    return pending
  } finally {
  }
}

async function opaqueFinally<T>(pending: Promise<T>) {
  try {
    return pending
  } finally {
    void halt()
  }
}

async function overridden<T>(pending: Promise<T>) {
  try {
    return pending
  } finally {
    return undefined
  }
}

async function joinedBeforeOverride(pending: Promise<void>) {
  try {
    return await pending
  } finally {
    return
  }
}

async function joinedInsideFinally<T>(pending: Promise<T>) {
  try {
    return pending
  } finally {
    await pending
  }
}

async function joinedBeforeRejectingFinally(pending: Promise<void>) {
  try {
    return await pending
  } finally {
    throw 'rejected by finalizer'
  }
}

async function opaqueBeforeFinally<T>(pending: Promise<T>) {
  try {
    finiteHostWork()
    return pending
  } finally {
    await pending
  }
}

declare function finiteHostWork(): void

async function joinOther<T>(_pending: Promise<T>, unrelated: Promise<T>) {
  const { unrelated: job } = { unrelated }
  return await job
}

async function runJoined<T>(pending: () => Promise<T>) {
  const box = { nested: { pending } }
  const { pending: body } = box.nested
  return await body()
}

const retainedJobs: (() => Promise<unknown>)[] = []

async function runJoinedButEscapes<T>(pending: () => Promise<T>) {
  try {
    return await pending()
  } finally {
    retainedJobs.push(pending)
  }
}

function halt(): never {
  throw new Error('the wrapper was never entered')
}

defineComponent({ name: 'shared call joins', requires: [Routes] }, (ctx) => {
  const routes = ctx.use(Routes)

  routes.read('open through an awaited wrapper', async (path) => {
    const pending = open(path, 'r') // wrapped-open
    const wrapper = join(pending)
    const file = await wrapper // awaited-open-wrapper
    await file.close()
    return 'done'
  })

  routes.read('open through return adoption', async (path) => {
    const pending = open(path, 'r') // adopted-open
    const wrapper = adopt(pending)
    const file = await wrapper // awaited-adopted-wrapper
    await file.close()
    return 'done'
  })

  routes.read('sync forwarder returns the existing acquisition promise', async (path) => {
    const pending = open(path, 'r') // forwarded-open
    const wrapper = forward(pending)
    const file = await wrapper // forwarded-open-boundary
    await file?.close()
    return 'done'
  })

  routes.read('sync finalizer overrides the acquisition promise', async (path) => {
    const pending = open(path, 'r') // overwritten-forward-open
    const wrapper = discardedByFinally(pending)
    await wrapper
    return 'done'
  })

  routes.read('sync forwarder returns the existing close promise', async (path) => {
    const file = await open(path, 'r') // forwarded-handle
    const wrapper = file.close() // forwarded-close
    const pending = forward(wrapper)
    await pending // forwarded-close-boundary
    return 'done'
  })

  routes.read('normal finalizer preserves exact return adoption', async (path) => {
    const pending = open(path, 'r') // adopt-finally-open
    const wrapper = unchangedThroughFinally(pending)
    const file = await wrapper // adopt-finally-boundary
    await file?.close()
    return 'done'
  })

  routes.read('selected catch preserves adoption through a normal finalizer', async (path) => {
    const pending = open(path, 'r') // adopt-catch-open
    const wrapper = adoptedAfterCatch(pending)
    const file = await wrapper // adopt-catch-boundary
    await file.close()
    return 'done'
  })

  routes.read('opaque catch cannot prove adoption', async (path) => {
    const pending = open(path, 'r') // opaque-catch-open
    const wrapper = opaqueCatch(pending)
    await wrapper
    return 'done'
  })

  routes.read('opaque finalizer cannot prove return adoption', async (path) => {
    const pending = open(path, 'r') // opaque-finally-open
    const wrapper = opaqueFinally(pending)
    await wrapper
    return 'done'
  })

  routes.read('close through an awaited wrapper', async (path) => {
    const file = await open(path, 'r') // wrapped-close-handle
    const pending = file.close() // wrapped-close
    const wrapper = join(pending)
    await wrapper // awaited-close-wrapper
    return 'done'
  })

  routes.read('close settles before finally replaces the value', async (path) => {
    const file = await open(path, 'r') // override-close-handle
    const pending = file.close() // override-close
    const wrapper = joinedBeforeOverride(pending)
    await wrapper // awaited-override-wrapper
    return 'done'
  })

  routes.read('open settles when its wrapper awaits in finally', async (path) => {
    const pending = open(path, 'r') // joined-in-finally-open
    const wrapper = joinedInsideFinally(pending)
    const file = await wrapper // joined-in-finally-open-boundary
    await file.close()
    return 'done'
  })

  routes.read('close settles when its wrapper awaits in finally', async (path) => {
    const file = await open(path, 'r') // joined-in-finally-handle
    const pending = file.close() // joined-in-finally-close
    const wrapper = joinedInsideFinally(pending)
    await wrapper // joined-in-finally-close-boundary
    return 'done'
  })

  routes.read('close settles before its wrapper rejects in finally', async (path) => {
    const file = await open(path, 'r') // rejecting-finally-handle
    const pending = file.close() // rejecting-finally-close
    const wrapper = joinedBeforeRejectingFinally(pending)
    await wrapper // rejecting-finally-close-boundary
    return 'done'
  })

  routes.read('opaque protected prefix leaves the explicit finalizer wait open', async (path) => {
    const pending = open(path, 'r') // opaque-before-finally-open
    const wrapper = opaqueBeforeFinally(pending)
    await wrapper
    return 'done'
  })

  routes.foreignClose(
    'a same-typed unrelated close result does not join this file',
    async (unrelated) => {
      const file = await open('probe.txt', 'r') // unrelated-close-handle
      const pending = file.close()
      const wrapper = joinOther(pending, unrelated)
      await wrapper
      return 'done'
    },
  )

  routes.read('scope-owned work is joined by a finalizer', async (_value, scope) => {
    // finally-scope-work
    const pending = Promise.resolve().then(() => {
      scope.use(Routes)
      return 'done'
    })
    try {
      return pending
    } finally {
      await Promise.allSettled([pending]) // finally-scope-boundary
    }
  })

  routes.read(
    'retaining a callback during finalization leaves the scoped borrow open',
    async (_value, scope) => {
      // escaped-scope-route
      await runJoinedButEscapes(async () => {
        await Promise.resolve().then(() => scope.use(Routes)) // escaped-scope-work
      })
      return 'done' // escaped-scope-return
    },
  )

  routes.read('callback joined through an immutable own field', async (_value, scope) => {
    await runJoined(async () => {
      // callback-wrapper
      await Promise.resolve().then(() => scope.use(Routes)) // scope-work
    })
    return 'done'
  })

  routes.read('argument throws before wrapper entry', async (path) => {
    const pending = open(path, 'r') // abrupt-open
    const wrapper = join(pending, halt())
    await wrapper
    return 'done'
  })

  routes.read('shadowed wrapper name', async (path) => {
    const join = async (_pending: Promise<FileHandle>) => undefined
    const pending = open(path, 'r') // shadowed-open
    const wrapper = join(pending)
    await wrapper
    return 'done'
  })

  routes.read('return overridden before adoption', async (path) => {
    const pending = open(path, 'r') // overridden-open
    const wrapper = overridden(pending)
    await wrapper
    return 'done'
  })

  routes.foreign('another Promise of a compatible type', async (unrelated) => {
    const pending = open('probe.txt', 'r') // unrelated-open
    const wrapper = joinOther(pending, unrelated)
    await wrapper
    return 'done'
  })

  routes.read('drop the derived wrapper', (path) => {
    const pending = open(path, 'r') // detached-open
    const wrapper = join(pending)
    return 'done' // detached-exit
  })
})
