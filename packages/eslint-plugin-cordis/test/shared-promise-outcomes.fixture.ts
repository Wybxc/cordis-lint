import { open, type FileHandle } from 'node:fs/promises'
import { callback, defineComponent, defineService, operation } from 'cordis-safe'

const Routes = defineService('promise outcomes', {
  read: callback<[string], string, string>(),
  foreign: callback<[string], Promise<FileHandle>, string>(),
})
const File = defineService('file operations', {
  stat: operation<() => ReturnType<FileHandle['stat']>>(),
})

defineComponent({ name: 'promise owner', requires: [Routes], resources: [File] }, (ctx) => {
  const routes = ctx.use(Routes)
  routes.read('native receiver through an own field', async (path) => {
    const pending = open(path, 'r') // then-open
    const box = { nested: { pending } }
    const { pending: source } = box.nested
    const derived = source.then((file) => file)
    const result = { derived }
    const file = await result.derived // joined-then
    await file.close()
    return 'done'
  })

  routes.read('all settles after the only possible rejecting dependency', async (path) => {
    const pending = open(path, 'r') // all-open
    const derived = pending.then((file) => file)
    const aggregate = Promise.all([pending, derived, Promise.resolve(1)])
    const [file] = await aggregate // joined-all
    await file.close()
    return 'done'
  })

  routes.read('allSettled closes despite an independent rejection', async (path) => {
    const file = await open(path, 'r') // settled-handle
    const pending = file.close() // settled-close
    const aggregate = Promise.allSettled([pending, Promise.reject('early')])
    await aggregate // joined-all-settled
    return 'done'
  })

  routes.read('both rejecting branches depend on the same close', async (path) => {
    const file = await open(path, 'r') // shared-branches-handle
    const original = file.close() // shared-branches-close
    const first = original.then(() => 0)
    const second = original.then(() => 1)
    await Promise.all([first, second]) // joined-branches
    return 'done'
  })

  routes.read('private release keeps the original close obligation', async (path, scope) => {
    const lease = await scope.acquire(File, {
      async acquire() {
        const file = await open(path, 'r') // driver-handle
        return { file, stat: () => file.stat() }
      },
      async release(lease) {
        const pending = lease.file.close() // driver-close
        const derived = pending.then(() => undefined)
        const aggregate = Promise.all([derived, 0])
        await aggregate // joined-driver
      },
    })
    await lease.stat()
    return 'done'
  })

  routes.read('allSettled keeps the source-owned scope borrow', async (_value, scope) => {
    // scope-settled-work
    const pending = Promise.resolve().then(() => {
      scope.use(Routes)
    })
    await Promise.allSettled([pending, Promise.reject('early')]) // scope-settled-join
    return 'done'
  })

  routes.read(
    'all leaves scope work completion open after independent rejection',
    async (_value, scope) => {
      // scope-fail-fast-work
      const pending = Promise.resolve().then(() => {
        scope.use(Routes)
      })
      await Promise.all([pending, Promise.reject('early')])
      return 'done'
    },
  )

  routes.read('all with independent rejection', async (path) => {
    const file = await open(path, 'r') // fail-fast-handle
    const pending = file.close()
    await Promise.all([pending, Promise.reject('early')])
    return 'done'
  })

  routes.read('all can fail before open settles', async (path) => {
    const pending = open(path, 'r') // fail-fast-open
    const aggregate = Promise.all([pending, Promise.reject('early')])
    await aggregate
    return 'done'
  })

  routes.foreign('unrelated Promise with the same static type', async (foreign) => {
    const pending = open('probe.txt', 'r') // foreign-open
    const derived = foreign.then((file) => file)
    await derived
    return 'done'
  })

  routes.read('counterfeit method', async (path) => {
    const pretend = {
      then(_body: (handle: FileHandle) => FileHandle) {
        return Promise.resolve(null)
      },
    }
    const pending = open(path, 'r') // counterfeit-then-open
    await pretend.then((file) => file)
    return 'done'
  })

  routes.read('throw while evaluating callback argument', async (path) => {
    const notify = (): ((file: FileHandle) => FileHandle) => {
      throw new Error('not yet registered')
    }
    const pending = open(path, 'r') // abrupt-then-open
    await pending.then(notify())
    return 'done'
  })

  routes.read('shadowed Promise', async (path) => {
    const Promise = {
      allSettled(_items: Promise<FileHandle>[]) {
        return []
      },
    }
    const pending = open(path, 'r') // shadowed-open
    await Promise.allSettled([pending])
    return 'done'
  })

  routes.read('race can observe a different result', async (path) => {
    const pending = open(path, 'r') // race-open
    await Promise.race([pending, Promise.resolve('other')])
    return 'done'
  })

  routes.read('sparse array', async (path) => {
    const pending = open(path, 'r') // sparse-open
    await Promise.allSettled([pending, , 1])
    return 'done'
  })

  routes.read('spread array', async (path) => {
    const pending = open(path, 'r') // spread-open
    await Promise.allSettled([...[], pending])
    return 'done'
  })

  routes.read('mutable array', async (path) => {
    const pending = open(path, 'r') // mutable-open
    const tasks = [pending]
    tasks[0] = Promise.reject('replacement')
    await Promise.allSettled(tasks)
    return 'done'
  })
})
