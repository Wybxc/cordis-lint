import { open, type FileHandle } from 'node:fs/promises'
import { callback, defineComponent, defineService, operation } from 'cordis-safe'

type Work = {
  primary: string
  other: string
  opened: PromiseWithResolvers<number>
  decoy: PromiseWithResolvers<number>
  atRelease: PromiseWithResolvers<void>
  release: PromiseWithResolvers<void>
  fail: boolean
  lateRead?: Promise<{ bytesRead: number }>
  closeFromHost: (file: FileHandle) => Promise<void>
}

export const Reports = defineService('release proof report endpoint', {
  load: callback<[], Work, string>(),
})
const Lease = defineService('report file', { read: operation<() => Promise<string>>() })
export const Ingress = defineComponent({ name: 'report ingress', exports: [Reports] }, (ctx) => {
  ctx.provide(Reports)
})

export const AwaitAlias = defineComponent(
  { name: 'await exact handle alias', requires: [Reports] },
  (ctx) => {
    ctx.use(Reports).load(async (joinedWork) => {
      const file = await open(joinedWork.primary, 'r')
      joinedWork.opened.resolve(file.fd)
      const same = file
      joinedWork.lateRead = same.read(Buffer.alloc(1), 0, 1, 0)
      await same.close()
      return 'joined'
    })
  },
)

export const DropClose = defineComponent(
  { name: 'drop pending native close', requires: [Reports] },
  (ctx) => {
    ctx.use(Reports).load(async (detachedWork) => {
      const file = await open(detachedWork.primary, 'r')
      detachedWork.opened.resolve(file.fd)
      detachedWork.lateRead = file.read(Buffer.alloc(1), 0, 1, 0)
      void file.close()
      return 'detached'
    })
  },
)

export const WrongHandle = defineComponent(
  { name: 'close another real file', requires: [Reports] },
  (ctx) => {
    ctx.use(Reports).load(async (wrongWork) => {
      const file = await open(wrongWork.primary, 'r')
      wrongWork.opened.resolve(file.fd)
      const other = await open(wrongWork.other, 'r')
      wrongWork.decoy.resolve(other.fd)
      const result = await file.readFile('utf8')
      await other.close()
      return result
    })
  },
)

export const FinallyClose = defineComponent(
  { name: 'same file finally', requires: [Reports] },
  (ctx) => {
    ctx.use(Reports).load(async (finallyWork) => {
      const file = await open(finallyWork.primary, 'r')
      finallyWork.opened.resolve(file.fd)
      try {
        const text = await file.readFile('utf8')
        if (finallyWork.fail) throw new Error('report body failed')
        return text
      } finally {
        finallyWork.atRelease.resolve()
        await finallyWork.release.promise
        await file.close()
      }
    })
  },
)

export const SkipOnThrow = defineComponent(
  { name: 'exception can bypass close', requires: [Reports] },
  (ctx) => {
    ctx.use(Reports).load(async (skippedWork) => {
      const file = await open(skippedWork.primary, 'r')
      skippedWork.opened.resolve(file.fd)
      const text = await file.readFile('utf8')
      if (skippedWork.fail) throw new Error('report body failed')
      await file.close()
      return text
    })
  },
)

export const HostClose = defineComponent(
  { name: 'external release contract', requires: [Reports] },
  (ctx) => {
    ctx.use(Reports).load(async (contractWork) => {
      const file = await open(contractWork.primary, 'r')
      contractWork.opened.resolve(file.fd)
      const result = await file.readFile('utf8')
      await contractWork.closeFromHost(file)
      return result
    })
  },
)

export const ManagedClose = defineComponent(
  { name: 'framework holds FileHandle until release', requires: [Reports], resources: [Lease] },
  (ctx) => {
    ctx.use(Reports).load(async (managedWork, scope) => {
      let file: FileHandle
      const lease = await scope.acquire(Lease, {
        async acquire(signal) {
          signal.throwIfAborted()
          file = await open(managedWork.primary, 'r')
          managedWork.opened.resolve(file.fd)
          return { read: () => file.readFile('utf8') }
        },
        async release() {
          managedWork.atRelease.resolve()
          await managedWork.release.promise
          await file.close()
        },
      })
      return await lease.read()
    })
  },
)

export const components = {
  AwaitAlias,
  DropClose,
  WrongHandle,
  FinallyClose,
  SkipOnThrow,
  HostClose,
  ManagedClose,
}
