import { open, type FileHandle } from 'node:fs/promises'
import {
  callback,
  defineComponent,
  defineService,
  executable,
  operation,
  orderedContinuations,
} from 'cordis-safe'

export type Input = Readonly<{ receipt: string }>
export type State = {
  path: string
  entered: ReturnType<typeof Promise.withResolvers<void>>
  resume: ReturnType<typeof Promise.withResolvers<void>>
  actions: string[]
  handle?: FileHandle
  detached?: Promise<string>
}
export const Warehouse = defineService('dispatch and archive', {
  forward: executable<[], Input, string>(orderedContinuations()),
  export: callback<[], State, string>(),
})
export const File = defineService('archive file lease', {
  read: operation<() => Promise<string>>(),
})
export const Host = defineComponent({ name: 'archive ingress', exports: [Warehouse] }, (ctx) => {
  ctx.provide(Warehouse)
})
export const Carrier = defineComponent(
  { name: 'warehouse carrier', requires: [Warehouse] },
  (ctx, shipped: string[]) => {
    ctx.use(Warehouse).forward({ key: 'carrier' }, (input) => {
      shipped.push(input.receipt)
      return value('dispatched:' + input.receipt)
    })
  },
)
export const value = (value: string) => ({ kind: 'value' as const, value })

export function fileDriver(state: State, defer = false) {
  let file: FileHandle
  return {
    async acquire(signal: AbortSignal) {
      signal.throwIfAborted()
      file = await open(state.path, 'r')
      state.handle = file
      state.actions.push('open:managed')
      state.entered.resolve()
      if (defer) await state.resume.promise
      return {
        async read() {
          state.actions.push('read:managed')
          return file.readFile('utf8')
        },
      }
    },
    async release() {
      await file.close()
      state.actions.push('close:managed')
    },
  }
}

export const RawFiles = {
  async acquire(_service: typeof File, state: State) {
    const file = await open(state.path, 'r')
    state.handle = file
    state.actions.push('open:raw')
    state.entered.resolve()
    try {
      await state.resume.promise
      state.actions.push('read:raw')
      return await file.readFile('utf8')
    } finally {
      await file.close()
      state.actions.push('close:raw')
    }
  },
}
