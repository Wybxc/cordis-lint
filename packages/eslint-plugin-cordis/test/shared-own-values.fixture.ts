import { open, type FileHandle } from 'node:fs/promises'
import { callback, defineComponent, defineService, executable, orderedContinuations } from 'cordis-safe'

const Routes = defineService('routes', { read: callback<[string], string, string>() })
const Pipeline = defineService('pipeline', {
  run: executable<[], string, string>(orderedContinuations()),
})
declare function substitute(): Promise<FileHandle>

defineComponent({ name: 'file routes', requires: [Routes] }, (ctx) => {
  const routes = ctx.use(Routes)

  routes.read('open promise', async (path) => {
    const pending = open(path, 'r') // open-task
    const box = { nested: { pending } }
    const { pending: saved } = box.nested
    const file = await saved // open-join
    await file.close()
    return 'done'
  })

  routes.read('close promise', async (path) => {
    const file = await open(path, 'r') // close-handle
    const box = { nested: { file } }
    const alias = box
    const { file: same } = alias.nested
    try {
      return await same.readFile('utf8')
    } finally {
      const pending = same.close() // close-task
      const closing = { nested: { pending } }
      const { pending: saved } = closing.nested
      await saved // close-join
    }
  })

  routes.read('getter in release', async (path) => {
    const file = await open(path, 'r') // getter-handle
    const pending = file.close()
    const box = {
      nested: {
        get pending() {
          void pending
          return Promise.resolve()
        },
      },
    }
    const { pending: saved } = box.nested
    await saved
    return 'done'
  })

  routes.read('optional in work', async (path) => {
    const pending = open(path, 'r') // optional-open
    const box = { nested: { pending } }
    const file = await box.nested?.pending
    await file.close()
    return 'done'
  })

  routes.read('absent field in work', async (path) => {
    const pending = open(path, 'r') // absent-open
    const box: { nested: { pending: Promise<FileHandle>; missing?: Promise<FileHandle> } } = {
      nested: { pending },
    }
    const { missing: saved } = box.nested
    await saved
    return 'done'
  })

  routes.read('write through another data alias', async (path) => {
    const pending = open(path, 'r') // overwritten-open
    const box = { nested: { pending } }
    const child = box.nested
    child.pending = substitute()
    const { pending: saved } = box.nested
    const file = await saved
    await file.close()
    return 'done'
  })

  routes.read('shadowed handle', async (path) => {
    const file = await open(path, 'r') // original-handle
    try {
      return 'done'
    } finally {
      const file = await open(path, 'r') // shadow-handle
      await file.close() // shadow-close
    }
  })
})

defineComponent({ name: 'ordered routes', requires: [Pipeline] }, (ctx) => {
  ctx.use(Pipeline).run({ key: 'affine' }, (_value, next) => {
    // retained-next
    const box = { nested: { next } }
    const alias = box
    const { next: saved } = alias.nested
    return saved()
  })
  ctx.use(Pipeline).run({ key: 'getter' }, (_value, next) => {
    // getter-next
    const box = {
      nested: {
        get next() {
          return next
        },
      },
    }
    return box.nested.next()
  })
})
