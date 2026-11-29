import { open, type FileHandle } from 'node:fs/promises'

export type Work = {
  path: string
  events: string[]
  opened: PromiseWithResolvers<void>
  read: PromiseWithResolvers<void>
  performed: PromiseWithResolvers<void>
  release: PromiseWithResolvers<void>
  releaseReady: PromiseWithResolvers<void>
  released: PromiseWithResolvers<void>
  file?: FileHandle
}

function hold(work: Work, file: FileHandle) {
  work.file = file
  work.events.push('open')
  work.opened.resolve()
}

async function read(work: Work, file: FileHandle) {
  await work.read.promise
  const contents = await file.readFile('utf8')
  work.events.push('read')
  work.performed.resolve()
  return contents
}

export async function finishRelease(work: Work, file: FileHandle) {
  work.releaseReady.resolve()
  await work.release.promise
  await file.close()
  work.events.push('close')
  work.released.resolve()
}

export async function fromOpening(opening: Promise<FileHandle>, work: Work) {
  const file = await opening
  hold(work, file)
  try {
    return await read(work, file)
  } finally {
    await finishRelease(work, file)
  }
}

export async function nativeArchive(work: Work) {
  const opening = open(work.path, 'r')
  return await fromOpening(opening, work)
}

export async function joinedAllocation(work: Work) {
  const file = await open(work.path, 'r')
  hold(work, file)
  return await read(work, file)
}

export function managedArchive(work: Work) {
  let file: FileHandle
  return {
    async acquire(signal: AbortSignal) {
      signal.throwIfAborted()
      file = await open(work.path, 'r')
      hold(work, file)
      const contents = await read(work, file)
      return { contents: () => contents }
    },
    async release() {
      await finishRelease(work, file)
    },
  }
}
