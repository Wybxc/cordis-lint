import { open, type FileHandle } from 'node:fs/promises'
import { bindNext, prepare } from './prepare.js'

export async function execute(
  path: string,
  signal: AbortSignal,
  next: (file: FileHandle) => Promise<number>,
  fail: boolean,
) {
  const file = await open(path, 'r')
  try {
    const task = prepare(file, fail)
    await task
    signal.throwIfAborted()
    const invoke = bindNext({ next }, file)
    return await invoke()
  } catch (error) {
    throw error
  } finally {
    await file.close()
  }
}

export async function repeated(
  path: string,
  signal: AbortSignal,
  next: (file: FileHandle) => Promise<number>,
  count: number,
) {
  const file = await open(path, 'r')
  try {
    for (let i = 0; i < count; i++) {
      await prepare(file, false)
      await next(file)
    }
    return signal.aborted
  } finally {
    void file.close()
  }
}
