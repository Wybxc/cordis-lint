import type { FileHandle } from 'node:fs/promises'

export async function prepare(file: FileHandle, fail: boolean) {
  if (fail) throw new TypeError('preparation failed')
  await file.stat()
}

export function bindNext(cell: { next: (file: FileHandle) => Promise<number> }, file: FileHandle) {
  return () => cell.next(file)
}
