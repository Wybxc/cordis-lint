#!/usr/bin/env node
import { randomUUID } from 'node:crypto'
import { chmodSync, copyFileSync, mkdirSync, renameSync, rmSync } from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { parseArgs } from 'node:util'
import { kernelProtocol, rocqRevision, withRocqReference } from './extraction/build-reference.mjs'

const {
  values: { output },
} = parseArgs({ options: { output: { type: 'string' } } })
const filename = process.platform === 'win32' ? 'cordis-rocq.exe' : 'cordis-rocq'
const destination = output
  ? resolve(output)
  : join(fileURLToPath(new URL('./extraction/lib/', import.meta.url)), filename)

await withRocqReference((run, { executable }) => {
  const version = JSON.parse(run('version\n'))
  if (version.protocol !== kernelProtocol || version.revision !== rocqRevision) {
    throw new Error('The native kernel reported an unexpected protocol or Rocq revision.')
  }
  mkdirSync(dirname(destination), { recursive: true })
  const candidate = join(dirname(destination), `.${filename}-${randomUUID()}`)
  try {
    copyFileSync(executable, candidate)
    chmodSync(candidate, 0o755)
    renameSync(candidate, destination)
  } finally {
    rmSync(candidate, { force: true })
  }
  console.log(`Built Rocq ${version.revision} kernel at ${destination}`)
})
