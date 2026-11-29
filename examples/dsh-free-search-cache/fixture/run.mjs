import { spawnSync } from 'node:child_process'
import { mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'

const cache = mkdtempSync(join(tmpdir(), 'cordis-free-search-cache-'))
try {
  // The pinned plugin opens its SQLite database at import time. Let the child
  // exit before removing that database, including on hosts that lock open files.
  const entry = process.argv[2] === 'benchmark' ? './benchmark.mjs' : './compare.mjs'
  const result = spawnSync(process.execPath, [fileURLToPath(new URL(entry, import.meta.url))], {
    env: { ...process.env, RESEARCH_CACHE_DIR: cache },
    stdio: 'inherit',
  })
  if (result.error) throw result.error
  process.exitCode = result.status ?? 1
} finally {
  rmSync(cache, { recursive: true, force: true })
}
