import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { cpSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import {
  authenticatePublishedWindowsMcp,
  observeCancellation,
  publishedWindowsMcpRoot,
} from './native-updater.mjs'

const afterProbe = '      const order = mirrorOrder(lastProbe);'
const mirrorLoop = '      for (const mirror of order) {'
const updaterFile = 'lib/updater.js'
const guard = (state) =>
  `if (${state}.phase !== "installing") return { ok: false, error: "cancelled", view: view() };`

function replaceOnce(source, anchor, replacement) {
  assert.notEqual(source.indexOf(anchor), -1, 'Expected a published source anchor.')
  assert.equal(source.indexOf(anchor), source.lastIndexOf(anchor), 'The anchor must be unique.')
  return source.replace(anchor, replacement)
}

const variants = {
  original: {
    probeFence: false,
    activeFence: false,
    edit: (source) => source,
  },
  loopGuard: {
    probeFence: true,
    activeFence: true,
    edit: (source) =>
      replaceOnce(source, mirrorLoop, mirrorLoop + '\n        ' + guard('installState')),
  },
  unrelatedGuard: {
    probeFence: false,
    activeFence: false,
    edit: (source) =>
      replaceOnce(
        source,
        mirrorLoop,
        '      const unrelatedInstallState = { phase: "installing" };\n' +
          mirrorLoop +
          '\n        ' +
          guard('unrelatedInstallState'),
      ),
  },
  probeOnly: {
    probeFence: true,
    activeFence: false,
    edit: (source) =>
      replaceOnce(source, afterProbe, '      ' + guard('installState') + '\n' + afterProbe),
  },
  opaqueMutation: {
    probeFence: true,
    activeFence: true,
    edit: (source) =>
      replaceOnce(
        source,
        mirrorLoop,
        mirrorLoop +
          '\n        options.inspectInstallState?.(installState);\n        ' +
          guard('installState'),
      ),
  },
}

/** Run an observer against disposable copies of the authenticated package. */
export async function withPublishedCancellationControls(use) {
  const installed = publishedWindowsMcpRoot()
  authenticatePublishedWindowsMcp(installed)
  const scratch = realpathSync(mkdtempSync(join(tmpdir(), 'cordis-wmcp-cancellation-controls-')))
  try {
    const roots = Object.fromEntries(
      Object.entries(variants).map(([name, { edit }]) => {
        const root = join(scratch, name)
        cpSync(installed, root, { recursive: true })
        const updater = join(root, updaterFile)
        if (name === 'original') authenticatePublishedWindowsMcp(root)
        else writeFileSync(updater, edit(readFileSync(updater, 'utf8')))
        return [name, root]
      }),
    )
    return await use(roots)
  } finally {
    rmSync(scratch, { recursive: true, force: true })
  }
}

export function runPublishedCancellationControls() {
  assert.ok(
    process.platform === 'linux' || process.platform === 'darwin',
    'The local controlled worker comparison uses POSIX signal delivery.',
  )
  return withPublishedCancellationControls(async (roots) => {
    const result = {}
    for (const [name, { probeFence, activeFence }] of Object.entries(variants)) {
      const updater = join(roots[name], updaterFile)
      const { createUpdater } = await import(pathToFileURL(updater).href)
      const sourceSha256 = createHash('sha256').update(readFileSync(updater)).digest('hex')
      const observedPhases = []
      // The source sees an opaque callback with mutable state. The runtime
      // control supplies a cooperative observer that only records phases.
      const inspectInstallState = ({ phase }) => observedPhases.push(phase)
      const cancelledDuringProbe = await observeCancellation(createUpdater, true, {
        expectFence: probeFence,
        inspectInstallState,
      })
      const cancelledDuringActiveChild = await observeCancellation(createUpdater, false, {
        expectFence: activeFence,
        inspectInstallState,
      })
      assert.deepEqual(
        observedPhases,
        name === 'opaqueMutation' ? ['cancelled', 'installing', 'cancelled'] : [],
      )
      result[name] = { sourceSha256, cancelledDuringProbe, cancelledDuringActiveChild, observedPhases }
    }
    return result
  })
}

if (process.argv[1] && realpathSync(process.argv[1]) === fileURLToPath(import.meta.url)) {
  console.log(JSON.stringify(await runPublishedCancellationControls(), null, 2))
}
