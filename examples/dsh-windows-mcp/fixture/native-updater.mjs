import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { createHash } from 'node:crypto'
import { mkdtempSync, readFileSync, realpathSync, rmSync } from 'node:fs'
import { createRequire } from 'node:module'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { createInterface } from 'node:readline'
import { fileURLToPath, pathToFileURL } from 'node:url'

const require = createRequire(import.meta.url)
export const workerPath = fileURLToPath(new URL('./worker.mjs', import.meta.url))
const pkg = 'dsh-windows-mcp'
const version = '0.2.11'
const requested = '0.8.8'

const authored = {
  'index.js': 'af6c11d10e20b576815db67abbc3ac09c8913203ebac282290682f05588f17c4',
  'updater.js': 'e2fa83d0ae3f5479b87b821c90ddbe1932a31b454f64d174f13365f78bdefacd',
  'dependency.js': '73d9640e54981a1ed4a2a4d7b44a68d12ff62555b6f162ab225a1f146148e673',
  'mirrors.js': 'ba21e40e26292734d9f8924593145240463dd66849f2bc48b78fef424dbb324f',
  'installs.js': '22503d7f944a8b3fd12de8695034ea096dd3a5c4aa621df079242e00f199d571',
  'processes.js': '33605bc1cebe05666de4bcda447e3bfd203a5422fa177104f0e22570905c51b0',
  'pypi.js': '43de574a579669410409f375697254ae3d77c495631397d45f486fef5ecd92f1',
}

export function publishedWindowsMcpRoot() {
  return dirname(realpathSync(require.resolve(pkg + '/package.json')))
}

export function authenticatePublishedWindowsMcp(directory) {
  const manifest = JSON.parse(readFileSync(join(directory, 'package.json'), 'utf8'))
  assert.equal(manifest.name, pkg)
  assert.equal(manifest.version, version)
  for (const [file, expected] of Object.entries(authored)) {
    const actual = createHash('sha256')
      .update(readFileSync(join(directory, 'lib', file)))
      .digest('hex')
    assert.equal(actual, expected, 'Unexpected published source for lib/' + file)
  }
}

async function bounded(promise, waitFor) {
  let timer
  try {
    return await Promise.race([
      promise,
      new Promise((_, reject) => {
        timer = setTimeout(() => reject(new Error('Timed out waiting for ' + waitFor)), 5_000)
      }),
    ])
  } finally {
    clearTimeout(timer)
  }
}

function launchWorker(home, label, onLine) {
  const child = spawn(process.execPath, [workerPath, label], {
    cwd: home,
    env: {},
    stdio: 'pipe',
    shell: false,
    windowsHide: true,
  })
  child.stdin.on('error', () => {})
  child.stdout.on('data', onLine)
  child.stderr.on('data', onLine)
  const messages = createInterface({ input: child.stdout, crlfDelay: Infinity })
  const phases = new Map(['ready', 'term', 'finish'].map((name) => [name, Promise.withResolvers()]))
  let failure
  child.on('error', (cause) => (failure = cause))
  messages.on('line', (line) => {
    try {
      const message = JSON.parse(line)
      phases.get(message.phase)?.resolve(message)
    } catch (error) {
      failure = error
    }
  })
  let closed = false
  const done = new Promise((resolve) => {
    child.once('close', (code, signal) => {
      closed = true
      messages.close()
      resolve({ pid: child.pid, code, signal })
    })
  })
  return {
    child,
    get closed() {
      return closed
    },
    done,
    async reached(phase) {
      const message = await bounded(phases.get(phase).promise, label + ' ' + phase)
      assert.ifError(failure)
      assert.deepEqual(message, { phase, label, pid: child.pid })
      assert.ok(Number.isSafeInteger(child.pid))
      return message.pid
    },
    async finish(command) {
      child.stdin.end(command + '\n')
      await this.reached('finish')
      const exit = await bounded(done, label + ' close')
      assert.deepEqual(exit, { pid: child.pid, code: 7, signal: null })
      return exit
    },
  }
}

export async function observeCancellation(
  createUpdater,
  duringProbe,
  { expectFence = false, inspectInstallState } = {},
) {
  const home = mkdtempSync(join(tmpdir(), 'cordis-dsh-windows-updater-'))
  const labels = duringProbe ? ['probe-late'] : ['active-cancel-first', 'active-cancel-retry']
  const enteredProbe = Promise.withResolvers()
  const releaseProbe = Promise.withResolvers()
  const launched = labels.map(() => Promise.withResolvers())
  const workers = []
  let closing = false
  const updater = createUpdater({
    home,
    inspectInstallState,
    resolver(name) {
      assert.equal(name, 'uv')
      return process.execPath
    },
    listProcesses: () => [],
    async probe() {
      enteredProbe.resolve()
      await releaseProbe.promise
      return { ranked: ['ustc', 'pypi'], results: [] }
    },
    readIndex() {
      assert.fail('The fixture cannot query a package index.')
    },
    writeBridge() {
      assert.fail('The fixture cannot activate a bridge.')
    },
    spawnInstall({ uv, spec, indexUrl, onLine }) {
      const index = workers.length
      if (closing || index >= labels.length) throw new Error('Fixture process limit reached.')
      assert.equal(uv, process.execPath)
      assert.equal(spec, 'windows-mcp@' + requested)
      const worker = launchWorker(home, labels[index], onLine)
      workers.push(worker)
      launched[index].resolve({ worker, indexUrl })
      return { child: worker.child }
    },
  })

  const install = updater.installVersion(requested)
  async function requireNoMoreAttempts(index) {
    await bounded(
      Promise.race([
        install,
        launched[index].promise.then(() => assert.fail('The cancellation guard launched a child.')),
      ]),
      'cancellation without another child',
    )
    assert.equal(workers.length, index)
  }

  try {
    await bounded(enteredProbe.promise, 'published mirror probe')
    let result
    if (duringProbe) {
      assert.equal(workers.length, 0)
      const cancelled = updater.cancel()
      assert.equal(cancelled.cancelled, true)
      assert.equal(cancelled.state.install.phase, 'cancelled')
      releaseProbe.resolve()
      result = {
        cancelled: cancelled.cancelled,
        phaseAtCancelReply: cancelled.state.install.phase,
        childrenBeforeCancel: 0,
      }
      if (expectFence) {
        await requireNoMoreAttempts(0)
      } else {
        const { worker, indexUrl } = await bounded(launched[0].promise, 'late attempt after cancel')
        const pid = await worker.reached('ready')
        const phaseAtLateLaunch = updater.view().install.phase
        assert.equal(phaseAtLateLaunch, 'cancelled')
        const exit = await worker.finish('finish-fatal')
        result.late = { pid, indexUrl, phaseAtLaunch: phaseAtLateLaunch, exit }
      }
    } else {
      releaseProbe.resolve()
      const first = await bounded(launched[0].promise, 'first install attempt')
      const firstPid = await first.worker.reached('ready')
      const cancelled = updater.cancel()
      assert.equal(cancelled.cancelled, true)
      assert.equal(cancelled.state.install.phase, 'cancelled')
      await first.worker.reached('term')
      assert.equal(first.worker.closed, false)
      assert.equal(process.kill(firstPid, 0), true)
      assert.equal(workers.length, 1)
      const firstExit = await first.worker.finish('finish')
      result = {
        cancelled: cancelled.cancelled,
        phaseAtCancelReply: cancelled.state.install.phase,
        first: { pid: firstPid, indexUrl: first.indexUrl, aliveAfterCancel: true, exit: firstExit },
      }
      if (expectFence) {
        await requireNoMoreAttempts(1)
      } else {
        const retry = await bounded(launched[1].promise, 'retry after cancelling the first child')
        const retryPid = await retry.worker.reached('ready')
        assert.notEqual(retryPid, firstPid)
        assert.notEqual(retry.indexUrl, first.indexUrl)
        const phaseAtRetryLaunch = updater.view().install.phase
        assert.equal(phaseAtRetryLaunch, 'cancelled')
        assert.equal(process.kill(retryPid, 0), true)
        const retryExit = await retry.worker.finish('finish-fatal')
        result.retry = {
          pid: retryPid,
          indexUrl: retry.indexUrl,
          phaseAtLaunch: phaseAtRetryLaunch,
          exit: retryExit,
        }
      }
    }
    const outcome = await bounded(install, 'published updater completion')
    assert.equal(outcome.ok, false)
    assert.equal(outcome.view.install.phase, expectFence ? 'cancelled' : 'failed')
    assert.equal(outcome.view.versions.active, null)
    for (const { child, closed } of workers) {
      assert.equal(closed, true)
      assert.ok(child.stdin.destroyed && child.stdout.destroyed && child.stderr.destroyed)
      assert.throws(() => process.kill(child.pid, 0), { code: 'ESRCH' })
    }
    return { ...result, settledPhase: outcome.view.install.phase, workersClosed: true }
  } finally {
    closing = true
    releaseProbe.resolve()
    try {
      for (const { child, closed } of workers) if (!closed) child.kill('SIGKILL')
      await Promise.all(workers.map(({ done }) => bounded(done, 'fixture child reaping')))
      await bounded(install, 'fixture updater shutdown')
    } finally {
      rmSync(home, { recursive: true, force: true })
    }
  }
}

/** Run the published JavaScript with local worker and offline probe seams. */
export async function runPublishedUpdaterBaseline() {
  assert.ok(
    process.platform === 'darwin' || process.platform === 'linux',
    'The local controlled worker comparison uses POSIX signal delivery.',
  )
  const directory = publishedWindowsMcpRoot()
  authenticatePublishedWindowsMcp(directory)
  const { createUpdater } = await import(pathToFileURL(join(directory, 'lib', 'updater.js')).href)
  return {
    package: { name: pkg, version, sha256: authored },
    cancelledDuringProbe: await observeCancellation(createUpdater, true),
    cancelledDuringActiveChild: await observeCancellation(createUpdater, false),
  }
}

if (process.argv[1] && realpathSync(process.argv[1]) === fileURLToPath(import.meta.url)) {
  console.log(JSON.stringify(await runPublishedUpdaterBaseline(), null, 2))
}
