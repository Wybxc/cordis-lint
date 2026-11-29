import { spawnSync } from 'node:child_process'
import { existsSync, mkdtempSync, readFileSync, realpathSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'

export function runFixture(
  test,
  { traceChronological = false, observeRecovery = false, observeRecoveryPremises = false } = {},
) {
  if (observeRecoveryPremises && (!observeRecovery || test !== 'settings')) {
    throw new TypeError('Recovery premises require the isolated settings recovery observation.')
  }
  const work = mkdtempSync(join(tmpdir(), 'cordis-free-search-settings-'))
  try {
    const scenario =
      test === 'whale'
        ? '../../dsh-whale-widget/fixture/held-widget.mjs'
        : test === 'coupled'
          ? './coupled.mjs'
          : './compare.mjs'
    const chronologyFile = traceChronological ? join(work, 'chronology.json') : undefined
    const recoveryFile = observeRecovery ? join(work, 'recovery.json') : undefined
    const child = [process.execPath, fileURLToPath(new URL(scenario, import.meta.url))]
    const network = [
      '(version 1)',
      '(allow default)',
      '(deny network*)',
      '(allow network-bind (local ip "localhost:*"))',
      '(allow network-inbound (local ip "localhost:*"))',
      '(allow network-outbound (remote ip "localhost:*"))',
    ].join(' ')
    const launch =
      process.platform === 'darwin'
        ? ['/usr/bin/sandbox-exec', '-p', network, ...child]
        : process.platform === 'linux'
          ? [
              'unshare',
              '--user',
              '--map-root-user',
              '--net',
              '--',
              'sh',
              '-c',
              'ip link set lo up && exec "$@"',
              'cordis-settings',
              ...child,
            ]
          : undefined
    if (!launch) throw new Error('Run this fixture on macOS or Linux with loopback isolation.')
    const [command, ...args] = launch
    const result = spawnSync(command, args, {
      env: {
        PATH: '/usr/sbin:/usr/bin:/sbin:/bin',
        HOME: work,
        TMPDIR: work,
        XDG_CONFIG_HOME: join(work, 'config'),
        XDG_DATA_HOME: join(work, 'data'),
        XDG_CACHE_HOME: join(work, 'xdg-cache'),
        DSH_HOME: work,
        RESEARCH_CACHE_DIR: join(work, 'cache'),
        DSH_FREE_SEARCH_DEFAULT: 'bing',
        DSH_TELEMETRY_DISABLED: '1',
        ...(chronologyFile && { CORDIS_DSH_CHRONOLOGY: chronologyFile }),
        ...(recoveryFile && { CORDIS_DSH_RECOVERY: recoveryFile }),
        ...(observeRecoveryPremises && { CORDIS_DSH_RECOVERY_PREMISES: '1' }),
      },
      ...((test === 'whale' || observeRecovery) && { timeout: 60_000, killSignal: 'SIGKILL' }),
      ...(observeRecovery ? { encoding: 'utf8' } : { stdio: 'inherit' }),
    })
    if (observeRecovery && (result.error || result.status !== 0)) {
      process.stderr.write(result.stdout ?? '')
      process.stderr.write(result.stderr ?? '')
    }
    if (result.error) throw result.error
    const status = result.status ?? 1
    const chronology =
      status === 0 && chronologyFile ? JSON.parse(readFileSync(chronologyFile, 'utf8')) : undefined
    const recovery =
      status === 0 && recoveryFile ? JSON.parse(readFileSync(recoveryFile, 'utf8')) : undefined
    return { status, chronology, ...(observeRecovery && { recovery }) }
  } finally {
    rmSync(work, { recursive: true, force: true })
  }
}

const entry = process.argv[1]
if (entry && existsSync(entry) && realpathSync(entry) === fileURLToPath(import.meta.url)) {
  process.exitCode = runFixture(process.argv[2]).status
}
