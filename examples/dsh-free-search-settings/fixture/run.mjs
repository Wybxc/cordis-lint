import { spawnSync } from 'node:child_process'
import { mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'

const work = mkdtempSync(join(tmpdir(), 'cordis-free-search-settings-'))
try {
  const scenario = process.argv[2] === 'coupled' ? './coupled.mjs' : './compare.mjs'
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
    },
    stdio: 'inherit',
  })
  if (result.error) throw result.error
  process.exitCode = result.status ?? 1
} finally {
  rmSync(work, { recursive: true, force: true })
}
