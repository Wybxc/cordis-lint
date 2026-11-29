import { existsSync, readFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { join } from 'node:path'

const freeSearch = 'examples/dsh-free-search-settings/fixture'
const whale = 'examples/dsh-whale-widget/fixture'

/** Check the separate npm fixtures before starting the cold Rocq build. */
export function checkNativeFixtureDependencies(environment = process.env) {
  const checks = []
  if (environment.CORDIS_VERIFY_DSH === '1' || environment.CORDIS_VERIFY_WHALE === '1') {
    checks.push([freeSearch, ' --legacy-peer-deps'])
  }
  if (environment.CORDIS_VERIFY_WHALE === '1') checks.push([whale, ''])
  const commands = []
  for (const [directory, flags] of checks) {
    const fixture = new URL('../' + directory + '/', import.meta.url)
    const manifest = new URL('package.json', fixture)
    const { dependencies } = JSON.parse(readFileSync(manifest, 'utf8'))
    const lookup = createRequire(manifest)
    if (
      Object.keys(dependencies).some(
        (name) =>
          !lookup.resolve.paths(name)?.some((folder) => existsSync(join(folder, name, 'package.json'))),
      )
    ) {
      commands.push(`npm --prefix ${directory} ci --ignore-scripts${flags}`)
    }
  }
  if (commands.length) {
    throw new Error(
      'Install the selected native fixture dependencies before compiling the Rocq reference.\n' +
        commands.join('\n'),
    )
  }
}
