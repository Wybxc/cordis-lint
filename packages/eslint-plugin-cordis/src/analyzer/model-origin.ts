import { readFileSync, realpathSync } from 'node:fs'
import { createRequire } from 'node:module'
import { dirname, isAbsolute, relative, resolve, sep } from 'node:path'

export const PLAN_PACKAGE = 'cordis-safe'

let installedRoot: string | undefined

function installedPackageRoot(): string {
  if (installedRoot) return installedRoot
  let directory = dirname(realpathSync(createRequire(import.meta.url).resolve(PLAN_PACKAGE)))
  for (;;) {
    try {
      const manifest = JSON.parse(readFileSync(resolve(directory, 'package.json'), 'utf8')) as {
        name?: unknown
      }
      if (manifest.name === PLAN_PACKAGE) {
        installedRoot = directory
        return directory
      }
    } catch (error) {
      if ((error as NodeJS.ErrnoException).code !== 'ENOENT') throw error
    }
    const parent = dirname(directory)
    if (parent === directory) throw new Error('cannot locate the installed ' + PLAN_PACKAGE)
    directory = parent
  }
}

export function inInstalledPackage(file: string): boolean {
  try {
    const path = relative(installedPackageRoot(), realpathSync(file))
    return path !== '..' && !path.startsWith('..' + sep) && !isAbsolute(path)
  } catch {
    return false
  }
}
