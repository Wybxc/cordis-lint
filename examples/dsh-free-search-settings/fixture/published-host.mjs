import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { appendFile, cp, mkdir, readdir, readFile, symlink, writeFile } from 'node:fs/promises'
import { createRequire } from 'node:module'
import { dirname, join } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { boot, initProfile, readProfilePatches } from '@deepseek-ai/dsh-app-boot'
import { createLaunchEnvironmentSnapshot } from '@deepseek-ai/dsh-launch-environment'

import { namespace, routes } from './managed-routes.ts'
const fixture = dirname(fileURLToPath(import.meta.url))
const require = createRequire(import.meta.url)

export async function publishedBridge(work) {
  const upstream = dirname(require.resolve('dsh-free-search/package.json'))
  const packageCopy = join(work, 'upstream-free-search')
  await cp(upstream, packageCopy, { recursive: true })
  // Keep module and class identities shared with the host profile.
  await symlink(join(fixture, 'node_modules'), join(work, 'node_modules'), 'dir')
  const source = join(packageCopy, 'lib', 'index.js')
  assert.equal(
    createHash('sha256')
      .update(await readFile(source))
      .digest('hex'),
    'fd3d010a13131ffe5700a5fcb97e5a84cf4ac350281364563a26cad76eb66083',
    'Unexpected source for dsh-free-search@0.9.82',
  )
  // Expose the pinned private factory in the temporary copy. All handlers
  // remain the module's original functions. The native baseline is untouched.
  await appendFile(source, '\nexport { makeBridgeRoutes }\n')
  const exported = await import(pathToFileURL(source))
  return {
    makeRoutes: exported.makeBridgeRoutes,
    authRejection: exported.bridgeAuthRejection,
    source,
  }
}

export async function createHost(work, name, managedSource) {
  const directory = join(work, name)
  const patch = join(directory, 'cordis.patch.yml')
  const base = join(directory, 'base.yml')
  initProfile(directory, [])
  const installed = join(fixture, 'node_modules')
  const modules = join(directory, 'node_modules')
  let editorEntry = 'dsh-free-search'
  if (managedSource === undefined) {
    await symlink(installed, modules, 'dir')
  } else {
    await mkdir(modules)
    for (const module of await readdir(installed, { withFileTypes: true })) {
      if (module.isDirectory() && !module.name.startsWith('.')) {
        await symlink(join(installed, module.name), join(modules, module.name), 'dir')
      }
    }
    // A regular named loader entry owns the original plugin Config and
    // persists through ConfigEditor. Cordis Safe owns its route lifecycle.
    editorEntry = 'cordis-managed-settings-entry'
    const entry = join(modules, editorEntry)
    await mkdir(entry)
    await writeFile(
      join(entry, 'package.json'),
      JSON.stringify({
        name: editorEntry,
        version: '0.0.0',
        type: 'module',
        exports: './index.mjs',
      }),
    )
    await writeFile(
      join(entry, 'index.mjs'),
      `export { Config } from ${JSON.stringify(pathToFileURL(managedSource).href)}
export function apply() {}
`,
    )
  }
  const rows = [
    { id: 'settings-editor', name: '@deepseek-ai/dsh-config-editor' },
    { id: 'settings', name: '@deepseek-ai/dsh-settings' },
    {
      id: 'webserver',
      name: '@deepseek-ai/dsh-host-webserver',
      config: { host: '127.0.0.1', port: 0 },
    },
    {
      id: 'credentials',
      name: '@deepseek-ai/dsh-credentials-local',
      config: { path: join(directory, 'credentials.yml'), watch: false },
    },
    { id: 'connection', name: '@deepseek-ai/dsh-client-connection' },
    { id: 'system-prompt', name: '@deepseek-ai/dsh-system-prompt' },
    { id: 'tools', name: '@deepseek-ai/dsh-tools' },
    { id: 'native-tool-executor', name: '@deepseek-ai/dsh-tool-executor-native' },
    {
      id: 'web',
      name: '@deepseek-ai/dsh-web',
      config: { searchProvider: 'ddg', fetchProvider: 'fs-quality-fetch' },
    },
    { id: namespace, name: editorEntry, config: { promptLanguage: 'en' } },
  ]
  await writeFile(base, '[]\n')
  await writeFile(patch, JSON.stringify([{ insert: rows }]) + '\n')
  const profile = {
    name: 'web',
    dir: directory,
    patchPath: patch,
    installAnchor: fixture,
    cwd: directory,
    home: work,
    startedBundles: [],
    overlays: [],
    telemetryDisabledEnv: '1',
  }
  const root = await boot('dsh', base, readProfilePatches('dsh', profile), (ctx) => {
    ctx.provide('profileContext', profile)
    ctx.provide('launchEnvironment', createLaunchEnvironmentSnapshot([]))
  })
  try {
    await root.plugin({
      inject: ['webServer', 'connection'],
      apply(ctx) {
        return ctx.effect(() =>
          ctx.webServer.registerFallback((request, response) => {
            if (ctx.connection.authorizeIndex(request, response)) response.writeHead(200).end('Fixture')
          }),
        )
      },
    })
    const origin = root.webServer.getOrigin()
    const authentication = await fetch(root.connection.authenticatedUrl(origin), { redirect: 'manual' })
    assert.equal(authentication.status, 303)
    const cookie = authentication.headers
      .getSetCookie()
      .map((value) => value.split(';')[0])
      .join('; ')
    assert.ok(cookie)
    return {
      root,
      patch,
      manifest: join(directory, 'package.json'),
      request(name, input = {}) {
        const { method = 'POST', body = '{}', signedIn = true } = input
        return fetch(new URL(routes[name], origin), {
          method,
          headers: { ...(signedIn && { cookie }), 'content-type': 'application/json' },
          ...(method === 'POST' && { body }),
          redirect: 'manual',
        })
      },
      entry(id) {
        const entry = [...root.loader.entries()].find((entry) => entry.options.id === id)
        assert.ok(entry, 'Expected Loader entry ' + id)
        return entry
      },
      close: () => root.fiber.dispose(),
    }
  } catch (error) {
    await root.fiber.dispose()
    throw error
  }
}

export function mountManagedIngress(host, managed, authRejection) {
  const listener = host.root.webServer
  return host.root.plugin((ctx) => {
    for (const path of Object.values(routes)) {
      ctx.effect(() =>
        listener.register({
          kind: 'exact',
          path,
          handler(request, response) {
            const status = authRejection(request, host.root.connection)
            if (status === undefined) return managed.dispatch(path, request, response)
            const error =
              status === 401 || status === 403
                ? 'host authentication required'
                : 'bridge admission unavailable'
            response
              .writeHead(status, {
                'content-type': 'application/json; charset=utf-8',
                'referrer-policy': 'no-referrer',
              })
              .end(JSON.stringify({ error }))
          },
        }),
      )
    }
  })
}
