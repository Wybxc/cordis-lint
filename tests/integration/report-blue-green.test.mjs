import assert from 'node:assert/strict'
import { createRequire } from 'node:module'
import { test } from 'node:test'
import { pathToFileURL } from 'node:url'
import * as api from 'cordis-safe'
import {
  commands,
  health,
  healthy,
  missing,
  openBlueGreenRouter,
  runManagedBlueGreen,
} from '../../verification/conformance/report-blue-green.mjs'

const fromExample = createRequire(
  new URL('../../examples/existing-cordis/package.json', import.meta.url),
)
const { Context } = await import(pathToFileURL(fromExample.resolve('cordis')).href)

test(
  'native Cordis blue/green wrapper leaves the stable dispatcher pointed at a detached generation',
  { timeout: 15_000 },
  async () => {
    class DuplicateRoute extends Error {}
    const entries = new Map()
    function bareRegister(path, handler) {
      if (entries.has(path)) throw new DuplicateRoute(path)
      entries.set(path, handler)
    }
    const web = { register: bareRegister }
    bareRegister(health, () => healthy.body)
    const stopped = []
    const duplicates = []
    const host = new Context()
    const provider = host.use((ctx) => ctx.provide('reportRouter', web))
    const shells = []
    let http

    function mount(name) {
      let child
      const shell = host.use({
        inject: ['reportRouter'],
        apply(ctx) {
          const sharedWeb = ctx.get('reportRouter')
          const current = new Map()
          sharedWeb.register = (path, handler) => {
            current.set(path, handler)
            bareRegister(path, () => current.get(path)())
          }
          child = ctx.use((inner) => {
            try {
              sharedWeb.register(commands, () => ({ generation: name }))
            } catch (error) {
              if (!(error instanceof DuplicateRoute)) throw error
              duplicates.push(name)
            }
            inner.effect(() => () => {
              stopped.push(name)
            })
          })
        },
      })
      shells.push(shell)
      return { shell, getChild: () => child }
    }

    try {
      await provider
      http = await openBlueGreenRouter((path) => {
        const handler = entries.get(path)
        return handler ? { kind: 'value', value: handler() } : { kind: 'absent' }
      })
      assert.deepEqual(await http.get(commands), missing)
      const blue = mount('blue')
      await blue.shell
      await blue.getChild()
      const originalDispatcher = entries.get(commands)
      const blueResponse = { status: 200, body: { generation: 'blue' } }
      assert.deepEqual(await http.get(commands), blueResponse)

      await blue.shell.dispose()
      assert.deepEqual(stopped, ['blue'])
      assert.equal(entries.get(commands), originalDispatcher)
      assert.deepEqual(await http.get(commands), blueResponse)

      const green = mount('green')
      await green.shell
      await green.getChild()
      assert.deepEqual(duplicates, ['green'])
      assert.equal(entries.get(commands), originalDispatcher)
      assert.deepEqual(await http.get(commands), blueResponse)
      assert.deepEqual(await http.get(health), healthy)
    } finally {
      for (const shell of shells.reverse()) await shell.dispose()
      await provider.dispose()
      await http?.close()
    }
  },
)

test(
  'managed mobile routing hands HTTP traffic to ready SQLite before draining its prior lease',
  { timeout: 15_000 },
  async () => {
    const trace = await runManagedBlueGreen(api)
    assert.ok(trace.length > 0)
  },
)
