import assert from 'node:assert/strict'
import { createRequire } from 'node:module'
import { test } from 'node:test'
import { pathToFileURL } from 'node:url'
import { attachManagedRoutes, managedRoutesService } from '../../examples/existing-cordis/main.mjs'

const fromExample = createRequire(
  new URL('../../examples/existing-cordis/package.json', import.meta.url),
)
const { Context } = await import(pathToFileURL(fromExample.resolve('cordis')).href)

test('native Cordis fiber installs and removes the managed service without touching its sibling', async (context) => {
  const host = new Context()
  let nativeDisposals = 0
  const native = host.use((ctx) => {
    ctx.effect(() => () => {
      nativeDisposals += 1
    })
    ctx.provide('nativeRoute', '/native')
  })
  context.after(() => native.dispose())
  await native
  assert.equal(host.get(managedRoutesService), undefined)

  const managed = attachManagedRoutes(host)
  await managed.fiber
  const service = host.get(managedRoutesService)
  assert.deepEqual(service.read('home'), { kind: 'value', value: '/' })
  assert.deepEqual(service.read('docs'), { kind: 'value', value: '/docs' })
  assert.equal(managed.snapshot().fibers.filter((fiber) => fiber.status === 'active').length, 2)

  await managed.fiber.dispose()
  assert.equal(host.get(managedRoutesService), undefined)
  assert.equal(host.get('nativeRoute'), '/native')
  assert.equal(nativeDisposals, 0)
  assert.deepEqual(managed.snapshot().services, [])
  assert.ok(managed.snapshot().fibers.every((fiber) => fiber.disposed && fiber.status === 'inactive'))
  assert.deepEqual(service.read('docs'), { kind: 'absent' })

  const reinstalled = attachManagedRoutes(host)
  await reinstalled.fiber
  assert.deepEqual(host.get(managedRoutesService).read('docs'), { kind: 'value', value: '/docs' })
  await reinstalled.fiber.dispose()
  assert.equal(host.get(managedRoutesService), undefined)
  assert.equal(host.get('nativeRoute'), '/native')
})
