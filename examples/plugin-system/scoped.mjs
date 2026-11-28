import { readFileSync } from 'node:fs'
import { createScopedRuntime, defineScopedPlan } from 'cordis-safe'

const input = JSON.parse(readFileSync(new URL('./scoped.json', import.meta.url), 'utf8'))
const runtime = createScopedRuntime(defineScopedPlan(input))

function display() {
  console.log({
    selection: runtime.selectExport('remote'),
    provider: runtime.read('remote', 'provider'),
    command: runtime.read('remote', 'list'),
  })
}

const primary = runtime.install('primary')
runtime.install('commands')
runtime.settle()
display()

runtime.install('fallback')
runtime.settle()
display()

runtime.dispose(primary)
runtime.settle()
display()
