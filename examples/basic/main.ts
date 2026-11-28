import { createRuntime } from '@cordis-lint/runtime'
import { plan } from './plan.js'

const runtime = createRuntime(plan)
runtime.install('catalog')
const docs = runtime.install('docs')
runtime.settle()
console.log(runtime.read('catalog', 'docs'))
runtime.dispose(docs)
runtime.settle()
console.log(runtime.read('catalog', 'docs'))
