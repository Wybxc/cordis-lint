import { createRuntime, definePlan } from '@cordis-lint/runtime'

const pluginPlan = definePlan({
  components: {
    host: {
      requires: [],
      provides: ['tools'],
      program: [{ op: 'provide', key: 'tools' }],
      reactions: { attach: { cases: { audit: 'audit', metrics: 'metrics' } } },
    },
    audit: {
      requires: ['tools'],
      provides: [],
      program: [{ op: 'put', key: 'tools', slot: 'audit', value: { command: 'list-changes' } }],
    },
    metrics: {
      requires: ['tools'],
      provides: [],
      program: [{ op: 'put', key: 'tools', slot: 'metrics', value: { command: 'report-latency' } }],
    },
  },
})

const runtime = createRuntime(pluginPlan)
const host = runtime.install('host')
runtime.settle()
const audit = runtime.react(host, 'attach', 'audit')
runtime.react(host, 'attach', 'metrics')
runtime.settle()
console.log(JSON.stringify(runtime.snapshot().services))
runtime.dispose(audit)
runtime.settle()
console.log(JSON.stringify(runtime.snapshot().services))
