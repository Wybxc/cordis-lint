import assert from 'node:assert/strict'
import { runAgentMulticastEvidence } from '../../evaluation/jelly-lifecycle/agent-multicast-entry.mjs'

export async function runAgentProjectedMulticastReplayEvidence() {
  const { trace, summary } = await runAgentMulticastEvidence()
  const [first, second] = summary.routes.map(({ index }) => trace[index])
  const { owner, close, ack } = summary.retirement
  const held = trace.find(
    ({ kind, request, owner: audience }) =>
      kind === 'call' && request === first.request && audience === owner,
  )
  const registration = trace.find(({ kind, token }) => kind === 'own' && token === held?.registration)
  const selected = trace.find(({ kind, request }) => kind === 'select' && request === second.request)
  const started = trace.find(
    ({ kind, call, action }) =>
      kind === 'invocation' &&
      call === first.caller &&
      action.kind === 'call-start' &&
      action.ticket === first.work,
  )
  assert.ok(held && registration && selected && started)
  const probe = (recorded, event, reason) => ({ index: trace.indexOf(recorded), event, reason })
  return {
    trace,
    summary,
    note: 'Agent Harness projected completion broadcast during independent subscriber retirement',
    probes: [
      probe(
        registration,
        { ...registration, authority: first.authority },
        'use the invocation-only projection to register an Agent completion listener',
      ),
      probe(
        started,
        { ...started, action: { ...started.action, authority: registration.authority } },
        'begin an Agent completion call with the activation-only projection',
      ),
      probe(
        first,
        { ...first, caller: summary.routes[0].parent },
        'replace the admitted turn scope with its parent while retaining its local work ticket',
      ),
      probe(
        held,
        { ...held, pins: held.pins.filter((generation) => generation !== first.generation) },
        'omit the Agent Tools generation from the retiring listener pins',
      ),
      probe(
        selected,
        { ...selected, registrations: [...selected.registrations, held.registration] },
        'admit the retired projection subscriber to a fresh broadcast on the same Tools generation',
      ),
      {
        index: close + 1,
        event: trace[ack],
        reason: 'acknowledge the old projected invocation immediately after its owner closes',
      },
    ],
  }
}
