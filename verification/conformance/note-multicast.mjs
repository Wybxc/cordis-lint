import assert from 'node:assert/strict'
import { runNoteMulticastEvidence } from '../../evaluation/jelly-lifecycle/multicast-entry.mjs'

export async function runNoteMulticastReplayEvidence() {
  const { trace, summary } = await runNoteMulticastEvidence()
  const [beforeClose, afterClose] = summary.routes.map(({ route }) => trace[route])
  const { close, ack } = summary.retirement
  const owner = trace[close].generation
  const heldCall = trace.find(
    (event) => event.kind === 'call' && event.request === beforeClose.request && event.owner === owner,
  )
  const laterSelection = trace.find(
    (event) => event.kind === 'select' && event.request === afterClose.request,
  )
  const laterCall = trace.find((event) => event.kind === 'call' && event.request === afterClose.request)
  assert.ok(heldCall && laterSelection && laterCall)
  assert.ok(heldCall.pins.includes(beforeClose.generation))
  assert.ok(!laterSelection.registrations.includes(heldCall.registration))

  return {
    trace,
    note: 'Notebook HTTP and SQLite multicast while one subscriber retires',
    probes: [
      {
        index: trace.indexOf(heldCall),
        event: {
          ...heldCall,
          pins: heldCall.pins.filter((pin) => pin !== beforeClose.generation),
        },
        reason: 'omit the pinned SQLite generation from an admitted listener',
      },
      {
        index: trace.indexOf(laterSelection),
        event: {
          ...laterSelection,
          registrations: [...laterSelection.registrations, heldCall.registration],
        },
        reason: 'select the retired subscription for a new delivery on the same SQLite generation',
      },
      {
        index: trace.indexOf(laterCall),
        event: {
          ...laterCall,
          owner,
          registration: heldCall.registration,
          pins: heldCall.pins,
        },
        reason: 'admit a stale subscription instead of the selected listener',
      },
      {
        index: close + 1,
        event: trace[ack],
        reason: 'acknowledge a retired listener while its earlier delivery is still running',
      },
    ],
  }
}
