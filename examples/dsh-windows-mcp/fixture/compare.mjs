import { runManagedUpdaterEvidence } from './managed-evidence.mjs'
import { runPublishedUpdaterBaseline } from './native-updater.mjs'

const native = await runPublishedUpdaterBaseline()
const managed = await runManagedUpdaterEvidence()
console.log(
  JSON.stringify(
    {
      native,
      managed: managed.map(({ summary, trace, probes }) => ({
        ...summary,
        events: trace.length,
        counterfactuals: probes.length,
      })),
    },
    null,
    2,
  ),
)
