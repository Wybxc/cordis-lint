import * as api from 'cordis-safe'
import { runCorpusContinuationEvidence } from './deployment-evidence.mjs'

const includeTraces = process.argv.includes('--traces')
const { observations, controls } = await runCorpusContinuationEvidence(api)
const summarize = (entries) =>
  entries.map(({ trace, ...entry }) => (includeTraces ? { ...entry, trace } : entry))
process.stdout.write(
  JSON.stringify(
    {
      evidence: 'observed-controlled-deployment',
      observations: summarize(observations),
      controls: summarize(controls),
    },
    null,
    2,
  ) + '\n',
)
