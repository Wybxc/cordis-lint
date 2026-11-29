import { open as openFile } from 'node:fs/promises'
import { callback, defineComponent, defineService, operation } from 'cordis-safe'
import { archive } from './barrel.ts'
import {
  finishRelease,
  fromOpening,
  joinedAllocation,
  managedArchive,
  nativeArchive,
  type Work,
} from './native.ts'

export const Reports = defineService('warehouse dispatch reports', {
  export: callback<[], Work, string>(),
})
const File = defineService('completed warehouse file', { contents: operation<() => string>() })
export const Ingress = defineComponent({ name: 'report endpoint', exports: [Reports] }, (ctx) => {
  ctx.provide(Reports)
})

const ClosedDecoy = { open: (_path: string, _mode: string) => Promise.resolve('preview') }
type Choice = (completion: Promise<string>) => Promise<string>

export const DirectDiscard = defineComponent(
  { name: 'discard real opening pipeline', requires: [Reports] },
  (ctx) => {
    ctx.use(Reports).export((directWork) => {
      const allocation = openFile(directWork.path, 'r')
      void fromOpening(allocation, directWork)
      return 'queued'
    })
  },
)

export const ReturnJob = defineComponent(
  { name: 'hand exact native completion to owner', requires: [Reports] },
  (ctx) => {
    ctx.use(Reports).export((returnedWork) => {
      return nativeArchive(returnedWork)
    })
  },
)

export const RecordReturn = defineComponent(
  { name: 'own record forwards native completion', requires: [Reports] },
  (ctx) => {
    ctx.use(Reports).export((relatedWork) => {
      const saved = { completion: nativeArchive(relatedWork), summary: 'queued' }
      const { completion } = saved
      return completion
    })
  },
)

export const RecordDecoy = defineComponent(
  { name: 'own record returns unrelated completion', requires: [Reports] },
  (ctx) => {
    ctx.use(Reports).export((unrelatedWork) => {
      const saved = { completion: nativeArchive(unrelatedWork), summary: 'queued' }
      return Promise.resolve(saved.summary)
    })
  },
)

export const ReexportDiscard = defineComponent(
  { name: 'discard authenticated re-exported job', requires: [Reports] },
  (ctx) => {
    ctx.use(Reports).export((aliasWork) => {
      const launch = archive
      void launch(aliasWork)
      return 'queued'
    })
  },
)

export const IgnoredDecoy = defineComponent(
  { name: 'same-name pure preview is not native open', requires: [Reports] },
  (ctx) => {
    ctx.use(Reports).export((decoyWork) => {
      const { open } = ClosedDecoy
      void open(decoyWork.path, 'r')
      return 'preview'
    })
  },
)

export const ManagedDiscard = defineComponent(
  { name: 'framework owns discarded job completion', requires: [Reports], resources: [File] },
  (ctx) => {
    ctx.use(Reports).export((managedWork, scope) => {
      void scope.acquire(File, managedArchive(managedWork))
      return 'queued'
    })
  },
)

export const ExternalHandoff = defineComponent(
  { name: 'host chooses exact or unrelated completion', requires: [Reports] },
  (ctx, handoff: Choice) => {
    ctx.use(Reports).export((externalWork) => {
      return handoff(nativeArchive(externalWork))
    })
  },
)

export const SplitRelease = defineComponent(
  { name: 'joined allocation can have detached release', requires: [Reports] },
  (ctx) => {
    ctx.use(Reports).export(async (splitWork) => {
      const result = await joinedAllocation(splitWork)
      void finishRelease(splitWork, splitWork.file!)
      return result
    })
  },
)

export const components = {
  DirectDiscard,
  ReturnJob,
  RecordReturn,
  RecordDecoy,
  ReexportDiscard,
  IgnoredDecoy,
  ManagedDiscard,
  ExternalHandoff,
  SplitRelease,
}
