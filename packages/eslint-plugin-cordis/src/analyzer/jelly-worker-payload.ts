import { existsSync, realpathSync } from 'node:fs'
import {
  analyzeJelly,
  type JellyEngineRequest,
  type JellyEngineResult,
  type JellyModuleLoad,
  type JellyParsedInput,
} from './jelly-engine.js'
import type { JellyResolverInput } from './jelly-resolver-inputs.js'
import type { WorkerSourceInspection } from './worker-source.js'

export interface JellyWorkerModuleGraph {
  readonly status: 'observed' | 'open'
  readonly inputs: readonly JellyParsedInput[]
  readonly loads: readonly JellyModuleLoad[]
  readonly diagnostics: JellyEngineResult['diagnostics']
}

type PendingWorker = {
  readonly source: WorkerSourceInspection
  readonly graph?: JellyWorkerModuleGraph
}

export type JellyWorkerPayload = WorkerSourceInspection & {
  readonly launch: 'covered' | 'unknown'
  readonly graph?: JellyWorkerModuleGraph
  readonly verdict: 'verified' | 'unknown'
  readonly reason?: string
}

type WorkerAnalysisOptions = Pick<
  JellyEngineRequest,
  'engineDir' | 'baseDir' | 'opaquePackages' | 'timeoutSeconds' | 'memoryLimitMiB'
>

/** Each distinct script is a separate static entry with its own value flow. */
export async function inspectWorkerModuleGraphs(
  sources: readonly WorkerSourceInspection[],
  options: WorkerAnalysisOptions,
) {
  const inputs: JellyParsedInput[] = []
  const resolverInputs: JellyResolverInput[] = []
  const graphs = new Map<string, JellyWorkerModuleGraph>()
  const pending: PendingWorker[] = []
  for (const source of sources) {
    const { entry } = source
    if (entry.status !== 'bound') {
      pending.push({ source })
      continue
    }

    inputs.push({ file: entry.path, canonical: entry.file, sha256: entry.sha256 })
    const key = JSON.stringify([entry.file, entry.sha256])
    let graph = graphs.get(key)
    if (!graph) {
      let observed: JellyEngineResult
      try {
        observed = await analyzeJelly({
          ...options,
          // Worker entry points use their own Node module environment.
          entries: [entry.file],
          observeInputs: true,
          observeModuleLoads: true,
        })
      } catch (cause) {
        if (existsSync(entry.file)) throw cause
        pending.push({ source })
        continue
      }
      const reads = observed.inputs ?? []
      const loads = observed.moduleLoads ?? []
      inputs.push(...reads)
      resolverInputs.push(...(observed.resolverInputs ?? []))
      const captured = new Map(reads.map((input) => [input.canonical, input.sha256]))
      function parsedLoad(load: JellyModuleLoad): boolean {
        if (load.kind === 'builtin') return true
        if (load.kind !== 'resolved') return false
        try {
          return captured.has(realpathSync(load.file))
        } catch {
          return false
        }
      }
      const complete =
        !observed.diagnostics.incomplete &&
        observed.diagnostics.warnings === 0 &&
        captured.get(entry.file) === entry.sha256 &&
        loads.every(parsedLoad)
      graph = {
        status: complete ? 'observed' : 'open',
        inputs: reads,
        loads,
        diagnostics: observed.diagnostics,
      }
      graphs.set(key, graph)
    }
    pending.push({ source, graph })
  }
  return { pending, inputs, resolverInputs }
}

export function refineWorkerPayloads(
  pending: readonly PendingWorker[],
  covered: ReadonlySet<WorkerSourceInspection['source']>,
  current: boolean,
): readonly JellyWorkerPayload[] {
  return pending.map(({ source, graph }) => {
    const launch = current && covered.has(source.source) ? 'covered' : 'unknown'
    const details = { ...source, launch, ...(graph && { graph }) } as const
    if (
      launch === 'covered' &&
      source.readOnly.verdict === 'verified' &&
      graph?.status === 'observed' &&
      graph.inputs.length === 1
    ) {
      return { ...details, verdict: 'verified' }
    }
    const reason = !current
      ? 'The saved application or Worker input changed during Jelly analysis.'
      : source.entry.status !== 'bound'
        ? source.entry.reason
        : launch !== 'covered'
          ? 'The installed Worker driver and private lease did not have exact application coverage.'
          : source.readOnly.verdict !== 'verified'
            ? (('reason' in source.readOnly ? source.readOnly.reason : undefined) ??
              'The authored Worker is outside the closed read-only profile.')
            : 'The single-module Worker proof needs matching parsed input and complete module observations.'
    return { ...details, verdict: 'unknown', reason }
  })
}
