import { inInstalledPackage } from './model-origin.js'

const contracts = {
  'node-child-process': {
    module: 'cordis-safe/process',
    source: 'process-resource',
    resource: 'ProcessResource',
    factory: 'processDriver',
    label: 'process driver',
    maximumArguments: 3,
    evidence: {
      kind: 'node-child-process',
      completion: 'successful-release-observes-direct-child-close',
      assumption: 'standard-node-child-process-intrinsics',
    },
  },
  'node-worker-thread': {
    module: 'cordis-safe/worker',
    source: 'worker-resource',
    resource: 'WorkerResource',
    factory: 'workerDriver',
    label: 'Worker driver',
    maximumArguments: 2,
    evidence: {
      kind: 'node-worker-thread',
      completion: 'successful-release-observes-worker-exit',
      assumption: 'standard-node-worker-thread-intrinsics',
    },
  },
} as const

export type BuiltInNodeResourceKind = keyof typeof contracts
export type BuiltInNodeResource = (typeof contracts)[BuiltInNodeResourceKind]
export type BuiltInNodeResourceEvidence = BuiltInNodeResource['evidence']
export const builtInNodeResources: readonly BuiltInNodeResource[] = Object.values(contracts)

export function builtInNodeResource(kind: BuiltInNodeResourceKind): BuiltInNodeResource {
  return contracts[kind]
}

export function installedResourceFile(
  file: string,
  resource: BuiltInNodeResource,
  extensions: readonly string[],
): boolean {
  const [directory, name] = file.split(/[/\\]/u).slice(-2)
  return (
    directory === 'effects' &&
    extensions.some((extension) => name === resource.source + extension) &&
    inInstalledPackage(file)
  )
}
