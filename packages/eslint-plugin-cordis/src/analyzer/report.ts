import type { NativeCancellationSlice } from './native-cancellation.js'
import { diagnosticCode, type Diagnostic } from 'cordis-safe'
import type { BuiltInNodeResourceEvidence, BuiltInNodeResourceKind } from './built-in-node-resource.js'
import type { ContinuationOpenPremise, ContinuationStopReason } from './effects-continuation.js'
import type { NativeFinding } from './native.ts'
import type { NativeRecoveryEvidence } from './native-recovery.js'
import type { NativeRollbackEvidence } from './native-rollback.js'

const sourceCodes = {
  ROCQ_IMPORT: 'CL2001',
  ROCQ_DECLARATION: 'CL2002',
  ROCQ_LITERAL: 'CL2003',
  ROCQ_NO_PLAN: 'CL2004',
  NO_ANALYSIS_SOURCE: 'CL2005',
  TYPESCRIPT_SOURCE: 'CL2006',
  ROCQ_TYPES: 'CL2007',
  RENDER_UNVERIFIED: 'CL5001',
  RENDER_HOST_EFFECT: 'CL5002',
  RENDER_GLOBAL_WRITE: 'CL5003',
  ELABORATION_UNSUPPORTED: 'CL5101',
  ELABORATION_CONSTRUCTION: 'CL5102',
  EFFECTS_INCOMPLETE: 'CL6000',
  EFFECTS_ASYNC_ACTIVATION: 'CL6001',
  EFFECTS_SCOPE_ESCAPE: 'CL6002',
  EFFECTS_AMBIENT: 'CL6003',
  EFFECTS_STARTUP_AUTHORITY: 'CL6004',
  EFFECTS_DERIVATION_AUTHORITY: 'CL6005',
  EFFECTS_MODULE_INITIALIZATION: 'CL6006',
  EFFECTS_CONTINUATION_REUSE: 'CL6007',
  EFFECTS_DETACHED_INVOCATION: 'CL6008',
  EFFECTS_DETACHED_FILE_WORK: 'CL6009',
  EFFECTS_NATIVE_FILE_RELEASE: 'CL6010',
  EFFECTS_NATIVE_FILE_HANDOFF: 'CL6011',
  EFFECTS_JELLY_HANDOFF_COVERAGE: 'CL6012',
  EFFECTS_JELLY_PUBLICATION_COVERAGE: 'CL6013',
  EFFECTS_JELLY_REACTION_COVERAGE: 'CL6014',
  EFFECTS_JELLY_STARTUP_COVERAGE: 'CL6015',
  EFFECTS_JELLY_TIMER_COVERAGE: 'CL6016',
  EFFECTS_NATIVE_RESOURCE_HANDOFF: 'CL6017',
  EFFECTS_JELLY_RESOURCE_HANDOFF: 'CL6018',
  EFFECTS_JELLY_SNAPSHOT: 'CL6019',
  EFFECTS_JELLY_UNPROVEN: 'CL6020',
  EFFECTS_JELLY_MIDDLEWARE_COVERAGE: 'CL6021',
  EFFECTS_JELLY_MULTICAST_COVERAGE: 'CL6022',
  EFFECTS_JELLY_ENGINE_INCOMPLETE: 'CL6023',
  EFFECTS_RESOURCE_DRIVER_CONTRACT: 'CL6024',
  EFFECTS_JELLY_RESOURCE_DRIVER_COVERAGE: 'CL6025',
  EFFECTS_JELLY_WORKER_PAYLOAD: 'CL6026',
  EFFECTS_RESOURCE_RELEASE_COMPLETION: 'CL6027',
} as const

export const sourceDiagnosticCatalog: Readonly<Record<string, { title: string; description: string }>> =
  {
    CL2001: {
      title: 'Unresolved plan constructor',
      description:
        'The plan constructor must be a direct value import from the installed Cordis model.',
    },
    CL2002: {
      title: 'Open plan declaration',
      description:
        'Use a top-level const initialized by a direct call to definePlan with one inline argument.',
    },
    CL2003: {
      title: 'Non-literal plan data',
      description:
        'Plan source uses inline JSON data with explicit properties and no executable expressions.',
    },
    CL2004: {
      title: 'No recognized plan',
      description: 'The analyzer has no closed Cordis plan declaration to check in the given source.',
    },
    CL2005: {
      title: 'Source outside the TypeScript program',
      description:
        'The analyzer needs the source and its bindings from the same TypeScript compiler program.',
    },
    CL2006: {
      title: 'TypeScript source error',
      description: 'TypeScript reported a compilation error before the project could be admitted.',
    },
    CL2007: {
      title: 'Missing TypeScript parser services',
      description:
        'Configure the ESLint TypeScript parser with projectService, project or an explicit TypeScript Program.',
    },
    CL2099: {
      title: 'Unknown source diagnostic',
      description: 'The analysis reported an unrecognized source condition.',
    },
    CL5001: {
      title: 'Unverified component elaboration',
      description:
        'The render needs separate evidence of termination, purity and permitted inputs. Admission checks its generated lifecycle plan.',
    },
    CL5002: {
      title: 'Ambient process effect in a component render',
      description:
        'Record a managed operation or name a resource driver to acquire and release the effect.',
    },
    CL5003: {
      title: 'Ambient global write in a component render',
      description: 'Represent the state change as a managed contribution or an owned resource.',
    },
    CL5101: {
      title: 'Unsupported bounded elaboration',
      description:
        'The selected declaration graph uses an operation outside the interpreter or exceeds an evaluation limit.',
    },
    CL5102: {
      title: 'Component construction refused',
      description: 'The interpreted construction failed the shared model contract.',
    },
    CL6000: {
      title: 'Incomplete direct effect coverage',
      description:
        'The source audit cannot establish every effect and lifetime of ordinary TypeScript.',
    },
    CL6001: {
      title: 'Asynchronous activation',
      description:
        'Keep activation synchronous. Put asynchronous business work in a registered handler.',
    },
    CL6002: {
      title: 'Effect scope escapes its lifetime',
      description: 'Acquire authority in the callback scope that owns the work and cleanup.',
    },
    CL6003: {
      title: 'Ambient host effect',
      description: 'Route this host effect through an owned resource or an explicit service contract.',
    },
    CL6004: {
      title: 'Startup observation exceeds declared authority',
      description: 'Read a published member through an exact dependency declared for this component.',
    },
    CL6005: {
      title: 'Derivation exceeds declared authority',
      description:
        'Watch a permitted data member through an exact dependency and publish an operation service declared by the component.',
    },
    CL6006: {
      title: 'Module initialization needs separate effect evidence',
      description:
        'The direct callback audit encountered a host effect during module initialization. Establish its lifecycle ownership separately.',
    },
    CL6007: {
      title: 'Ordered continuation reused',
      description: 'Call each ordered continuation at most once along a single invocation path.',
    },
    CL6008: {
      title: 'Invocation capability retained by a detached callback',
      description:
        'Join the work in the handler or start it with the invocation’s managed withScope capability.',
    },
    CL6009: {
      title: 'Native file acquisition detached from invocation completion',
      description:
        'Join the native file task from the handler or use a managed resource driver with an awaited release.',
    },
    CL6010: {
      title: 'Native file release does not join the acquired handle',
      description:
        'Join the close of the exact acquired FileHandle at the callback or driver boundary.',
    },
    CL6011: {
      title: 'Driver abandons an acquired handle before ownership transfer',
      description:
        'Close the exact FileHandle on paths that fail after open and before the managed lease is returned.',
    },
    CL6012: {
      title: 'Incomplete Jelly coverage for a native file handoff',
      description:
        'The selected handoff needs coverage of its authenticated resource call and its applicable fulfillment path before it can be certified with Jelly.',
    },
    CL6013: {
      title: 'Incomplete Jelly coverage for a publication lease',
      description:
        'Establish exact source ownership, the derivation builder, the lease body, and the members of its private operation table.',
    },
    CL6014: {
      title: 'Incomplete Jelly coverage for a reaction attachment',
      description:
        'Establish both handle routes and the declared child for each authored reaction caller.',
    },
    CL6015: {
      title: 'Incomplete Jelly coverage for startup ownership',
      description:
        'Establish the exact startup callback, driver acquisition, release route and service staging sites.',
    },
    CL6016: {
      title: 'Incomplete Jelly coverage for a managed timer',
      description:
        'Establish the exact timer callback and the provider routes reached through its admitted scope.',
    },
    CL6017: {
      title: 'Driver abandons a native resource before transfer',
      description:
        'Release the acquired resource if the driver fails before handing its lease to the runtime.',
    },
    CL6018: {
      title: 'Incomplete Jelly coverage for a native resource handoff',
      description:
        'Establish the exact owning startup, the paired driver and lease, and the exceptional compensation call.',
    },
    CL6019: {
      title: 'Jelly evidence belongs to a different compiler snapshot',
      description:
        'Save the affected project inputs and refresh the prepared Jelly ESLint configuration.',
    },
    CL6020: {
      title: 'Lifecycle obligation remains unknown',
      description:
        'The available source and candidate evidence cannot establish this selected obligation.',
    },
    CL6021: {
      title: 'Incomplete Jelly coverage for an ordered middleware route',
      description:
        'Establish the exact registration operands, the first invocation, and the authored successor routes within the selected plan.',
    },
    CL6022: {
      title: 'Incomplete Jelly coverage for a multicast route',
      description:
        'Establish the exact listener registration and dispatch separately. Registration alone does not admit a listener.',
    },
    CL6023: {
      title: 'Jelly analysis did not complete',
      description:
        'Strict checks require complete candidate analysis. Check the reported limit or engine issue before relying on candidate coverage.',
    },
    CL6024: {
      title: 'The managed resource driver contract is unproved',
      description:
        'Use the matching installed driver for the resource token or establish the custom driver contract separately.',
    },
    CL6025: {
      title: 'Incomplete Jelly coverage for an installed resource driver',
      description:
        'Check the selected program entry and dependency resolution for the installed factory, acquire callback, and private lease transfer.',
    },
    CL6026: {
      title: 'Worker payload needs separate effect evidence',
      description:
        'The read-only Worker profile requires an exact installed launch and matching source and module observations for the Worker entry.',
    },
    CL6027: {
      title: 'Managed driver leaves release work detached',
      description:
        'Await or return the Promise from the acquired lease method so its settlement belongs to the runtime’s retirement.',
    },
  }

export function sourceDiagnosticCode(rawCode: string): string {
  if (/^TS[0-9]+$/.test(rawCode)) return sourceCodes.TYPESCRIPT_SOURCE
  return Object.hasOwn(sourceCodes, rawCode)
    ? sourceCodes[rawCode as keyof typeof sourceCodes]
    : 'CL2099'
}

const nativeRules = {
  CL4000: {
    rule: 'native-audit-scope',
    title: 'Native lifecycle coverage is partial',
    description:
      'This audit identifies supported lifecycle migration cases. Native application behavior requires separate deployment evidence.',
  },
  CL4001: {
    rule: 'native-service-snapshot',
    title: 'Service read without a declared dependency',
    description:
      'A startup service lookup can miss a late provider or keep an obsolete view. Declare the dependency through Cordis injection or a managed plan.',
  },
  CL4002: {
    rule: 'native-listener-ownership',
    title: 'Process listener without established lifecycle ownership',
    description:
      'Give the installing fiber an exact removal for this listener, or acquire it with a managed resource driver.',
  },
  CL4003: {
    rule: 'native-context-setup-guard',
    title: 'Context identity guard can skip lifecycle setup on reentry',
    description:
      'If a dependency restart reuses the Context and retires registrations, run the required setup for the replacement episode even when the Context was previously recorded.',
  },
  CL4004: {
    rule: 'native-late-cleanup-enrollment',
    title: 'Cleanup is enrolled after an interruptible native effect',
    description:
      'On the identified setup path, an intervening native effect can throw after insertion and before the exact cleanup is enrolled.',
  },
  CL4005: {
    rule: 'native-post-cancellation-attempt',
    title: 'Post-suspension attempt needs a cancellation guard',
    description:
      'The selected native source path resumes toward another attempt without rechecking the same lifecycle state. Host admission and actual resource acquisition require separate evidence.',
  },
} as const

export const nativeDiagnosticCatalog: Readonly<Record<string, { title: string; description: string }>> =
  nativeRules

export type AnalysisVerdict = 'admitted' | 'refused' | 'unknown'

export interface AnalysisLocation {
  readonly file?: string
  readonly line?: number
  readonly column?: number
  readonly endLine?: number
  readonly endColumn?: number
}

export interface AnalysisDiagnostic extends Diagnostic, AnalysisLocation {
  readonly stableCode: string
  readonly subject?: string
  readonly category: 'refusal' | 'unknown' | 'finding'
}

export type PlanChecker = 'checkPlan' | 'checkScopedPlan'

type PlanEvidence =
  | { readonly kind: 'model-checker'; readonly checker: PlanChecker }
  | { readonly kind: 'front-end-refusal' }
  | { readonly kind: 'unsupported-source' }

type NativeEvidence = { readonly kind: 'native-audit' }
type ElaborationEvidence =
  | { readonly kind: 'unverified-elaboration' }
  | { readonly kind: 'ambient-effect'; readonly operation: 'process' | 'global-write' }

type ContinuationAttemptLocation = {
  readonly site: AnalysisLocation
  readonly via: readonly AnalysisLocation[]
}

type DirectEffectEvidence =
  | {
      readonly kind: 'direct-effect-source'
      readonly effectUpperBound?: number
      readonly effectLimit?: number
      readonly unknownReason?: ContinuationStopReason
      readonly continuationCandidate?: {
        readonly attempts: readonly [ContinuationAttemptLocation, ContinuationAttemptLocation]
        readonly openPremises: readonly ContinuationOpenPremise[]
      }
      readonly runtimeGate?:
        | 'synchronous-activation'
        | 'one-shot-continuation'
        | 'revoked-capability'
        | 'activation-effect-limit'
        | 'derivation-lease-limit'
        | 'startup-observation'
        | 'derivation-observation'
        | 'invocation-work-ownership'
    }
  | {
      readonly kind: 'static-effect-proof'
      readonly fragment:
        | 'return-convention'
        | 'closed-callback'
        | 'call-local-continuation'
        | 'compositional-affine-continuation'
        | 'declared-startup-observation'
        | 'declared-derivation-observation'
      readonly effectUpperBound?: number
      readonly continuationUpperBound?: 0 | 1
      readonly helperCalls?: number
      readonly effectLimit?: number
      readonly assumption?: 'standard-promise-intrinsics'
    }
  | {
      readonly kind: 'direct-effect-witness'
      readonly property:
        | 'one-shot-continuation'
        | 'detached-invocation-authority'
        | 'host-lifecycle-wait'
        | 'host-reaction'
        | 'activation-return'
      readonly sites: readonly AnalysisLocation[]
      readonly assumption?: 'standard-scheduler-intrinsics' | 'standard-promise-intrinsics'
    }

type BuiltInResourceDriverEvidence = BuiltInNodeResourceEvidence & {
  readonly factory: AnalysisLocation
}

type ResourceDriverContractEvidence = {
  readonly kind: 'unproved-resource-driver'
  readonly contract: BuiltInNodeResourceKind
  readonly driver: AnalysisLocation
}

type ResourceReleaseCompletionEvidence = {
  readonly kind: 'resource-release-completion'
  readonly disposition: 'joined' | 'detached' | 'unresolved'
  readonly scopeCall: AnalysisLocation
  readonly acquireEntry: AnalysisLocation
  readonly releaseEntry: AnalysisLocation
  readonly boundary: AnalysisLocation
  readonly site?: AnalysisLocation
  readonly operation?: AnalysisLocation
  readonly factory?: AnalysisLocation
  readonly assumptions?: readonly (
    | 'standard-js-intrinsics'
    | 'standard-promise-intrinsics'
    | 'stable-own-lease-method'
    | 'release-site-reached'
  )[]
}

type AsyncOwnershipEvidence = {
  readonly kind: 'async-work-ownership'
  readonly ownership:
    'framework-child' | 'framework-publication' | 'framework-resource' | 'source-joined'
  readonly admission: 'conditional-on-success'
  readonly site: AnalysisLocation
  readonly helpers: readonly AnalysisLocation[]
  readonly builtInDriver?: BuiltInResourceDriverEvidence
  readonly assumption?: 'standard-scheduler-intrinsics'
  readonly promiseAssumption?: 'standard-promise-intrinsics'
  readonly boundary?: AnalysisLocation
}

type NativeFileWorkEvidence = {
  readonly kind: 'native-file-work'
  readonly operation: 'node:fs/promises.open'
  readonly completion: 'joined' | 'detached' | 'unresolved'
  readonly site: AnalysisLocation
  readonly boundary: AnalysisLocation
  readonly helpers: readonly AnalysisLocation[]
  readonly assumption: 'standard-node-file-intrinsics'
  readonly promiseAssumption?: 'standard-promise-intrinsics'
}

type NativeFileReleaseEvidence = {
  readonly kind: 'native-file-release'
  readonly ownership: 'source' | 'managed-driver'
  readonly disposition:
    'joined-close' | 'detached-close' | 'wrong-handle' | 'missing-close' | 'unresolved'
  readonly acquisition: AnalysisLocation
  readonly boundary: AnalysisLocation
  readonly helpers: readonly AnalysisLocation[]
  readonly close?: AnalysisLocation
  readonly otherAcquisition?: AnalysisLocation
  readonly assumption: 'standard-node-file-intrinsics'
  readonly physicalClose?: 'if-close-fulfills'
  readonly promiseAssumption?: 'standard-promise-intrinsics'
}

type NativeFileHandoffEvidence = {
  readonly kind: 'native-file-handoff'
  readonly acquisition: AnalysisLocation
  readonly acquireCall: AnalysisLocation
  readonly releaseCall: AnalysisLocation
  readonly scopeCall: AnalysisLocation
  readonly factory: AnalysisLocation
  readonly assumptions: readonly ['standard-node-file-intrinsics', 'standard-js-intrinsics']
} & (
  | {
      readonly disposition: 'protected-transfer'
      readonly protectedSetup: AnalysisLocation
      readonly compensation: AnalysisLocation
      readonly transfer: AnalysisLocation
      readonly release: AnalysisLocation
      readonly releaseEntry: AnalysisLocation
    }
  | {
      readonly disposition: 'abandoned-before-transfer'
      readonly boundary: AnalysisLocation
      readonly thrown: AnalysisLocation
    }
  | {
      readonly disposition: 'unresolved'
      readonly boundary: AnalysisLocation
    }
)

type NativeResourceHandoffEvidence = {
  readonly kind: 'native-resource-handoff'
  readonly contract: 'node-sqlite-database-sync'
  readonly acquisition: AnalysisLocation
  readonly acquireEntry: AnalysisLocation
  readonly releaseEntry: AnalysisLocation
  readonly scopeCall: AnalysisLocation
  readonly boundary: AnalysisLocation
  readonly assumptions: readonly [
    'standard-node-sqlite-intrinsics',
    'standard-js-intrinsics',
    'non-thenable-fresh-lease-record',
  ]
} & (
  | {
      readonly disposition: 'protected-transfer'
      readonly lease: AnalysisLocation
      readonly compensation: AnalysisLocation
      readonly transfer: AnalysisLocation
      readonly release: AnalysisLocation
    }
  | { readonly disposition: 'abandoned-before-transfer' | 'unresolved' }
)

type ManagedStagedRollbackEvidence = {
  readonly kind: 'managed-staged-rollback'
  readonly activation: AnalysisLocation
  readonly registration: AnalysisLocation
  readonly acquisition: AnalysisLocation
  readonly driver: AnalysisLocation
  readonly driverBody: AnalysisLocation
  readonly premises: readonly [
    'registration-admitted',
    'acquisition-driver-threw',
    'failed-episode-cleaned',
  ]
}

type HostContractEvidence = {
  readonly kind: 'host-contract'
  readonly site: AnalysisLocation
  readonly configurationPath: readonly string[]
  readonly completion: 'awaited' | 'returned' | 'discarded' | 'opaque'
  readonly contracts: readonly ('host-completion' | 'borrow-no-retention')[]
  readonly borrowed: readonly AnalysisLocation[]
}

type ModuleInitializationEvidence = {
  readonly kind: 'module-initialization-effect'
  readonly operation: string
}

type ReactionSourceRouteEvidence = {
  readonly kind: 'reaction-source-route'
  readonly coveredSlots: number
  readonly requiredSlots: number
} & (
  | {
      readonly conditionalOn: 'runtime-admits-exact-endpoints'
      readonly premises: readonly [
        'exact-cordis-api',
        'selected-source-site-reached',
        'runtime-admits-exact-endpoints',
      ]
    }
  | { readonly missing: 'source' | 'reaction-owner' | 'reaction-subject' | 'reaction-activation' }
)

type StartupSourceRouteEvidence = {
  readonly kind: 'startup-source-route'
  readonly coveredSlots: number
  readonly requiredSlots: number
} & (
  | {
      readonly conditionalOn: 'runtime-admits-exact-startup'
      readonly assumptions: readonly [
        'exact-cordis-api',
        'non-thenable-fresh-startup-lease',
        'standard-promise-semantics',
      ]
    }
  | {
      readonly missing:
        'source' | 'startup-task' | 'startup-acquire' | 'startup-release' | 'startup-provision'
    }
)

export type AnalysisEvidence =
  | StartupSourceRouteEvidence
  | ReactionSourceRouteEvidence
  | PlanEvidence
  | NativeEvidence
  | NativeRollbackEvidence
  | ElaborationEvidence
  | DirectEffectEvidence
  | AsyncOwnershipEvidence
  | ResourceDriverContractEvidence
  | ManagedStagedRollbackEvidence
  | HostContractEvidence
  | ModuleInitializationEvidence

interface PlanObligation extends AnalysisLocation {
  readonly kind: 'plan-admission'
  readonly verdict: 'verified' | 'refuted' | 'unknown'
  readonly evidence: PlanEvidence
}

interface NativeObligation extends AnalysisLocation {
  readonly kind: 'native-lifecycle'
  readonly verdict: 'unknown'
  readonly evidence: NativeEvidence
}

interface NativeRecoveryObligation extends AnalysisLocation {
  readonly kind: 'native-recovery'
  readonly verdict: 'unknown'
  readonly evidence: NativeRecoveryEvidence
}

interface NativeRollbackObligation extends AnalysisLocation {
  readonly kind: 'native-rollback'
  readonly verdict: 'unknown'
  readonly evidence: NativeRollbackEvidence
}

interface NativeCancellationObligation extends AnalysisLocation {
  readonly kind: 'native-cancellation'
  readonly verdict: 'unknown'
  readonly evidence: NativeCancellationSlice
}

interface ElaborationObligation extends AnalysisLocation {
  readonly kind: 'effect-elaboration'
  readonly verdict: 'refuted' | 'unknown'
  readonly evidence: ElaborationEvidence
}

export interface DirectEffectObligation extends AnalysisLocation {
  readonly kind: 'direct-effects'
  readonly phase:
    | 'activation'
    | 'handler'
    | 'operation'
    | 'local-scope'
    | 'startup-scope'
    | 'derivation-scope'
    | 'publication-scope'
  readonly check:
    | 'synchronous-activation'
    | 'scope-lifetime'
    | 'managed-effects'
    | 'bounded-effects'
    | 'startup-read-authority'
    | 'derivation-authority'
    | 'ordered-continuation'
    | 'async-work-ownership'
    | 'resource-driver-contract'
    | 'resource-release-completion'
    | 'native-file-release'
    | 'native-file-handoff'
    | 'native-resource-handoff'
    | 'staged-rollback'
  readonly verdict: 'verified' | 'refuted' | 'unknown'
  readonly conditionalOn?:
    | 'admitted-invocation'
    | 'admitted-startup-resource'
    | 'activation-driver-failure'
    | 'native-file-start'
    | 'native-file-opened'
    | 'native-resource-opened'
    | 'managed-file-admitted'
    | 'managed-release-admitted'
  readonly jellyCoverage?:
    | {
        readonly verdict: 'covered'
        readonly conditionalOn?: 'admitted-exact-publication'
        readonly assumptions?: readonly [
          'non-thenable-fresh-operation-record',
          'standard-promise-and-descriptor-semantics',
        ]
      }
    | {
        readonly verdict: 'unknown'
        readonly missing:
          | 'source'
          | 'acquire'
          | 'factory'
          | 'private-release'
          | 'close'
          | 'derivation-build'
          | 'publication-scope'
          | 'publication-operation'
          | 'startup-task'
          | 'startup-acquire'
          | 'startup-release'
          | 'compensation'
      }
  readonly evidence:
    | DirectEffectEvidence
    | AsyncOwnershipEvidence
    | ResourceDriverContractEvidence
    | ResourceReleaseCompletionEvidence
    | NativeFileWorkEvidence
    | NativeFileReleaseEvidence
    | NativeFileHandoffEvidence
    | NativeResourceHandoffEvidence
    | ManagedStagedRollbackEvidence
    | HostContractEvidence
}

export interface ModuleInitializationObligation extends AnalysisLocation {
  readonly kind: 'module-initialization'
  readonly verdict: 'unknown'
  readonly evidence: ModuleInitializationEvidence
}

export interface ReactionAttachmentObligation extends AnalysisLocation {
  readonly kind: 'reaction-attachment'
  readonly verdict: 'verified' | 'unknown'
  readonly evidence: ReactionSourceRouteEvidence
}

type MiddlewareSourceRouteEvidence = {
  readonly kind: 'middleware-source-route'
  readonly coveredSlots: number
  readonly requiredSlots: number
} & (
  | {
      readonly conditionalOn: 'runtime-selects-exact-middleware-plan'
      readonly assumptions: readonly ['exact-cordis-api', 'runtime-admits-exact-dispatch']
    }
  | {
      readonly missing: 'source' | 'middleware-registration' | 'middleware-dispatch' | 'middleware-next'
    }
)

export interface MiddlewareRoutingObligation extends AnalysisLocation {
  readonly kind: 'middleware-routing'
  readonly verdict: 'verified' | 'unknown'
  readonly evidence: MiddlewareSourceRouteEvidence
}

type MulticastSourceRouteEvidence = {
  readonly kind: 'multicast-source-route'
  readonly coveredSlots: number
  readonly requiredSlots: number
} & (
  | {
      readonly conditionalOn: 'runtime-admits-exact-multicast-listeners'
      readonly assumptions: readonly ['exact-cordis-api', 'runtime-admits-exact-multicast-listeners']
    }
  | { readonly missing: 'source' | 'multicast-registration' | 'multicast-dispatch' }
)

export interface MulticastRoutingObligation extends AnalysisLocation {
  readonly kind: 'multicast-routing'
  readonly verdict: 'verified' | 'unknown'
  readonly evidence: MulticastSourceRouteEvidence
}

type TimerSourceRouteEvidence = {
  readonly kind: 'timer-source-route'
  readonly coveredSlots: number
  readonly requiredSlots: number
} & (
  | {
      readonly conditionalOn: 'runtime-admits-exact-timer'
      readonly assumptions: readonly [
        'exact-cordis-api',
        'runtime-validated-timer-delay',
        'runtime-selects-authored-provider',
      ]
    }
  | { readonly missing: 'source' | 'timer-task' | 'timer-operation' }
)

export interface TimerOwnershipObligation extends AnalysisLocation {
  readonly kind: 'timer-ownership'
  readonly verdict: 'verified' | 'unknown'
  readonly evidence: TimerSourceRouteEvidence
}

export interface StartupOwnershipObligation extends AnalysisLocation {
  readonly kind: 'startup-ownership'
  readonly verdict: 'verified' | 'unknown'
  readonly evidence: StartupSourceRouteEvidence
}

export interface WorkerReadOnlyObligation extends AnalysisLocation {
  readonly kind: 'worker-read-only'
  readonly verdict: 'verified' | 'unknown'
  readonly evidence: {
    readonly kind: 'worker-payload-source'
    readonly entry?: string
    readonly sha256?: string
    readonly launch: 'covered' | 'unknown'
    readonly sourceVerdict: 'verified' | 'refuted' | 'unknown'
  }
}

export type AnalysisObligation =
  | WorkerReadOnlyObligation
  | MiddlewareRoutingObligation
  | MulticastRoutingObligation
  | TimerOwnershipObligation
  | StartupOwnershipObligation
  | ReactionAttachmentObligation
  | PlanObligation
  | NativeObligation
  | NativeRecoveryObligation
  | NativeRollbackObligation
  | NativeCancellationObligation
  | ElaborationObligation
  | DirectEffectObligation
  | ModuleInitializationObligation

export interface AnalysisCoverage {
  readonly sources: number
  readonly declarations: number
  readonly checkedDeclarations: number
  readonly verified: number
  readonly refuted: number
  readonly unknown: number
}

export interface SourceOccurrence {
  readonly file: string
  readonly offset: number
  readonly line: number
  readonly column: number
}

export interface StructuralEffectStep {
  readonly op: 'provide' | 'provideAsync' | 'spawn'
  readonly target: SourceOccurrence
  /** A representative call site when equivalent branches use different sites. */
  readonly at: SourceOccurrence
}

export type StructuralWordReceipt = {
  readonly component: SourceOccurrence
  readonly scope: 'normally-returning-activation'
} & (
  | { readonly status: 'exact'; readonly steps: readonly StructuralEffectStep[] }
  | { readonly status: 'unknown'; readonly at: SourceOccurrence; readonly reason: string }
)

export interface AnalysisReport {
  readonly mode?: 'native' | 'effects'
  readonly components?: number
  readonly verdict: AnalysisVerdict
  readonly plans: number
  readonly diagnostics: readonly AnalysisDiagnostic[]
  readonly obligations: readonly AnalysisObligation[]
  readonly structuralWords?: readonly StructuralWordReceipt[]
  readonly coverage: AnalysisCoverage
}

export function sourceIssue(
  raw: Diagnostic,
  category: AnalysisDiagnostic['category'],
  location: AnalysisLocation = {},
): AnalysisDiagnostic {
  return { ...raw, ...location, category, stableCode: sourceDiagnosticCode(raw.code) }
}

export function modelIssue(raw: Diagnostic, location: AnalysisLocation = {}): AnalysisDiagnostic {
  return { ...raw, ...location, category: 'refusal', stableCode: diagnosticCode(raw.code) }
}

export function nativeIssue({
  code,
  message,
  file,
  line,
  column,
  endLine,
  endColumn,
  subject,
}: NativeFinding): AnalysisDiagnostic {
  return {
    file,
    line,
    column,
    endLine,
    endColumn,
    subject,
    code: nativeRules[code].rule,
    stableCode: code,
    category: code === 'CL4005' ? 'unknown' : 'finding',
    path: [],
    message,
  }
}

export function nativeRecoveryObligation(finding: NativeFinding): NativeRecoveryObligation | undefined {
  if (finding.code !== 'CL4003') return
  const { file, line, column, endLine, endColumn, evidence } = finding
  return {
    kind: 'native-recovery',
    verdict: 'unknown',
    file,
    line,
    column,
    endLine,
    endColumn,
    evidence,
  }
}

export function nativeRollbackObligation(finding: NativeFinding): NativeRollbackObligation | undefined {
  if (finding.code !== 'CL4004') return
  const { file, line, column, endLine, endColumn, evidence } = finding
  return {
    kind: 'native-rollback',
    verdict: 'unknown',
    file,
    line,
    column,
    endLine,
    endColumn,
    evidence,
  }
}

export function nativeCancellationObligation(
  finding: NativeFinding,
): NativeCancellationObligation | undefined {
  if (finding.code !== 'CL4005') return
  const { file, line, column, endLine, endColumn, evidence } = finding
  return {
    kind: 'native-cancellation',
    verdict: 'unknown',
    file,
    line,
    column,
    endLine,
    endColumn,
    evidence,
  }
}

export function nativeScope(file: string): {
  diagnostic: AnalysisDiagnostic
  obligation: AnalysisObligation
} {
  return {
    diagnostic: {
      code: nativeRules.CL4000.rule,
      stableCode: 'CL4000',
      category: 'unknown',
      file,
      path: [],
      message: nativeRules.CL4000.description,
    },
    obligation: {
      kind: 'native-lifecycle',
      verdict: 'unknown',
      evidence: { kind: 'native-audit' },
      file,
    },
  }
}

export function planObligation(
  verdict: PlanObligation['verdict'],
  evidence: PlanEvidence,
  location: AnalysisLocation = {},
): AnalysisObligation {
  return { kind: 'plan-admission', verdict, evidence, ...location }
}

function freezeObligation(item: AnalysisObligation): AnalysisObligation {
  if (
    item.kind === 'reaction-attachment' ||
    item.kind === 'startup-ownership' ||
    item.kind === 'timer-ownership' ||
    item.kind === 'middleware-routing' ||
    item.kind === 'multicast-routing' ||
    item.kind === 'worker-read-only'
  ) {
    Object.freeze(item.evidence)
    return Object.freeze(item)
  }
  if (item.kind === 'direct-effects') {
    const evidence = item.evidence
    if (evidence.kind === 'host-contract') {
      return Object.freeze({
        ...item,
        evidence: Object.freeze({
          ...evidence,
          site: Object.freeze(evidence.site),
          configurationPath: Object.freeze([...evidence.configurationPath]),
          contracts: Object.freeze([...evidence.contracts]),
          borrowed: Object.freeze(evidence.borrowed.map((site) => Object.freeze(site))),
        }),
      })
    }
    if (evidence.kind === 'unproved-resource-driver') {
      return Object.freeze({
        ...item,
        evidence: Object.freeze({ ...evidence, driver: Object.freeze(evidence.driver) }),
      })
    }
    if (evidence.kind === 'resource-release-completion') {
      return Object.freeze({
        ...item,
        evidence: Object.freeze({
          ...evidence,
          scopeCall: Object.freeze(evidence.scopeCall),
          acquireEntry: Object.freeze(evidence.acquireEntry),
          releaseEntry: Object.freeze(evidence.releaseEntry),
          boundary: Object.freeze(evidence.boundary),
          ...(evidence.site && { site: Object.freeze(evidence.site) }),
          ...(evidence.operation && { operation: Object.freeze(evidence.operation) }),
          ...(evidence.factory && { factory: Object.freeze(evidence.factory) }),
          ...(evidence.assumptions && { assumptions: Object.freeze(evidence.assumptions) }),
        }),
      })
    }
    if (evidence.kind === 'async-work-ownership') {
      return Object.freeze({
        ...item,
        ...(item.jellyCoverage && { jellyCoverage: Object.freeze(item.jellyCoverage) }),
        evidence: Object.freeze({
          ...evidence,
          site: Object.freeze(evidence.site),
          helpers: Object.freeze(evidence.helpers.map((site) => Object.freeze(site))),
          ...(evidence.builtInDriver && {
            builtInDriver: Object.freeze({
              ...evidence.builtInDriver,
              factory: Object.freeze(evidence.builtInDriver.factory),
            }),
          }),
        }),
      })
    }
    if (evidence.kind === 'native-file-work') {
      return Object.freeze({
        ...item,
        evidence: Object.freeze({
          ...evidence,
          site: Object.freeze(evidence.site),
          boundary: Object.freeze(evidence.boundary),
          helpers: Object.freeze(evidence.helpers.map((site) => Object.freeze(site))),
        }),
      })
    }
    if (evidence.kind === 'native-resource-handoff') {
      return Object.freeze({
        ...item,
        ...(item.jellyCoverage && { jellyCoverage: Object.freeze(item.jellyCoverage) }),
        evidence: Object.freeze({
          ...evidence,
          acquisition: Object.freeze(evidence.acquisition),
          acquireEntry: Object.freeze(evidence.acquireEntry),
          releaseEntry: Object.freeze(evidence.releaseEntry),
          scopeCall: Object.freeze(evidence.scopeCall),
          boundary: Object.freeze(evidence.boundary),
          assumptions: Object.freeze(evidence.assumptions),
          ...(evidence.disposition === 'protected-transfer' && {
            lease: Object.freeze(evidence.lease),
            compensation: Object.freeze(evidence.compensation),
            transfer: Object.freeze(evidence.transfer),
            release: Object.freeze(evidence.release),
          }),
        }),
      })
    }
    if (evidence.kind === 'native-file-handoff') {
      return Object.freeze({
        ...item,
        ...(item.jellyCoverage && { jellyCoverage: Object.freeze(item.jellyCoverage) }),
        evidence: Object.freeze({
          ...evidence,
          acquisition: Object.freeze(evidence.acquisition),
          acquireCall: Object.freeze(evidence.acquireCall),
          releaseCall: Object.freeze(evidence.releaseCall),
          scopeCall: Object.freeze(evidence.scopeCall),
          factory: Object.freeze(evidence.factory),
          assumptions: Object.freeze(evidence.assumptions),
          ...(evidence.disposition === 'protected-transfer'
            ? {
                protectedSetup: Object.freeze(evidence.protectedSetup),
                compensation: Object.freeze(evidence.compensation),
                transfer: Object.freeze(evidence.transfer),
                release: Object.freeze(evidence.release),
                releaseEntry: Object.freeze(evidence.releaseEntry),
              }
            : {
                boundary: Object.freeze(evidence.boundary),
                ...(evidence.disposition === 'abandoned-before-transfer' && {
                  thrown: Object.freeze(evidence.thrown),
                }),
              }),
        }),
      })
    }
    if (evidence.kind === 'native-file-release') {
      return Object.freeze({
        ...item,
        evidence: Object.freeze({
          ...evidence,
          acquisition: Object.freeze(evidence.acquisition),
          boundary: Object.freeze(evidence.boundary),
          helpers: Object.freeze(evidence.helpers.map((site) => Object.freeze(site))),
          ...(evidence.close && { close: Object.freeze(evidence.close) }),
          ...(evidence.otherAcquisition && {
            otherAcquisition: Object.freeze(evidence.otherAcquisition),
          }),
        }),
      })
    }
    if (evidence.kind === 'managed-staged-rollback') {
      return Object.freeze({
        ...item,
        evidence: Object.freeze({
          ...evidence,
          activation: Object.freeze(evidence.activation),
          registration: Object.freeze(evidence.registration),
          acquisition: Object.freeze(evidence.acquisition),
          driver: Object.freeze(evidence.driver),
          driverBody: Object.freeze(evidence.driverBody),
          premises: Object.freeze(evidence.premises),
        }),
      })
    }
    if (evidence.kind === 'direct-effect-witness') {
      return Object.freeze({
        ...item,
        evidence: Object.freeze({
          ...evidence,
          sites: Object.freeze(evidence.sites.map((site) => Object.freeze(site))),
        }),
      })
    }
    return Object.freeze({ ...item, evidence: Object.freeze({ ...evidence }) })
  }
  if (item.kind === 'effect-elaboration') {
    return Object.freeze({ ...item, evidence: Object.freeze({ ...item.evidence }) })
  }
  if (item.kind === 'native-recovery' || item.kind === 'native-rollback')
    return Object.freeze({ ...item })
  if (item.kind === 'native-cancellation') {
    const { evidence } = item
    for (const value of Object.values(evidence)) {
      if (value && typeof value === 'object') Object.freeze(value)
    }
    return Object.freeze({ ...item, evidence: Object.freeze({ ...evidence }) })
  }
  if (item.kind === 'native-lifecycle') {
    return Object.freeze({ ...item, evidence: Object.freeze({ ...item.evidence }) })
  }
  if (item.kind === 'module-initialization') {
    return Object.freeze({ ...item, evidence: Object.freeze({ ...item.evidence }) })
  }
  return Object.freeze({ ...item, evidence: Object.freeze({ ...item.evidence }) })
}

export function report(
  declarations: number,
  diagnostics: readonly AnalysisDiagnostic[],
  obligations: readonly AnalysisObligation[],
  sources: number,
  mode?: AnalysisReport['mode'],
  structuralWords?: readonly StructuralWordReceipt[],
): AnalysisReport {
  let verdict: AnalysisVerdict = 'admitted'
  if (diagnostics.some((item) => item.category === 'refusal')) verdict = 'refused'
  else if (
    !declarations ||
    diagnostics.some((item) => item.category === 'unknown') ||
    (mode === 'effects' && obligations.some((item) => item.verdict === 'unknown'))
  ) {
    verdict = 'unknown'
  }

  const coverage = {
    sources,
    declarations,
    checkedDeclarations: 0,
    verified: 0,
    refuted: 0,
    unknown: 0,
  }
  for (const obligation of obligations) {
    coverage[obligation.verdict] += 1
    if (obligation.evidence.kind === 'model-checker') coverage.checkedDeclarations += 1
  }
  return Object.freeze({
    ...(mode === undefined ? {} : { mode }),
    verdict,
    plans: mode === 'effects' ? 0 : declarations,
    ...(mode === 'effects' ? { components: declarations } : {}),
    diagnostics: Object.freeze(
      diagnostics.map((item) => Object.freeze({ ...item, path: Object.freeze([...item.path]) })),
    ),
    obligations: Object.freeze(obligations.map(freezeObligation)),
    ...(structuralWords && { structuralWords: Object.freeze([...structuralWords]) }),
    coverage: Object.freeze(coverage),
  })
}

export function renderDiagnostic(issue: AnalysisDiagnostic): string {
  const path = issue.path.reduce<string>(
    (output, key) =>
      typeof key === 'number' ? output + '[' + key + ']' : output + '[' + JSON.stringify(key) + ']',
    '$',
  )
  return issue.stableCode + ' ' + path + ' ' + issue.message
}
