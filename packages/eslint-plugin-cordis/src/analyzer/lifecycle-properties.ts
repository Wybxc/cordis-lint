import type { AnalysisObligation, DirectEffectObligation } from './report.js'

export type LifecycleResponsibility = 'bug-finding' | 'admission-safety' | 'theorem-certification'

/** These contracts apply at authentic entries of the direct Cordis Runtime. */
export const lifecycleFrameworkContracts = Object.freeze({
  activation: Object.freeze({
    entry: 'defineComponent activation',
    runtime:
      'Activation must return undefined synchronously. The generation owns admitted managed effects and the Runtime enforces its effect limit.',
    application:
      'Establish the return convention, attempted effect count and ownership of any external effects.',
  }),
  'dependency-access': Object.freeze({
    entry: 'ActivationScope.use and CallScope.use',
    runtime:
      'An authentic reference selects a declared dependency or provision under the current phase and exact projection grant.',
    application:
      'Preserve the reference identity and member grant at source sites. An optional dependency can be absent.',
  }),
  'service-provision': Object.freeze({
    entry: 'ActivationScope.provide and StartupScope.provide',
    runtime:
      'The admitted service implementation belongs to its declaring generation and enters visibility at publication.',
    application:
      'Supply the exact declared service and implementation. Valid staging alone does not establish a successful publication.',
  }),
  startup: Object.freeze({
    entry: 'ActivationScope.start',
    runtime:
      'The admitted task runs in the generation startup phase before publication. Startup owns admitted leases and releases them on rollback.',
    application:
      'Establish task and driver settlement, use of startup authority within its owning task and correct physical compensation.',
  }),
  'provider-operation': Object.freeze({
    entry: 'ActivationScope.implement',
    runtime:
      'The operation runs in an admitted ProviderScope with the provider capture and separately granted self access. The caller tracks the nested operation.',
    application:
      'Establish ownership of work started by the operation and eventual settlement where needed.',
  }),
  'resource-lease': Object.freeze({
    entry: 'CallScope.acquire, StartupScope.acquire and DerivationScope.acquire',
    runtime:
      'Admitted acquisition and release belong to the owning scope. A late success after closure is retained for cleanup. Retirement waits for the release callback to settle.',
    application:
      'Supply a driver whose release handles each successful acquisition and whose failure leaves no unreturned resource behind.',
  }),
  reaction: Object.freeze({
    entry: 'DirectRuntime.react',
    runtime:
      'An admitted reaction is attached to two exact live generations. Either endpoint can close it and their physical cleanup waits for its removal.',
    application:
      'Establish the declared owner and subject grants and any external cooperation required for retirement.',
  }),
  publication: Object.freeze({
    entry: 'CallScope.withPublication',
    runtime:
      'The admitted child retains one selected draft and its granted operations until owned work drains.',
    application:
      'Keep authority within its owning child. Publication identity alone does not establish consistency of external data.',
  }),
  timer: Object.freeze({
    entry: 'ActivationScope.timeout and ActivationScope.interval',
    runtime:
      'Delivery needs invocation admission. Closure fences future notifications and waits for admitted callbacks to drain.',
    application: 'Establish callback settlement and ownership of work started outside the invocation.',
  }),
  invocation: Object.freeze({
    entry: 'Registered handlers and CallScope',
    runtime:
      'An admitted invocation pins its captured generations. Closed authority refuses further use. Acknowledgment waits for admitted work and its cleanup.',
    application:
      'Establish whether the application attempts closed authority or starts work beyond that ownership.',
  }),
  'local-scope': Object.freeze({
    entry: 'CallScope.withScope',
    runtime:
      'A successfully admitted child belongs to its caller, even if the application discards the returned promise.',
    application:
      'Establish authentic admission at the source site. Raw asynchronous work and eventual settlement require separate evidence.',
  }),
  continuation: Object.freeze({
    entry: 'Runtime-supplied ordered continuation',
    runtime: 'One granted continuation can be redeemed at most once by its owning execution.',
    application: 'Bound attempts to use that continuation along each admitted body path.',
  }),
  'startup-observation': Object.freeze({
    entry: 'StartupScope.read',
    runtime:
      'A read requires a current startup scope, the exact captured provider and the granted published member.',
    application:
      'Establish the declared reference and member. Availability and successful startup are separate conditions.',
  }),
  derivation: Object.freeze({
    entry: 'ActivationScope.derive',
    runtime:
      'An admitted derivation observes captured priority data. A stale draft cannot replace the current publication.',
    application:
      'Establish exact source and output grants. Builder settlement and external driver behavior require separate evidence.',
  }),
  'host-orchestration': Object.freeze({
    entry: 'Direct Runtime host lifecycle methods',
    runtime:
      'Host-only lifecycle waits and reaction attachment reject managed execution where the corresponding host guard applies.',
    application: 'Schedule permitted requests without a managed callback awaiting its own retirement.',
  }),
})

export type LifecycleFrameworkContractId = keyof typeof lifecycleFrameworkContracts

interface LifecycleProperty {
  readonly responsibility: LifecycleResponsibility
  readonly subject: string
  readonly quantifier: string
  readonly contracts: readonly LifecycleFrameworkContractId[]
}

function property(
  responsibility: LifecycleResponsibility,
  subject: string,
  quantifier: string,
  ...contracts: LifecycleFrameworkContractId[]
): LifecycleProperty {
  return Object.freeze({ responsibility, subject, quantifier, contracts: Object.freeze(contracts) })
}

export const lifecyclePropertyCatalog = Object.freeze({
  'plan-admission': property(
    'admission-safety',
    'One finite plan declaration',
    'The model checker accepts this declaration under its plan profile.',
  ),
  'native-lifecycle': property(
    'bug-finding',
    'Recognized native lifecycle sites',
    'The native audit reports selected source patterns. Whole-application coverage remains open.',
  ),
  'native-recovery': property(
    'bug-finding',
    'A native Context-keyed setup guard',
    'The recognized guard skips setup if the recorded Context, reentry, retirement and other reported premises hold.',
  ),
  'native-rollback': property(
    'bug-finding',
    'A matched native insertion and its late cleanup enrollment',
    'If the selected setup reaches an intervening synchronous failure with the same fresh entry and no competing cleanup, the identified disposer has not been enrolled.',
  ),
  'native-cancellation': property(
    'bug-finding',
    'A native attempt after asynchronous resumption',
    'Establish a current cancellation check for the same task before proceeding to the selected attempt.',
  ),
  'effect-elaboration': property(
    'bug-finding',
    'A component render',
    'The render has the needed effect and elaboration evidence under its supported source profile.',
  ),
  'module-initialization': property(
    'bug-finding',
    'A recognized module initialization effect',
    'Lifecycle ownership of this effect requires evidence beyond a component callback.',
  ),
  'synchronous-activation': property(
    'admission-safety',
    'One activation body',
    'For every execution covered by the return-convention proof, its normal return follows the synchronous activation convention.',
    'activation',
  ),
  'scope-lifetime': property(
    'bug-finding',
    'A recognized direct callback or borrow site',
    'Within the supported source fragment, callback authority stays within its owning lifetime.',
    'invocation',
    'dependency-access',
    'resource-lease',
    'publication',
  ),
  'managed-effects': property(
    'bug-finding',
    'One recognized direct callback',
    'Within the supported source fragment, lifecycle effects are mediated by recognized managed operations.',
    'activation',
    'service-provision',
    'startup',
    'resource-lease',
    'timer',
  ),
  'bounded-effects': property(
    'admission-safety',
    'One recognized direct callback',
    'Every path in the proved fragment stays within the reported bound for counted managed effects.',
    'activation',
    'derivation',
  ),
  'startup-read-authority': property(
    'admission-safety',
    'One recognized startup observation site',
    'The read argument is the exact declared dependency reference and exposes at least one published member.',
    'startup-observation',
  ),
  'derivation-authority': property(
    'admission-safety',
    'One recognized derivation declaration',
    'The source resolves the declared inputs and output authority for this declaration.',
    'derivation',
  ),
  'ordered-continuation': property(
    'admission-safety',
    'One recognized ordered handler and its Runtime-supplied continuation',
    'For every covered execution of an admitted handler, its own continuation is attempted at most once.',
    'continuation',
  ),
  'async-work-ownership': property(
    'bug-finding',
    'One recognized scheduling, fork or host-call site',
    'The exact admitted work has framework ownership or the identified computation is joined by the source under its reported premises.',
    'invocation',
    'local-scope',
    'publication',
    'resource-lease',
    'provider-operation',
    'startup',
  ),
  'resource-driver-contract': property(
    'theorem-certification',
    'One managed acquisition of a resource with a declared built-in driver contract',
    'The installed driver identifies the paired native inverse and its completion boundary.',
    'resource-lease',
  ),
  'resource-release-completion': property(
    'theorem-certification',
    'One admitted driver and the release result of its exact acquired lease',
    'A covered driver that finishes has awaited or returned the selected release result. A detached witness is conditional on reaching that call.',
    'resource-lease',
  ),
  'native-file-release': property(
    'bug-finding',
    'One successfully opened native file and its callback or managed release driver',
    'Every covered terminating release path awaits or returns close on that exact acquired FileHandle. Physical close requires fulfillment.',
    'invocation',
    'resource-lease',
  ),
  'native-resource-handoff': property(
    'theorem-certification',
    'One native resource allocation and the two ownership paths of its managed driver',
    'Covered exceptional paths release the same resource before ownership transfer. A successful acquisition returns the exact lease to its paired inverse.',
    'startup',
    'resource-lease',
  ),
  'native-file-handoff': property(
    'theorem-certification',
    'One native acquisition and the two ownership paths of its managed driver',
    'On supported finite paths after the native open, a setup failure joins compensation of the same handle, while a successful return gives that exact lease and its joined inverse to the runtime.',
    'invocation',
    'resource-lease',
  ),
  'staged-rollback': property(
    'theorem-certification',
    'An admitted callback registration preceding an authentic acquisition in one activation',
    'If the selected acquisition driver throws and failed-episode cleanup completes, the earlier admitted registration is withdrawn by its owning episode.',
    'activation',
    'service-provision',
    'resource-lease',
  ),
  'host-lifecycle-wait': property(
    'admission-safety',
    'A recognized host lifecycle wait in managed execution',
    'The source site uses a host lifecycle wait in a phase covered by its host guard.',
    'host-orchestration',
  ),
  'middleware-routing': property(
    'theorem-certification',
    'One authored ordered invocation and the selected registration vector',
    'Candidate delivery identifies the first handler and exact one-shot successor routes conditional on runtime selection and admission.',
    'invocation',
    'continuation',
  ),
  'multicast-routing': property(
    'theorem-certification',
    'One authored multicast dispatch and exact listener registration sites',
    'The payload and invocation scope flow to each reported listener conditional on the runtime admitting that listener.',
    'invocation',
  ),
  'timer-ownership': property(
    'theorem-certification',
    'One authored managed timer callback and its scoped operation sites',
    'Supported routes identify the exact callback and provider members conditional on timer admission and the selected provider.',
    'timer',
  ),
  'worker-read-only': property(
    'admission-safety',
    'A scoped launch of a bound Worker script and its module observations',
    'The exact authored entry belongs to the closed read-only profile under the stated Worker and Node assumptions.',
    'resource-lease',
  ),
  'startup-ownership': property(
    'theorem-certification',
    'One authored startup task and its owned resource and staging sites',
    'Supported acquisition, release and staging routes are bound to the exact startup scope under the stated premises.',
    'startup',
  ),
  'reaction-attachment': property(
    'theorem-certification',
    'One source reaction site and its finite authored caller contexts',
    'Each supported context identifies the exact owner and subject routes and the declared child, conditional on runtime admission.',
    'reaction',
  ),
  'host-reaction': property(
    'admission-safety',
    'A recognized host reaction attachment in managed execution',
    'The source site uses host reaction attachment in a phase covered by its host guard.',
    'host-orchestration',
    'reaction',
  ),
  'scoped-assembly-premises': property(
    'theorem-certification',
    'One finite structural source assembly and its run correspondence',
    'Each catalog row must supply the checked bounds, provision, rank and capture premises of the selected scoped endpoint theorem, with independent evidence relating the assembly to the runtime.',
  ),
} satisfies Record<DirectEffectObligation['check'], LifecycleProperty> &
  Record<string, LifecycleProperty>)

export type LifecyclePropertyId = keyof typeof lifecyclePropertyCatalog

export const lifecycleUnknownTaxonomy = Object.freeze({
  'analysis-limitation': 'A needed inference is unavailable in the analysis algorithm.',
  'precision-limitation':
    'The abstraction merges or loses a distinction needed to decide the property.',
  'missing-contract': 'The decision depends on a separate application, driver or host contract.',
  'outside-profile': 'The subject falls outside the selected analysis profile.',
  unattributed: 'The report leaves the property open and does not establish a specific reason.',
})

export type LifecycleUnknownReason = keyof typeof lifecycleUnknownTaxonomy

/** The classification uses obligation evidence. Diagnostics and aggregate policy are independent. */
export interface ClassifiedLifecycleObligation {
  readonly property: LifecyclePropertyId
  readonly responsibility: LifecycleResponsibility
  readonly claim:
    | 'finite-declaration'
    | 'source-profile-exclusion'
    | 'source-occurrence'
    | 'supported-source-paths'
    | 'activation-return-witness'
    | 'declared-authority-at-site'
    | 'admitted-handler-paths'
    | 'admitted-handler-witness'
    | 'admitted-framework-work-at-site'
    | 'staged-ownership-at-site'
    | 'joined-native-release-at-site'
    | 'joined-managed-release-at-site'
    | 'detached-managed-release-witness'
    | 'protected-file-handoff'
    | 'protected-resource-handoff'
    | 'abandoned-resource-handoff-witness'
    | 'admitted-reaction-source-routes'
    | 'admitted-startup-source-routes'
    | 'admitted-timer-source-routes'
    | 'admitted-middleware-source-routes'
    | 'admitted-multicast-source-routes'
    | 'read-only-worker-source'
    | 'abandoned-file-handoff-witness'
    | 'native-release-witness'
    | 'source-joined-work-at-site'
    | 'no-conclusion'
  readonly unknownReason?: LifecycleUnknownReason
  readonly obligation: AnalysisObligation
}

function propertyOf(obligation: AnalysisObligation): LifecyclePropertyId {
  if (obligation.kind !== 'direct-effects') return obligation.kind
  const evidence = obligation.evidence
  if (
    obligation.check === 'managed-effects' &&
    evidence.kind === 'direct-effect-witness' &&
    (evidence.property === 'host-lifecycle-wait' || evidence.property === 'host-reaction')
  ) {
    return evidence.property
  }
  return obligation.check
}

function claimOf(obligation: AnalysisObligation): ClassifiedLifecycleObligation['claim'] {
  if (obligation.verdict === 'unknown') return 'no-conclusion'
  switch (obligation.evidence.kind) {
    case 'model-checker':
      return 'finite-declaration'
    case 'front-end-refusal':
      return 'source-profile-exclusion'
    case 'static-effect-proof':
      switch (obligation.evidence.fragment) {
        case 'call-local-continuation':
        case 'compositional-affine-continuation':
          return 'admitted-handler-paths'
        case 'declared-startup-observation':
        case 'declared-derivation-observation':
          return 'declared-authority-at-site'
        default:
          return 'supported-source-paths'
      }
    case 'reaction-source-route':
      return 'admitted-reaction-source-routes'
    case 'middleware-source-route':
      return 'admitted-middleware-source-routes'
    case 'multicast-source-route':
      return 'admitted-multicast-source-routes'
    case 'timer-source-route':
      return 'admitted-timer-source-routes'
    case 'startup-source-route':
      return 'admitted-startup-source-routes'
    case 'worker-payload-source':
      return 'read-only-worker-source'
    case 'managed-staged-rollback':
      return 'staged-ownership-at-site'
    case 'native-resource-handoff':
      return obligation.evidence.disposition === 'abandoned-before-transfer'
        ? 'abandoned-resource-handoff-witness'
        : 'protected-resource-handoff'
    case 'native-file-handoff':
      return obligation.evidence.disposition === 'abandoned-before-transfer'
        ? 'abandoned-file-handoff-witness'
        : 'protected-file-handoff'
    case 'native-file-release':
      return obligation.evidence.disposition === 'joined-close'
        ? 'joined-native-release-at-site'
        : 'native-release-witness'
    case 'resource-release-completion':
      return obligation.evidence.disposition === 'joined'
        ? 'joined-managed-release-at-site'
        : 'detached-managed-release-witness'
    case 'native-file-work':
      return obligation.evidence.completion === 'joined'
        ? 'source-joined-work-at-site'
        : 'admitted-handler-witness'
    case 'async-work-ownership':
      return obligation.evidence.ownership === 'source-joined'
        ? 'source-joined-work-at-site'
        : 'admitted-framework-work-at-site'
    case 'direct-effect-witness':
      if (obligation.evidence.property === 'activation-return') return 'activation-return-witness'
      return obligation.evidence.property === 'one-shot-continuation' ||
        obligation.evidence.property === 'detached-invocation-authority'
        ? 'admitted-handler-witness'
        : 'source-occurrence'
    default:
      return 'source-occurrence'
  }
}

function reasonOf(obligation: AnalysisObligation): LifecycleUnknownReason | undefined {
  if (obligation.verdict !== 'unknown') return
  switch (obligation.evidence.kind) {
    case 'host-contract':
    case 'unproved-resource-driver':
    case 'worker-payload-source':
    case 'late-cleanup-enrollment':
    case 'native-cancellation-slice':
      return 'missing-contract'
    case 'direct-effect-source':
      return obligation.evidence.unknownReason ?? 'unattributed'
    case 'native-audit':
    case 'unsupported-source':
      return 'outside-profile'
    default:
      return 'unattributed'
  }
}

export function classifyLifecycleObligation(
  obligation: AnalysisObligation,
): ClassifiedLifecycleObligation {
  const property = propertyOf(obligation)
  const unknownReason = reasonOf(obligation)
  return {
    property,
    responsibility: lifecyclePropertyCatalog[property].responsibility,
    claim: claimOf(obligation),
    ...(unknownReason && { unknownReason }),
    obligation,
  }
}
