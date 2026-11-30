import { checkPlan, checkScopedPlan } from 'cordis-safe'
import { modelIssue, planObligation, report, type AnalysisReport, type PlanChecker } from './report.ts'

export {
  renderDiagnostic,
  nativeDiagnosticCatalog,
  sourceDiagnosticCatalog,
  sourceDiagnosticCode,
  type AnalysisCoverage,
  type AnalysisDiagnostic,
  type AnalysisEvidence,
  type DirectEffectObligation,
  type AnalysisLocation,
  type AnalysisObligation,
  type AnalysisReport,
  type AnalysisVerdict,
  type PlanChecker,
  type SourceOccurrence,
  type StructuralEffectStep,
  type StructuralWordReceipt,
} from './report.ts'
export {
  classifyLifecycleObligation,
  lifecycleFrameworkContracts,
  lifecyclePropertyCatalog,
  lifecycleUnknownTaxonomy,
  type ClassifiedLifecycleObligation,
  type LifecycleFrameworkContractId,
  type LifecyclePropertyId,
  type LifecycleResponsibility,
  type LifecycleUnknownReason,
} from './lifecycle-properties.js'
export { analyzeProject, type ProjectAnalysisOptions } from './project.ts'
export { analyzeSource } from './source.ts'
export { analyzeNativeSource, type NativeFinding } from './native.ts'
export type { NativeRollbackEvidence } from './native-rollback.js'
export { analyzeEffectsSource, inspectEffectsCertificates } from './effects-source.js'
export type { EffectsCertificate, LexicalCertificateEvent } from './effects-certificate.js'

const checks = { checkPlan, checkScopedPlan }

function analyzeDeclaration(input: unknown, checker: PlanChecker): AnalysisReport {
  const diagnostics = checks[checker](input).map((issue) => modelIssue(issue))
  const obligation = planObligation(diagnostics.length ? 'refuted' : 'verified', {
    kind: 'model-checker',
    checker,
  })
  return report(1, diagnostics, [obligation], 0)
}

export function analyzePlan(input: unknown): AnalysisReport {
  return analyzeDeclaration(input, 'checkPlan')
}

export function analyzeScopedPlan(input: unknown): AnalysisReport {
  return analyzeDeclaration(input, 'checkScopedPlan')
}

export {
  compileProject,
  compileSource,
  type CompileOptions,
  type SourceCompileOptions,
  type CompilationResult,
  type ElaborationEvidence,
} from './compile.js'
export type { EvaluationLimits } from './evaluation.js'

export {
  inspectEffectsAssembly,
  type EffectsAssembly,
  type EffectsAssemblyOptions,
} from './effects-assembly.js'

export {
  inspectAsyncProviderSourcePaths,
  inspectAsyncSourcePaths,
  type AsyncProviderScopePathEvidence,
  type AsyncProviderScopePathsCandidate,
  inspectAsyncSourceWitness,
  type AsyncScopePathEvidence,
  type AsyncScopeSourcePathsCandidate,
  type AsyncScopeBinding,
  type AsyncScopeSourceCandidate,
  type AsyncScopeSourceEvidence,
  type AsyncScopeWord,
} from './effects-async-lowering.js'

export {
  inspectReactionSourceAuthority,
  type ReactionSourceAuthority,
  type ReactionSourceAuthorityEvidence,
} from './reaction-source.js'

export {
  inspectFrameworkModel,
  inspectFrameworkProject,
  type FrameworkBoundary,
  type FrameworkCallCandidate,
  type FrameworkModel,
  type FrameworkResourcePair,
  type FrameworkSourceSpan,
} from './framework-model.js'
export {
  analyzeJellyEffectsProject,
  inspectJellyProject,
  prepareJellyEffectsProject,
  type JellyProjectOptions,
  type PreparedJellyEffectsProject,
  type JellyRefinement,
} from './jelly-project.js'

export {
  auditJellyCoverage,
  auditJellyCoverageFacts,
  projectJellyCoverage,
  type JellyCoverageAudit,
  type JellyCoverageDemand,
  type JellyCoverageEvidence,
  type JellyCoverageRelation,
  type JellyCoverageSlot,
} from './jelly-coverage.js'
export {
  inspectNativeHandoffCoverage,
  nativeHandoffCoverageEnvelope,
  refineNativeHandoffs,
  type JellyHandoffDecision,
  type NativeHandoffSource,
} from './jelly-native-coverage.js'
export {
  inspectResourceHandoffCoverage,
  refineResourceHandoffs,
  type ResourceHandoffRefinement,
} from './jelly-resource-handoff.js'
export { providerCoverageEnvelope } from './jelly-provider-coverage.js'

export type { JellyResourcePair, JellyResourceTransfer, JellySourceSpan } from './jelly-engine.js'

export {
  inspectPublicationCoverage,
  refinePublications,
  type PublicationRefinement,
  type PublicationSource,
} from './jelly-publication-coverage.js'

export {
  inspectReactionCoverage,
  refineReactions,
  type ReactionRefinement,
} from './jelly-reaction-coverage.js'
export type {
  JellyReactionDelivery,
  JellyReactionEndpoint,
  JellyReactionFlow,
} from './jelly-reaction-engine.js'

export {
  inspectStartupCoverage,
  refineStartups,
  type StartupRefinement,
  type StartupSource,
} from './jelly-startup-coverage.js'
export type {
  JellyStartupDelivery,
  JellyStartupDriver,
  JellyStartupFlow,
  JellyStartupProvision,
} from './jelly-startup-engine.js'

export {
  inspectTimerCoverage,
  refineTimers,
  type TimerRefinement,
  type TimerSource,
} from './jelly-timer-coverage.js'
export type { JellyTimerDelivery, JellyTimerFlow, JellyTimerOperation } from './jelly-timer-engine.js'

export {
  inspectMiddlewareCoverage,
  refineMiddleware,
  type MiddlewareRefinement,
  type MiddlewareSource,
} from './jelly-middleware-coverage.js'
export type {
  JellyMiddlewareFlow,
  JellyMiddlewareDelivery,
  JellyMiddlewareRegistration,
} from './jelly-middleware-engine.js'
export {
  inspectMulticastCoverage,
  refineMulticasts,
  type MulticastRefinement,
} from './jelly-multicast-coverage.js'

export { inspectNativeHostForwarding, type NativeHostForwarding } from './native-host-forwarding.js'
