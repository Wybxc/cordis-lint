import assert from 'node:assert/strict'
import { verifyGuardedSourceBindings } from './conformance/lexical-binding-evidence.mjs'
import { verifyManagedReleaseObservation } from './conformance/managed-release-observation.mjs'
import { verifyOwnPathSource } from './conformance/own-path-evidence.mjs'
import { verifyOrderedSourceEvidence } from './conformance/ordered-source-evidence.mjs'
import { runAgentHarnessEvidence } from '../examples/agent-harness/acceptance.ts'
import {
  runCatalogAssemblyEvidence,
  runOptionalCatalogAssemblyEvidence,
} from '../examples/agent-harness/catalog-assembly-evidence.mjs'
import { runLexicalRankEvidence } from '../examples/agent-harness/lexical-assembly-evidence.mjs'
import { runGroupedObservationEvidence } from '../examples/agent-harness/grouped-observation-evidence.ts'
import { runGroupedSettlementEvidence } from '../examples/agent-harness/grouped-settlement-evidence.ts'
import { runPromptOwnershipEvidence } from '../examples/agent-harness/prompt-ownership-evidence.mjs'
import {
  runPromptBatchPublicationEvidence,
  runPromptPublicationEvidence,
} from '../examples/agent-harness/prompt-publication-evidence.ts'
import { runAgentRealmEvidence } from '../examples/agent-harness/realm-evidence.ts'
import { runAgentStartupPolicyEvidence } from '../examples/agent-harness/policy-startup-evidence.ts'
import {
  analyzeProject,
  compileProject,
  inspectAsyncProviderSourcePaths,
  inspectAsyncSourcePaths,
  inspectAsyncSourceWitness,
} from '../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import {
  runAsyncSourceEvidence,
  verifyAsyncSourceEvidence,
} from './conformance/async-source-evidence.mjs'
import { verifyAsyncPathHttp } from './conformance/async-path-http-evidence.mjs'
import { verifyProviderSourceHttp } from './conformance/provider-source-http-evidence.mjs'
import { verifyAgentAsyncSourceEvidence } from './conformance/agent-async-source-evidence.mjs'
import { verifyAgentFileLifetime } from './conformance/agent-file-lifetime.mjs'
import { verifyCompiledEffects, verifyConstructedEffects } from './conformance/constructed-effects.mjs'
import {
  verifyChronologicalGroupedObservations,
  verifyChronologicalManagedUpdates,
  verifyReactiveProgress,
  verifyReentrantSweep,
} from './conformance/chronological-managed.mjs'
import { runChronologicalPriorityEvidence } from './conformance/chronological-priority-evidence.mjs'
import {
  runReentrantSweepEvidence,
  runSchedulerOriginEvidence,
} from './conformance/scheduler-origin-evidence.mjs'
import {
  runSpawnRestartEvidence,
  verifyCausalGenerationEvidence,
} from './conformance/causal-generation-evidence.mjs'
import {
  runChildCaptureCausalityEvidence,
  verifyChildCaptureCausalityEvidence,
} from './conformance/child-capture-causality-evidence.mjs'
import { runReactiveProgressEvidence } from './conformance/reactive-progress-evidence.mjs'
import { verifyDataMembers } from './conformance/data-members.mjs'
import { verifyLayeredValue } from './conformance/layered-value.mjs'
import {
  checkReplay,
  verifyDirectLifecycle,
  wireDirectLifecycle,
} from './conformance/direct-lifecycle.mjs'
import {
  runInheritedChoiceEvidence,
  runOptionalInheritedBegin,
  runScopedBeginEvidence,
} from './conformance/scoped-begin-evidence.mjs'
import {
  verifyScopedBegin,
  verifyScopedCatalogExtension,
  verifyScopedEndpointAgreement,
  verifyScopedFailure,
  verifyScopedFailureRecovery,
  verifyScopedLexicalAgreement,
  verifyScopedOptional,
  verifyScopedOptionalFailure,
  verifyScopedOptionalSupersededFailure,
  verifyScopedPendingFailureRestart,
  verifyScopedRealmProjection,
  verifyScopedRetirement,
  verifyScopedSupersededFailure,
} from './conformance/scoped-begin.mjs'
import {
  runScopedCutEvidence,
  runScopedUnbegunChildEvidence,
} from './conformance/scoped-cut-evidence.mjs'
import { runScopedRetirementEvidence } from './conformance/scoped-retirement-evidence.mjs'
import {
  runScopedFailureEvidence,
  runScopedPendingFailureRestartEvidence,
  runScopedSupersededFailureEvidence,
} from './conformance/scoped-failure-evidence.mjs'
import {
  runScopedOptionalChildEvidence,
  runScopedOptionalEvidence,
} from './conformance/scoped-optional-evidence.mjs'
import {
  runScopedOptionalFailureEvidence,
  runScopedOptionalSupersededFailureEvidence,
} from './conformance/scoped-optional-failure-evidence.mjs'
import { verifyQualifiedCallbackIngress } from './conformance/callback-ingress.mjs'
import { verifyDirectEffects } from './conformance/direct-effects.mjs'
import { runAgentOrderedMiddlewareEvidence } from './conformance/agent-ordered-middleware-evidence.mjs'
import { verifyNotebookSqliteHandoffParity } from './conformance/native-resource-handoff-parity.mjs'
import { runAgentProjectedMulticastReplayEvidence } from './conformance/agent-projected-multicast.mjs'
import {
  runManagedDaemonEvidence,
  runManagedInvocationProcessEvidence,
} from './conformance/managed-process.mjs'
import { runManagedProcessSourceEvidence } from './conformance/managed-process-source.mjs'
import { runManagedWorkerInvocationEvidence, verifyWorkerExit } from './conformance/managed-worker.mjs'
import { runManagedUpdaterEvidence } from '../examples/dsh-windows-mcp/fixture/managed-evidence.mjs'
import { runNoteMulticastReplayEvidence } from './conformance/note-multicast.mjs'
import { verifyInvocationRuntime } from './conformance/invocation.mjs'
import { verifyManagedTimerReplay } from './conformance/managed-timer.mjs'
import {
  runManagedNotebookTimerEvidence,
  runManagedTimerFenceEvidence,
} from './conformance/managed-timer-evidence.mjs'
import {
  runProviderRebindingEvidence,
  verifyProviderRebinding,
} from './conformance/provider-rebinding.mjs'
import { runRetainedWorkerEvidence, verifyRetainedWorker } from './conformance/retained-worker.mjs'
import { verifyUpstreamTimerRuntime } from './conformance/upstream-timer-evidence.mjs'
import { createNotesApplication } from '../examples/lifecycle-effects/app.ts'
import {
  verifyGroupedSettlementCompletion,
  verifyLifecycleCompletion,
} from './conformance/lifecycle-completion.mjs'
import {
  compareManagedCleanOutcomes,
  runManagedCleanEvidence,
  verifyManagedCleanEvidence,
} from './conformance/managed-clean-evidence.mjs'
import {
  runRetirementSchedulingEvidence,
  runQueuedRouteBoundaryEvidence,
  runRoutingCleanupQueueEvidence,
  verifyObservedRetirement,
  verifyRetirementScheduling,
  verifyQueuedRouteBoundaries,
  verifyRoutingCleanupQueue,
} from './conformance/retirement-scheduling-evidence.mjs'
import {
  runLiveRetirementBarrierEvidence,
  verifyLiveRetirementBarrier,
} from './conformance/live-retirement-barrier-evidence.mjs'
import { runReentrantCleanupIntakeEvidence } from './conformance/reentrant-cleanup-intake.mjs'
import { runReentrantRetirementWaitersEvidence } from './conformance/reentrant-retirement-waiters-evidence.mjs'
import { verifyGroupedManagedUpdates, verifyManagedUpdates } from './conformance/managed-update.mjs'
import {
  runLocalScopeEvidence,
  verifyLocalScopeChronology,
  verifyLocalScopeProbes,
} from './conformance/local-scope-evidence.mjs'
import { runOrderedContinuationEvidence } from './conformance/ordered-continuation-evidence.mjs'
import { runCorpusContinuationEvidence } from '../benchmarks/corpora/lifecycle/deployment-evidence.mjs'
import { runPublicationCutEvidence } from './conformance/publication-cut-evidence.mjs'
import {
  runPublicationLeaseEvidence,
  verifyPublicationLeaseEvidence,
} from './conformance/publication-lease-evidence.mjs'
import { verifyPreparedReads } from './conformance/prepared-reads.mjs'
import { runRealmDualEvidence } from './conformance/realm-dual-evidence.mjs'
import {
  runProviderScopeEvidence,
  verifyProviderScopeProbes,
} from './conformance/provider-scope-evidence.mjs'
import { verifyFailureConfluence } from './conformance/failures.mjs'
import { verifyResourceAccounting } from './conformance/resources.mjs'
import { verifyRuntime } from './conformance/runtime.mjs'
import { verifyStartupRuntime } from './conformance/startup.mjs'
import {
  runLeaseFreeStructuredStartupEvidence,
  runMixedStructuredStartupEvidence,
  runStructuredStartupEvidence,
} from './conformance/structured-startup-evidence.mjs'
import { verifyScopedCompiledEffects, verifyScopedReference } from './conformance/scoped-reference.mjs'
import { verifyQueuedRuntime } from './conformance/queue.mjs'
import {
  verifyQualifiedIntersectEvidence,
  verifyQualifiedPendingAttachments,
  verifyQualifiedReactionSchedule,
} from './conformance/qualified-intersect-evidence.mjs'
import {
  runSealedPendingReactionEvidence,
  runSealedReactionEvidence,
} from './conformance/sealed-reaction-evidence.mjs'
import { runPendingSameSlotEvidence } from './conformance/reaction-restart-evidence.mjs'
import { runSealedSourceCatalogEvidence } from './conformance/sealed-source-evidence.mjs'
import {
  runReactionReplayEvidence,
  runRealmReactionEvidence,
  verifyReactionReplay,
  verifyReactionReceiptPair,
  verifyReactionChronology,
  verifyReactionTrace,
} from './conformance/reaction-replay-evidence.mjs'
import { verifyReactionStartupReplay } from './conformance/reaction-startup-evidence.mjs'
import { verifyReactionSweepReplay } from './conformance/reaction-sweep-evidence.mjs'
import {
  runPendingReactionEvidence,
  runReentrantPendingReactionEvidence,
} from './conformance/reaction-pending-evidence.mjs'
import { checkNativeFixtureDependencies } from './native-fixture-dependencies.mjs'
import { kernelProtocol, rocqRevision, withRocqReference } from './extraction/build-reference.mjs'

checkNativeFixtureDependencies()

const packagePath = new URL('../packages/cordis-safe/lib/index.js', import.meta.url)
let api
try {
  api = await import(packagePath)
} catch (error) {
  if (error.code !== 'ERR_MODULE_NOT_FOUND') throw error
  throw new Error('Build cordis-safe with pnpm build before running the conformance gate.', {
    cause: error,
  })
}

await withRocqReference(
  async (
    run,
    {
      checkOwnPaths,
      checkManagedRelease,
      queueReplay,
      lexicalBindingReplay,
      scopedReplay,
      invocationReplay,
      timerReplay,
      upstreamTimerRuntime,
      dataReplay,
      layeredValueReplay,
      startupReplay,
      directReplay,
      directScopedReplay,
      managedUpdateReplay,
      chronologicalReplay,
      retirementSchedulingReplay,
      retirementBlockReplay,
      reactionReplay,
      reactionRetirementReplay,
      qualifiedIntersectReplay,
    },
  ) => {
    const version = JSON.parse(run('version\n'))
    if (version.protocol !== kernelProtocol || version.revision !== rocqRevision) {
      throw new Error('The extracted kernel version disagrees with verification/rocq.lock.json.')
    }
    verifyRuntime(api, run)
    const layeredObservations = await verifyLayeredValue(api, layeredValueReplay)
    console.log(`Rocq layered DNS value: ${layeredObservations} matching host observations.`)
    verifyConstructedEffects(api, run)
    verifyCompiledEffects(api, compileProject, run)
    verifyPreparedReads(api, run)
    verifyFailureConfluence(api, run)
    await verifyResourceAccounting(api, run)
    verifyQueuedRuntime(api, run, queueReplay)
    const scopedStates = verifyScopedReference(api, scopedReplay)
    const compiledStates = verifyScopedCompiledEffects(api, compileProject, scopedReplay)
    await verifyDirectEffects(api, scopedReplay)
    const invocationScenarios = await verifyInvocationRuntime(api, invocationReplay)
    const timerFence = verifyManagedTimerReplay(timerReplay, await runManagedTimerFenceEvidence(api))
    const timerNotebook = verifyManagedTimerReplay(
      timerReplay,
      await runManagedNotebookTimerEvidence(createNotesApplication),
    )
    await verifyUpstreamTimerRuntime(upstreamTimerRuntime)
    console.log(
      `Rocq managed timers: ${timerFence.receipts}/${timerNotebook.receipts} ownership receipts with ${timerFence.refused + timerNotebook.refused} refused changes across native queue and Notebook restart.`,
    )
    await verifyDataMembers(api, dataReplay)
    const startupScenarios = await verifyStartupRuntime(api, startupReplay)
    const scopedBegin = await runScopedBeginEvidence(api)
    verifyScopedBegin(directScopedReplay, directReplay, scopedBegin)
    const retirement = await runScopedRetirementEvidence(api)
    const cut = await runScopedCutEvidence(api)
    const unbegun = await runScopedUnbegunChildEvidence(api)
    verifyScopedRetirement(directScopedReplay, { ...retirement, cut, unbegun })
    verifyScopedEndpointAgreement(directScopedReplay, cut)
    const failures = await runScopedFailureEvidence(api)
    verifyScopedFailure(directScopedReplay, failures)
    verifyScopedFailureRecovery(directScopedReplay, failures.restart)
    const obsoleteFailure = await runScopedSupersededFailureEvidence(api)
    verifyScopedSupersededFailure(directScopedReplay, obsoleteFailure)
    const optional = await runScopedOptionalEvidence(api)
    const inheritedOptional = await runScopedOptionalChildEvidence(api)
    const inheritedChoices = await runInheritedChoiceEvidence(api)
    const reentrantOptional = await Promise.all(
      [false, true].map((withFallback) => runOptionalInheritedBegin(api, { withFallback })),
    )
    verifyScopedOptional(
      directScopedReplay,
      optional,
      inheritedOptional,
      inheritedChoices,
      reentrantOptional,
    )
    const optionalFailure = await runScopedOptionalFailureEvidence(api)
    verifyScopedOptionalFailure(directScopedReplay, optionalFailure)
    const optionalSupersededFailure = await runScopedOptionalSupersededFailureEvidence(api)
    verifyScopedOptionalSupersededFailure(directScopedReplay, optionalSupersededFailure)
    const pendingFailureRestart = await runScopedPendingFailureRestartEvidence(api)
    verifyScopedPendingFailureRestart(directScopedReplay, pendingFailureRestart)
    const providerScope = await runProviderScopeEvidence(api)
    verifyProviderScopeProbes(directReplay, providerScope)
    const localScope = await runLocalScopeEvidence(api, { chronological: true })
    verifyLocalScopeProbes(directReplay, localScope)
    verifyLocalScopeChronology(chronologicalReplay, localScope)
    const retirementScheduling = verifyRetirementScheduling(
      retirementSchedulingReplay,
      chronologicalReplay,
      await runRetirementSchedulingEvidence(api),
    )
    console.log(
      `Rocq retirement scheduling: ${retirementScheduling.receipts} receipts, ${retirementScheduling.probes} refused probes, and ${retirementScheduling.protectedReceipts} classified receipts with a pending queue after the checkpoint.`,
    )
    const routingQueue = verifyRoutingCleanupQueue(
      retirementSchedulingReplay,
      await runRoutingCleanupQueueEvidence(api),
    )
    console.log(
      `Rocq routing cleanup queue: ${routingQueue.receipts} receipts and ${routingQueue.probes} refused commands inside the routing lock.`,
    )
    const routeBoundaries = verifyQueuedRouteBoundaries(
      retirementSchedulingReplay,
      retirementBlockReplay,
      await runQueuedRouteBoundaryEvidence(api),
    )
    console.log(
      `Rocq checked routing blocks: ${routeBoundaries.receipts} runtime receipts, ${routeBoundaries.blocks} accepted blocks and ${routeBoundaries.mutations} refused changes.`,
    )
    const reaction = verifyReactionReplay(reactionReplay, await runReactionReplayEvidence(api))
    console.log(
      `Rocq dual-endpoint reaction: ${reaction.receipts} real receipts, ${reaction.refusals} refusals.`,
    )
    const realmReaction = verifyReactionTrace(reactionReplay, await runRealmReactionEvidence(api))
    console.log(`Rocq Realm reaction: ${realmReaction} receipts with separate own and captured lanes.`)
    const sealedReactions = await runSealedReactionEvidence()
    const sealed = verifyReactionReceiptPair(reactionReplay, reactionRetirementReplay, sealedReactions)
    console.log(
      `Rocq sealed reactions: ${sealed.direct} direct and ${sealed.chronological} chronological receipts, ${sealedReactions.attachments.length} host-anchored attachments and ${sealedReactions.probes.length} refused changes in both replays.`,
    )
    const nativeCaptures = verifyQualifiedIntersectEvidence(qualifiedIntersectReplay, sealedReactions)
    console.log(
      `Rocq native Intersect: ${nativeCaptures} captured subject comparisons and ${nativeCaptures} refused substitutions.`,
    )
    const pending = await runPendingReactionEvidence(api)
    const nativePending = verifyQualifiedPendingAttachments(qualifiedIntersectReplay, pending)
    const pendingCounts = Object.values(pending).map((receipt) =>
      verifyReactionReceiptPair(reactionReplay, reactionRetirementReplay, receipt),
    )
    console.log(
      `Rocq pending attachments: ${pendingCounts.map(({ direct }) => direct).join('/')} direct and ${pendingCounts.map(({ chronological }) => chronological).join('/')} chronological receipts and ${nativePending} native schedules for cancellation and delayed Begin.`,
    )
    for (const variant of ['owner ancestor', 'subject']) {
      const { trace, chronology, probe } = await runReentrantPendingReactionEvidence(api, variant)
      verifyReactionTrace(reactionReplay, trace)
      verifyReactionChronology(reactionRetirementReplay, chronology)
      assert.ok(probe)
      verifyReactionChronology(
        reactionRetirementReplay,
        chronology.toSpliced(probe.index, 0, { kind: 'lifecycle', event: probe.event }),
        probe.index,
      )
      if (variant === 'subject') {
        verifyReactionTrace(
          reactionReplay,
          trace.toSpliced(probe.rawIndex, 0, probe.event),
          probe.rawIndex,
        )
      }
    }
    console.log(
      'Rocq interrupted reaction sweep: refused early Begin for a stale ancestor and subject.',
    )
    const restartedReaction = await runPendingSameSlotEvidence(api)
    const restarted = verifyReactionReceiptPair(
      reactionReplay,
      reactionRetirementReplay,
      restartedReaction,
    )
    console.log(
      `Rocq same-slot reaction restart: ${restarted.direct} direct and ${restarted.chronological} chronological receipts. Refused both premature pump completions and the premature drain.`,
    )
    const nativeRestart = verifyQualifiedReactionSchedule(qualifiedIntersectReplay, restartedReaction)
    console.log(
      `Rocq native reaction restart: ${nativeRestart.commands} checked steps and observations in one native state, ${nativeRestart.refusals} refused changes during overlapping retirement and slot reuse.`,
    )
    for (const endpoint of ['owner', 'subject']) {
      const removed = await runSealedPendingReactionEvidence(endpoint)
      const checked = verifyReactionReceiptPair(reactionReplay, reactionRetirementReplay, removed)
      console.log(
        `Rocq sealed pending reaction (${endpoint}): ${checked.direct} direct and ${checked.chronological} chronological receipts for the anchored cancellation.`,
      )
    }
    const reactionStartup = await verifyReactionStartupReplay(
      api,
      reactionReplay,
      reactionRetirementReplay,
    )
    console.log(
      `Rocq reaction startup: ${reactionStartup.counts.join('/')} direct and ${reactionStartup.chronologicalCounts.join('/')} chronological receipts for success, late compensation and retry, ${reactionStartup.refusals} refused changes.`,
    )
    const reactionSweep = await verifyReactionSweepReplay(api, reactionRetirementReplay)
    console.log(
      `Rocq dual-endpoint sweep: ${reactionSweep.sweepReceipts} nested-sweep receipts, ${reactionSweep.reentryReceipts} microtask-reentry receipts and ${reactionSweep.rejected} refused mutations.`,
    )
    const liveBarrier = verifyLiveRetirementBarrier(
      retirementSchedulingReplay,
      await runLiveRetirementBarrierEvidence(api),
    )
    console.log(
      `Rocq live retirement barrier: ${liveBarrier.receipts} receipts, ${liveBarrier.barriers} resolutions and ${liveBarrier.probes} refused probes.`,
    )
    const { trace: intakeTrace } = await runReentrantCleanupIntakeEvidence(api)
    const reentrantIntake = verifyObservedRetirement(retirementSchedulingReplay, intakeTrace)
    console.log(`Rocq reentrant cleanup intake: ${reentrantIntake} receipts.`)
    for (const wait of ['settle', 'drainRetired']) {
      const trace = await runReentrantRetirementWaitersEvidence(api, wait)
      const receipts = verifyObservedRetirement(retirementSchedulingReplay, trace)
      console.log(`Rocq reentrant ${wait} waiters: ${receipts} receipts.`)
    }
    const releasedClean = await runManagedCleanEvidence(api)
    const leakedClean = await runManagedCleanEvidence(api, { throwAfterRelease: true })
    compareManagedCleanOutcomes(releasedClean, leakedClean)
    for (const evidence of [releasedClean, leakedClean]) {
      const verified = verifyManagedCleanEvidence(directReplay, chronologicalReplay, evidence)
      console.log(
        `Rocq managed cleanup (${evidence.outcome}): ${verified.receipts} chronological and ${verified.physicalReceipts} physical receipts, ${verified.blocked} premature Clean checks refused.`,
      )
    }

    const providerPaths = verifyProviderSourceHttp(
      directReplay,
      inspectAsyncProviderSourcePaths,
      chronologicalReplay,
    )
    console.log(
      `Rocq source-owned provider scopes: ${providerPaths.forks} observed forks across replacement, ${providerPaths.receipts} joint and ${providerPaths.chronologicalReceipts} chronological receipts, ${providerPaths.rejectedProbes + providerPaths.chronologicalRefusals} refused probes.`,
    )
    const sourcePaths = verifyAsyncPathHttp(directReplay, inspectAsyncSourcePaths)
    console.log(
      `Rocq source-owned branches: ${sourcePaths.forks} observed helper paths on one registration, ${sourcePaths.receipts} runtime receipts and ${sourcePaths.rejectedProbes} refused substitutions.`,
    )
    const sourceFork = await runAsyncSourceEvidence(api, inspectAsyncSourceWitness)
    const sourceForkChecks = verifyAsyncSourceEvidence(directReplay, sourceFork)
    console.log(
      `Rocq source-owned HTTP scopes: ${sourceForkChecks.forks} source forks, ${sourceForkChecks.receipts} runtime receipts and ${sourceForkChecks.rejectedProbes} refused probes.`,
    )
    const agentSourceForks = await verifyAgentAsyncSourceEvidence(
      directReplay,
      inspectAsyncSourceWitness,
    )
    console.log(
      `Rocq source-owned Agent scopes: ${agentSourceForks.forks} source forks, ${agentSourceForks.receipts} runtime receipts and ${agentSourceForks.rejectedProbes} refused probes.`,
    )
    const agentFiles = await verifyAgentFileLifetime(directReplay, analyzeProject)
    console.log(
      `Agent file handoff matched ${agentFiles.targets.length} physical handles and checked ${agentFiles.commands} Rocq commands. It refused ${agentFiles.physicalProbes.length} physical substitutions and ${agentFiles.replayProbes} lifecycle mutations.`,
    )
    const sqliteHandoffs = verifyNotebookSqliteHandoffParity()
    console.log(
      `Rocq SQLite ownership handoff: ${sqliteHandoffs.attempts.length} observed attempts and ${sqliteHandoffs.controls.length} altered projections checked.`,
    )
    const structuredStartup = await runStructuredStartupEvidence(api)
    const mixedStartup = await runMixedStructuredStartupEvidence(api)
    const leaseFreeStartup = await runLeaseFreeStructuredStartupEvidence(api)
    const ordered = await runOrderedContinuationEvidence(api)
    const agentMiddleware = await runAgentOrderedMiddlewareEvidence()
    console.log(
      `Agent ordered middleware: ${agentMiddleware.requests.length} requests and ${agentMiddleware.trace.length} receipts with held FileHandle work and short-circuited successors.`,
    )
    const observedContinuations = await runCorpusContinuationEvidence(api)
    verifyOrderedSourceEvidence(directReplay)
    const guardedSource = await verifyGuardedSourceBindings(lexicalBindingReplay)
    const ownPaths = await verifyOwnPathSource(checkOwnPaths)
    console.log(
      `Rocq own-field source evidence: ${ownPaths.positive} exact paths, ${ownPaths.refused} refused source or identity substitutions.`,
    )
    const agentHarness = await runAgentHarnessEvidence()
    const startupPolicy = await runAgentStartupPolicyEvidence()
    const realmEvidence = await runAgentRealmEvidence()
    const dualRealm = await runRealmDualEvidence(api)
    verifyScopedRealmProjection(directScopedReplay, dualRealm.trace)
    const lexical = await runLexicalRankEvidence()
    verifyScopedLexicalAgreement(directScopedReplay, lexical.dynamic, lexical.staticAssembly)
    const catalog = await runCatalogAssemblyEvidence()
    verifyScopedCatalogExtension(directScopedReplay, catalog.dynamic, catalog.staticAssembly)
    const admission = catalog.dynamic.trace[catalog.dynamic.admission]
    assert.equal(admission.kind, 'realm-admit')
    const installed = catalog.dynamic.trace
      .slice(catalog.dynamic.admission + 1)
      .find((event) => event.kind === 'root' && admission.roots.includes(event.component))
    assert.ok(installed)
    const unusedSlot =
      1 +
      Math.max(...catalog.dynamic.trace.filter(({ kind }) => kind === 'root').map(({ root }) => root))
    const earlyInstall = {
      index: catalog.dynamic.admission,
      event: { ...installed, root: unusedSlot },
      reason: 'instantiate a known placement before its successful Realm admission',
    }
    const optionalCatalog = await runOptionalCatalogAssemblyEvidence()
    verifyScopedCatalogExtension(
      directScopedReplay,
      optionalCatalog.dynamic,
      optionalCatalog.staticAssembly,
    )
    const sealedSource = await runSealedSourceCatalogEvidence()
    verifyScopedCatalogExtension(directScopedReplay, sealedSource.dynamic, sealedSource.staticAssembly)
    const promptOwnership = await runPromptOwnershipEvidence()
    const promptPublication = await runPromptPublicationEvidence()
    verifyManagedUpdates(
      managedUpdateReplay,
      promptPublication.dynamic,
      promptPublication.staticAssembly,
    )
    const promptBatch = await runPromptBatchPublicationEvidence()
    const priorityEvidence = await runChronologicalPriorityEvidence(api)
    const schedulerEvidence = await runSchedulerOriginEvidence(api)
    const reentrantSweep = verifyReentrantSweep(
      directReplay,
      chronologicalReplay,
      await runReentrantSweepEvidence(api),
    )
    console.log(
      `Rocq reentrant retirement sweep: ${reentrantSweep} receipts and one refused early Begin.`,
    )
    verifyChronologicalManagedUpdates(
      chronologicalReplay,
      promptPublication.dynamic,
      promptPublication.staticAssembly,
      promptBatch.managed,
      priorityEvidence,
      schedulerEvidence,
    )
    await verifyLifecycleCompletion(api, directReplay, chronologicalReplay)
    const grouped = await runGroupedObservationEvidence()
    verifyChronologicalGroupedObservations(chronologicalReplay, grouped)
    verifyGroupedManagedUpdates(managedUpdateReplay, grouped.dynamic, grouped.staticAssembly)
    verifyGroupedSettlementCompletion(chronologicalReplay, await runGroupedSettlementEvidence())
    const managedReleases = await verifyManagedReleaseObservation(
      checkManagedRelease,
      chronologicalReplay,
    )
    console.log(
      `Rocq managed release observations: ${managedReleases.joined} joined driver results, ${managedReleases.refused} refused receipt checks, ${managedReleases.sourceRefusals} refused source checks and ${managedReleases.receipts} accepted chronology receipts.`,
    )
    verifyPublicationLeaseEvidence(chronologicalReplay, await runPublicationLeaseEvidence(api))
    verifyPublicationLeaseEvidence(
      reactionRetirementReplay,
      await runPublicationLeaseEvidence(api, { attached: true }),
    )
    const qualifiedIngress = await verifyQualifiedCallbackIngress(api, directReplay)
    console.log(
      `Rocq Realm callback ingress: ${qualifiedIngress.lifecycle} lifecycle and ${qualifiedIngress.ingress} ingress receipts, one refused Realm substitution.`,
    )
    const rebinding = verifyProviderRebinding(directReplay, await runProviderRebindingEvidence(api))
    console.log(
      `Rocq qualified provider rebinding: ${rebinding.receipts} runtime receipts, ${rebinding.refused} refused binding or retirement substitutions.`,
    )
    const worker = await runManagedWorkerInvocationEvidence(api)
    const workerInvocation = verifyWorkerExit(directReplay, worker.trace, worker.result, 'invocation')
    console.log(
      `Rocq invocation Worker exit: ${workerInvocation.receipts} runtime receipts, ${workerInvocation.refused} refused ownership or exit probes.`,
    )
    const retainedWorker = verifyRetainedWorker(directReplay, await runRetainedWorkerEvidence(api))
    console.log(
      `Rocq retained Worker: ${retainedWorker.receipts} runtime receipts, ${retainedWorker.refused} refused early settlement or identity probes.`,
    )
    if (process.env.CORDIS_VERIFY_PRIME_WORKER === '1') {
      const { runPrimeMemoryWorkerEvidence } =
        await import('../examples/dsh-prime-memory-worker/fixture/compare.mjs')
      const memory = await runPrimeMemoryWorkerEvidence()
      const workerStartup = verifyWorkerExit(
        directReplay,
        memory.trace,
        memory.managedFailure,
        'startup',
      )
      console.log(
        `Rocq published Prime Memory Worker exit: ${workerStartup.receipts} runtime receipts, ${workerStartup.refused} refused ownership or exit probes.`,
      )
    }
    if (process.env.CORDIS_VERIFY_DSH === '1') {
      const { verifyCoupledChronology } =
        await import('../examples/dsh-free-search-settings/fixture/verify-coupled.mjs')
      verifyCoupledChronology(chronologicalReplay)
      const { verifyNativeToolIngress } = await import('./conformance/native-tool-ingress.mjs')
      const { runNativeToolIngressEvidence } =
        await import('../examples/dsh-free-search-settings/fixture/managed-tool-ingress-evidence.mjs')
      const ingress = verifyNativeToolIngress(directReplay, await runNativeToolIngressEvidence())
      console.log(
        `Rocq DSH native tool ingress: ${ingress.receipts} lifecycle and ${ingress.ingressReceipts} ingress receipts, ${ingress.replayRefusals} refused replay probes and ${ingress.hostRefusals} refused host evidence probes.`,
      )
      const { runScopedReactionEvidence } =
        await import('../examples/dsh-free-search-settings/fixture/scoped-reactions.mjs')
      const { trace, chronology, attachments } = await runScopedReactionEvidence(api)
      console.log(
        `Rocq DSH scoped reactions: ${verifyReactionTrace(reactionReplay, trace)} direct and ${verifyReactionChronology(reactionRetirementReplay, chronology)} chronological receipts, ${attachments.length} exact subject attachments.`,
      )
    }
    if (process.env.CORDIS_VERIFY_WHALE === '1') {
      const { verifyWhaleRetirement } = await import('../examples/dsh-whale-widget/fixture/verify.mjs')
      verifyWhaleRetirement(retirementSchedulingReplay)
    }
    verifyReactiveProgress(chronologicalReplay, await runReactiveProgressEvidence(api))
    verifyCausalGenerationEvidence(
      chronologicalReplay,
      schedulerEvidence,
      await runSpawnRestartEvidence(api),
    )
    for (const deepAncestry of [false, true]) {
      verifyChildCaptureCausalityEvidence(
        chronologicalReplay,
        await runChildCaptureCausalityEvidence(api, 'host', { deepAncestry }),
        await runChildCaptureCausalityEvidence(api, 'notification', { deepAncestry }),
        await runChildCaptureCausalityEvidence(api, 'notification', {
          deepAncestry,
          withStandby: true,
        }),
      )
    }
    const publicationCuts = await Promise.all(
      [false, true].map(async (throughRelay) => ({
        trace: await runPublicationCutEvidence(api, { throughRelay }),
        note: throughRelay
          ? 'transitive publication cut before abort reentry'
          : 'publication cut before abort reentry',
      })),
    )
    const updaterScenarios = await runManagedUpdaterEvidence()
    for (const { trace, probes, note } of updaterScenarios) {
      const reservation = probes.find(({ event }) => event.action?.kind === 'reserve')
      if (!reservation) continue
      const signal = trace.findIndex(
        ({ kind, action }) => kind === 'invocation' && action.kind === 'signal',
      )
      const prefix = trace.slice(0, signal).map((event) => ({ command: wireDirectLifecycle(event) }))
      checkReplay(directReplay, [...prefix, { command: wireDirectLifecycle(reservation.event) }], note)
    }
    await verifyDirectLifecycle(api, directReplay, [
      await runNoteMulticastReplayEvidence(),
      await runAgentProjectedMulticastReplayEvidence(),
      await runManagedDaemonEvidence(api),
      await runManagedInvocationProcessEvidence(api),
      ...runManagedProcessSourceEvidence().scenarios,
      ...updaterScenarios,
      {
        trace: guardedSource.activation.trace,
        note: 'guarded widget activation and exact TDZ rollback',
      },
      { trace: guardedSource.cached.trace, note: 'cached closure retains the earlier defining frame' },
      {
        trace: guardedSource.duplicate.trace,
        note: 'an older closure attempts the same continuation twice',
      },
      ...observedContinuations.observations.map(({ id, input, trace }) => ({
        note: `corpus ordered continuation ${id} at input ${input}`,
        trace,
      })),
      ...observedContinuations.controls.map(({ test, trace }) => ({
        note: `ordered continuation observation control ${test}`,
        trace,
      })),
      ...publicationCuts,
      dualRealm,
      {
        trace: catalog.dynamic.trace,
        probes: [...(catalog.dynamic.probes ?? []), earlyInstall],
        note: 'held HTTP work across actual late catalog admission',
      },
      { trace: catalog.staticAssembly.trace, note: 'same final catalog with reversed static assembly' },
      {
        ...optionalCatalog.dynamic,
        note: 'Realm catalog extension switches inherited Optional captures',
      },
      {
        ...optionalCatalog.staticAssembly,
        note: 'Optional captures under fresh final catalog assembly',
      },
      {
        trace: lexical.dynamic.trace,
        probes: lexical.dynamic.probes,
        note: 'lexical SQLite branches after dynamic replacement',
      },
      {
        trace: lexical.staticAssembly.trace,
        note: 'lexical SQLite branches in reversed static assembly',
      },
      { ...sealedSource.dynamic, note: 'late admission with sealed source for dormant catalog rows' },
      { ...sealedSource.staticAssembly, note: 'reversed sealed source catalog with dormant roots' },
      { ...promptOwnership, note: 'prompt collision withdraws the failed mode and its notification' },
      {
        ...promptPublication.dynamic,
        note: 'same-generation prompt publication and exact lease drain',
      },
      { ...promptPublication.staticAssembly, note: 'fresh assembly of final prompt publication' },
      { ...agentHarness, note: 'Agent Harness projections, tools, session persistence and reload' },
      {
        ...realmEvidence,
        note: 'Agent Harness isolated tenant tools, shared Model and late Realm admission',
      },
      {
        ...startupPolicy,
        note: 'Agent Harness sealed SQLite policy startup, obsolete draft and cached tool invocation',
        checkPublishedSnapshots: true,
      },
      { ...ordered, note: 'ordered HTTP middleware, exact next and SQLite retirement' },
      {
        trace: agentMiddleware.trace,
        probes: agentMiddleware.probes,
        note: 'Agent ordered middleware admission, short circuit and held policy update',
      },
      { ...structuredStartup, note: 'atomic SQLite and index startup during blue-green replacement' },
      { ...mixedStartup, note: 'mixed legacy and scoped startup order and cleanup' },
      { ...leaseFreeStartup, note: 'resource-free scoped jobs and complete provision' },
      ...invocationScenarios,
      ...startupScenarios,
      { trace: localScope.trace, note: 'structured HTTP export child scopes and file cleanup' },
      { trace: providerScope.trace, note: 'provider scope uses its own SQLite and logger bindings' },
      { trace: scopedBegin.trace, note: 'scoped inheritance and provider handover' },
      { trace: retirement.leaf.trace, note: 'root restart and root slot reuse' },
      { trace: retirement.held.trace, note: 'scoped retirement with a pending dependent call' },
      { trace: retirement.nested.trace, note: 'atomic retirement of nested scoped providers' },
      { trace: cut.trace, note: 'retired child export falls back while its parent is pinned' },
      { trace: cut.static.trace, note: 'static assembly of the surviving scoped roots' },
      { trace: cut.changed.trace, note: 'static assembly at a different root slot' },
      { trace: unbegun.trace, note: 'retirement removes a child that never began' },
      ...Object.entries(failures).map(([mode, { trace }]) => ({
        trace,
        note: `scoped failure ${mode}`,
      })),
      { trace: failures.restart.assembly.trace, note: 'assembly after removing the failed root' },
      { trace: obsoleteFailure.trace, note: 'obsolete async startup failure and current retry' },
      {
        trace: optional.trace,
        note: 'optional service visibility, priority, tie and exact invocation pin',
      },
      {
        trace: inheritedOptional.trace,
        note: 'captured optional service inherited by scoped children',
      },
      {
        trace: inheritedChoices.trace,
        note: 'child inherits the current parent selection through absence, replacement and tie',
      },
      ...reentrantOptional.map(({ trace, refusedBefore, refusedBegins, replacement }) => ({
        trace,
        probes: refusedBegins.map((event) => ({
          index: trace.indexOf(refusedBefore),
          event,
          reason: 'begin a child from a stale inherited optional selection',
        })),
        note: replacement
          ? 'replacement child inherits the live fallback from its new parent'
          : 'stale inherited optional prevents the original child from beginning',
      })),
      { trace: optionalFailure.trace, note: 'optional selection scopes failure and retry' },
      { trace: optionalSupersededFailure.trace, note: 'optional publication diverts obsolete startup' },
      { trace: pendingFailureRestart.trace, note: 'restart waits through failed cleanup' },
    ])
    console.log(
      `Rocq scoped token erasure: ${scopedStates + compiledStates} matching concrete and erased observations.`,
    )
  },
  {
    queue: true,
    lexicalBinding: true,
    scoped: true,
    invocation: true,
    data: true,
    layeredValue: true,
    startup: true,
    direct: true,
    managedUpdate: true,
    chronological: true,
  },
)
