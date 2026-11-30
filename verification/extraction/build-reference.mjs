import { spawnSync } from 'node:child_process'
import { copyFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

const root = fileURLToPath(new URL('../../', import.meta.url))
const verification = fileURLToPath(new URL('../', import.meta.url))
const lock = JSON.parse(readFileSync(join(verification, 'rocq.lock.json'), 'utf8'))
if (
  lock.format !== 1 ||
  !/^[a-f0-9]{40}$/.test(lock.revision) ||
  lock.submodule !== 'formal/cordis-rocq' ||
  lock.kernelProtocol !== 2
) {
  throw new Error('verification/rocq.lock.json contains an unsupported lock.')
}

export const rocqRevision = lock.revision
export const kernelProtocol = lock.kernelProtocol
const defaultCheckout = resolve(root, lock.submodule)

function run(command, args, options) {
  const result = spawnSync(command, args, { encoding: 'utf8', maxBuffer: 32 * 1024 * 1024, ...options })
  if (result.error) throw new Error(`${command}: ${result.error.message}`, { cause: result.error })
  if (result.status !== 0) {
    throw new Error(
      `${command} ${args.join(' ')} exited ${result.status ?? result.signal}\n${result.stdout}${result.stderr}`,
    )
  }
  return result.stdout
}

function sources(project) {
  return readFileSync(project, 'utf8')
    .split('\n')
    .filter((line) => /^theories\/[\w/.]+\.v$/.test(line))
}

function checkPin(checkout) {
  const gitlink = run('git', ['-C', root, 'ls-files', '--stage', '--', lock.submodule]).trim()
  if (gitlink !== `160000 ${rocqRevision} 0\t${lock.submodule}`) {
    throw new Error(
      `verification/rocq.lock.json disagrees with the Git submodule entry for ${lock.submodule}.`,
    )
  }
  if (checkout === defaultCheckout) {
    let head
    try {
      head = run('git', ['-C', checkout, 'rev-parse', 'HEAD']).trim()
    } catch (error) {
      throw new Error(
        `Initialize the proof source with git submodule update --init ${lock.submodule}.`,
        { cause: error },
      )
    }
    if (head !== rocqRevision) {
      throw new Error(
        `The submodule is at ${head}, expected ${rocqRevision}. Run git submodule update --init ${lock.submodule}.`,
      )
    }
  }
}

function buildReplay(scratch, name, source, modules, compiler = 'ocamlopt') {
  copyFileSync(join(verification, 'conformance', source), join(scratch, name + '.ml'))
  const executable = join(scratch, process.platform === 'win32' ? name + '.exe' : name)
  run(compiler, ['-o', executable, ...modules, name + '.ml'], { cwd: scratch })
  return executable
}

/** Build from an immutable pinned archive, leaving both worktrees untouched. */
export async function withRocqReference(
  verify,
  {
    checkout = process.env.CORDIS_ROCQ ?? defaultCheckout,
    queue = false,
    scoped = false,
    invocation = false,
    data = false,
    startup = false,
    managedUpdate = false,
    chronological = false,
    direct = false,
    lexicalBinding = false,
    layeredValue = false,
  } = {},
) {
  const checkoutRoot = resolve(checkout)
  checkPin(checkoutRoot)
  const scratch = mkdtempSync(join(tmpdir(), 'cordis-rocq-reference-'))
  try {
    try {
      run('git', [
        '-C',
        checkoutRoot,
        'archive',
        '--format=tar',
        `--output=${join(scratch, 'source.tar')}`,
        rocqRevision,
        '_CoqProject',
        'theories',
        'errors',
        'keys',
        ...(invocation ? ['edsl/runtime'] : []),
      ])
    } catch (error) {
      throw new Error(
        `Set CORDIS_ROCQ to a checkout containing the locked revision ${rocqRevision}.\n${error.message}`,
        { cause: error },
      )
    }

    run('tar', ['-xf', 'source.tar'], { cwd: scratch })
    for (const path of sources(join(scratch, '_CoqProject'))) {
      run('rocq', ['compile', '-Q', 'theories', 'Cordis', path], { cwd: scratch })
    }
    const namespaces = [
      '-Q',
      'theories',
      'Cordis',
      '-Q',
      'errors/theories',
      'CordisErr',
      '-Q',
      'keys/theories',
      'CordisKeys',
    ]
    for (const extension of ['errors', 'keys']) {
      for (const path of sources(join(scratch, extension, '_CoqProject'))) {
        run('rocq', ['compile', ...namespaces, `${extension}/${path}`], { cwd: scratch })
      }
    }

    for (const proof of [
      'Extract.v',
      'ResourceExactnessBridge.v',
      'TokenErasure.v',
      'TokenContribBridge.v',
      'TokenErasureTrace.v',
      'FailureConfluence.v',
      'EffectElaboration.v',
      'ReportRouteRecoveryBoundary.v',
      'MandatoryContribution.v',
      'ReportRouteAuthority.v',
      'AnalysisEvidence.v',
      'AffineEffectSummary.v',
      'AffineOpaqueBusiness.v',
      'JellyCoverageCertificate.v',
      'PrimitiveGuardSummary.v',
      'InvocationLifetime.v',
      'InvocationReplay.v',
      'ManagedTimerReplay.v',
      'ManagedTimerExamples.v',
      'ManagedTimerExtract.v',
      'StartupLifetime.v',
      'ReactiveRetiredRank.v',
      'StartupReadBoundary.v',
      'ManagedUpdateRevision.v',
      'StartupScopeReservation.v',
      'EventSubscriptions.v',
      'StructuralKeys.v',
      'ScopedSelection.v',
      'MiddlewareOrder.v',
      'DirectLifecycle.v',
      'RollbackEnrollment.v',
      'ReactiveFinalQuiet.v',
      'CapabilityProjection.v',
      'PublishedObservation.v',
      'DirectGenerationBudget.v',
      'DirectPhaseRank.v',
      'DirectTableDomain.v',
      'DirectOwnership.v',
      'DirectStickyFailure.v',
      'DirectAttemptFrames.v',
      'ManagedUpdateReplay.v',
      'ReactiveAttemptBound.v',
      'RealmFlatten.v',
      'RealmReplay.v',
      'RealmLaneWitness.v',
      'RealmRankBoundary.v',
      'ContributionMembers.v',
      'ManagedProtocol.v',
      'ContributionBuckets.v',
    ]) {
      copyFileSync(join(verification, 'rocq', proof), join(scratch, proof))
      run('rocq', ['compile', ...namespaces, proof], { cwd: scratch })
    }
    writeFileSync(
      join(scratch, 'revision.ml'),
      `let pin = ${JSON.stringify(rocqRevision)}\nlet protocol = ${kernelProtocol}\n`,
    )
    const executable = buildReplay(scratch, 'replay', 'replay.ml', [
      'reference.mli',
      'reference.ml',
      'revision.ml',
    ])
    const extensionReplay = (proofs, driver, library, target, compiler, linked = []) => {
      for (const proof of proofs) {
        copyFileSync(join(verification, 'rocq', proof), join(scratch, proof))
        run('rocq', ['compile', '-Q', '.', '', ...namespaces, proof], { cwd: scratch })
      }
      const binary = buildReplay(
        scratch,
        target,
        driver,
        [`${library}.mli`, `${library}.ml`, ...linked],
        compiler,
      )
      return (input, args = []) => run(binary, args, { input })
    }
    const layeredValueReplay = layeredValue
      ? extensionReplay(
          ['LayeredValue.v', 'LayeredValueExtract.v'],
          'layered-value-replay.ml',
          'layered_value_reference',
          'layered_value_replay',
        )
      : undefined
    const lexicalBindingReplay = lexicalBinding
      ? extensionReplay(
          ['LexicalBindingFrames.v', 'LexicalBindingExtract.v'],
          'lexical-binding-replay.ml',
          'lexical_reference',
          'lexical_binding_replay',
          'ocamlc',
        )
      : undefined
    const queueReplay = queue
      ? extensionReplay(['QueueExtract.v'], 'queue-replay.ml', 'queue_reference', 'queue_replay')
      : undefined
    const scopedReplay = scoped
      ? extensionReplay(
          [
            'ScopedExtract.v',
            'ScopedAdmission.v',
            'ScopedSpawnConfluence.v',
            'ScopedTokenErasure.v',
            'ScopedTokenErasureTrace.v',
            'ScopedDynamicConfluence.v',
            'ScopedReplay.v',
          ],
          'scoped-replay.ml',
          'scoped_reference',
          'scoped_replay',
        )
      : undefined
    const invocationWire = 'invocation_wire.ml'
    const upstreamTimerRuntime = invocation ? join(scratch, 'edsl/runtime/rt.js') : undefined
    if (invocation) {
      copyFileSync(
        join(verification, 'conformance', 'invocation-wire.ml'),
        join(scratch, invocationWire),
      )
    }
    const invocationReplay = invocation
      ? extensionReplay(
          [],
          'invocation-replay.ml',
          'invocation_reference',
          'invocation_replay',
          undefined,
          [invocationWire],
        )
      : undefined
    const timerReplay = invocation
      ? extensionReplay(
          [],
          'managed-timer-replay.ml',
          'invocation_reference',
          'managed_timer_replay',
          undefined,
          [invocationWire],
        )
      : undefined
    const dataReplay = data
      ? extensionReplay([], 'data-replay.ml', 'data_reference', 'data_replay')
      : undefined
    const startupReplay = startup
      ? extensionReplay([], 'startup-replay.ml', 'startup_reference', 'startup_replay')
      : undefined
    const managedUpdateReplay = managedUpdate
      ? extensionReplay(
          [],
          'managed-update-replay.ml',
          'managed_update_reference',
          'managed_update_replay',
        )
      : undefined
    const directReplay =
      direct || chronological
        ? extensionReplay(
            [
              'ScopedFailureLabels.v',
              'ScopedOptionalLabels.v',
              'ScopedOptionalFailureLabels.v',
              'ScopedOptionalFailureExamples.v',
              'DirectScopedBegin.v',
              'DirectScopedPremises.v',
              'DirectScopedEndpoint.v',
              'DirectScopedAgreement.v',
              'CatalogRunTransport.v',
              'CatalogEndpointAgreement.v',
              'CatalogOptionalEndpoint.v',
              'SchedulerSweep.v',
              'ChronologicalBucketCut.v',
              'ReactiveCutAutomatic.v',
              'JointLifecycle.v',
              'InvocationResourceTrace.v',
              'JellyPrivateRelease.v',
              'JellyHandoffDecision.v',
              'JellyPublicationDecision.v',
              'JellyStartupDecision.v',
              'NativeResourceHandoff.v',
              'JellyTimerDecision.v',
              'ReactionReplay.v',
              'SourceScopeAuthority.v',
              'PublicationProjection.v',
              'LexicalRealmRank.v',
              'ReactiveCutJoint.v',
              'JointDirectProjection.v',
              'StagedRegistrationRollback.v',
              'OrderedContinuationHistory.v',
              'OrderedWitnessAuthority.v',
              'SourceScopeRefinement.v',
              'OrderedSourceMarks.v',
              'SourceForkMarks.v',
              'ProviderForkMarks.v',
              'JointGenerationBudget.v',
              'RankedRootViews.v',
              'DirectCatalogRank.v',
              'DirectSpawnBudget.v',
              'DirectChildAncestry.v',
              'JointSpawnBudget.v',
              'RootGenerationClose.v',
              'RootAttemptCause.v',
              'DirectCandidateStep.v',
              'OrderedLexicalAncestry.v',
              'FixedChildViews.v',
              'FixedChildIntermediate.v',
              'FixedChildClose.v',
              'FixedChildRetry.v',
              'DirectChildBeginBudget.v',
              'FixedChildBudget.v',
              'JointChildCapture.v',
              'DirectRetirementTopology.v',
              'DirectCandidateCausality.v',
              'RankedRootAttempt.v',
              'RankedRootBudget.v',
              'RankedRootCatalogBudget.v',
              'RankedRootBudgetExample.v',
              'JointRootAttempt.v',
              'GenerationRankRecurrence.v',
              'DirectGenerationComponent.v',
              'RankedVisibilityBudget.v',
              'RankedRootLevelBudget.v',
              'SelectedSpawnBudget.v',
              'RankedSpawnAllocation.v',
              'DirectBeginTallies.v',
              'RankedChildLevelBudget.v',
              'RankedGenerationBound.v',
              'JointRankedGenerationBound.v',
              'PublicationProjectionBounds.v',
              'RankedComputationProgress.v',
              'ProgressStutter.v',
              'DirectChildRetirement.v',
              'DirectRetirementFrontier.v',
              'SweptRetirementClosure.v',
              'SweptRetirementProgress.v',
              'DirectRetirementPotential.v',
              'DirectInitializationBudget.v',
              'DirectPhaseWorkBudget.v',
              'DirectLifecycleWorkBudget.v',
              'PublicationLifecycleWorkBudget.v',
              'DirectAdministrativeBudget.v',
              'RankedAdministrativeWork.v',
              'DirectControlWork.v',
              'DirectDisposeBudget.v',
              'RankedControlWork.v',
              'SweptRetirementDrain.v',
              'ConditionalSchedulerProgress.v',
              'FairSweptRetirement.v',
              'SweptAcknowledgment.v',
              'FairAcknowledgedRetirement.v',
              'SweptQuiescentRows.v',
              'FairDrainCompletion.v',
              'PhysicalRetirementOffers.v',
              'CheckedRetirementOffers.v',
              'ChronologicalPhysicalClean.v',
              'RetirementScheduling.v',
              'ActualSweepBoundary.v',
              'MixedScheduleProgress.v',
              'MixedDrainProgress.v',
              'MixedFairSchedule.v',
              'MixedDrainInterleaving.v',
              'ManagedCleanupBudget.v',
              'ManagedCleanupEndpoint.v',
              'ManagedCleanupChronology.v',
              'GuardedDrainProgress.v',
              'RetirementReceiptBridge.v',
              'TrackedRetirementReceipts.v',
              'RetirementPumpCoverage.v',
              'ForeignRetirementFrame.v',
              'QueuedCleanPersistence.v',
              'QueuedCleanHead.v',
              'CleanupFIFO.v',
              'CleanupHeadDelivery.v',
              'CleanupReadyIntake.v',
              'CheckedRetirementProfile.v',
              'QueuedGuardedDelivery.v',
              'RetirementBarrier.v',
              'RetirementBarrierFIFO.v',
              'RoutingBatchClean.v',
              'RouteBoundaryClean.v',
              'CleanupCheckpointDelivery.v',
              'RoutedCleanupDelivery.v',
              'RoutingBlockParser.v',
              'ReactionStartupReplay.v',
              'ReactionChronology.v',
              'ReactionSweepProjection.v',
              'ReactionPublication.v',
              'ReactionRetirement.v',
              'HostIngress.v',
              'HostIngressRegistration.v',
              'HostResourceExit.v',
              'RetainedResourceFrontier.v',
              'ProviderRebinding.v',
              'JointLifecycleExtract.v',
              'GuardedLocalDischarge.v',
              'RankedGuardedChronology.v',
              'RankedLocalDischarge.v',
              'CatalogedCallback.v',
              'CyclicOptionalCutWitness.v',
              'RealmReplayWitness.v',
              'OrderedBatchTrace.v',
              'JellyMiddlewareDecision.v',
              'LocalScopeIntersect.v',
              'IntersectSubjectCapture.v',
              'ReactionLifetimeTrace.v',
              'ReactionStartupLifetimeTrace.v',
            ],
            'direct-lifecycle-replay.ml',
            'joint_reference',
            'direct_lifecycle_replay',
            'ocamlc',
          )
        : undefined
    const qualifiedIntersectReplay = chronological
      ? extensionReplay(
          [
            'QualifiedIntersectCapture.v',
            'JellyReactionDecision.v',
            'QualifiedIntersectExamples.v',
            'PendingIntersectAttachment.v',
            'PendingIntersectExamples.v',
            'UnbegunNativeRemove.v',
            'UnbegunDirectProjection.v',
            'PendingNativePrefix.v',
            'PendingNativeAttach.v',
            'UnbegunAttachmentTrajectory.v',
            'UnbegunNativeBegin.v',
            'QualifiedIntersectExtract.v',
          ],
          'qualified-intersect-replay.ml',
          'qualified_intersect_reference',
          'qualified_intersect_replay',
          'ocamlc',
        )
      : undefined
    const checkSourceEvidence = (proof, source) => {
      writeFileSync(join(scratch, proof), source)
      run('rocq', ['compile', '-Q', '.', '', ...namespaces, proof], { cwd: scratch })
    }
    return await verify((input) => run(executable, [], { input }), {
      executable,
      checkOwnPaths: (source) => checkSourceEvidence('OwnPathSourceWitness.v', source),
      checkManagedRelease: (source) => checkSourceEvidence('ManagedReleaseSourceWitness.v', source),
      queueReplay,
      lexicalBindingReplay,
      layeredValueReplay,
      scopedReplay,
      invocationReplay,
      timerReplay,
      upstreamTimerRuntime,
      dataReplay,
      startupReplay,
      managedUpdateReplay,
      directReplay,
      qualifiedIntersectReplay,
      directScopedReplay: directReplay && ((input) => directReplay(input, ['shadow'])),
      chronologicalReplay: chronological && ((input) => directReplay(input, ['reactive'])),
      retirementSchedulingReplay:
        chronological && ((input) => directReplay(input, ['retirement-scheduling'])),
      retirementBlockReplay: chronological && ((input) => directReplay(input, ['retirement-blocks'])),
      reactionReplay: directReplay && ((input) => directReplay(input, ['reactions'])),
      reactionRetirementReplay:
        chronological && ((input) => directReplay(input, ['reaction-retirement'])),
    })
  } finally {
    rmSync(scratch, { recursive: true, force: true })
  }
}
