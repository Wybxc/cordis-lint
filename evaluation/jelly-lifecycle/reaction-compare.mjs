import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join, relative, resolve } from 'node:path'
import { parseArgs } from 'node:util'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import * as cordisSafe from '../../packages/cordis-safe/lib/index.js'
import {
  analyzeEffectsSource,
  auditJellyCoverage,
  inspectJellyProject,
  inspectReactionSourceAuthority,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'
import { parseProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/project.js'
import {
  inspectReactionCoverage,
  refineReactions,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-reaction-coverage.js'
import { runScopedReactionEvidence } from '../../examples/dsh-free-search-settings/fixture/scoped-reactions.mjs'

const script = fileURLToPath(import.meta.url)
const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const fixture = 'examples/dsh-free-search-settings/fixture/'
const entry = fixture + 'scoped-reactions.mjs'
const entryFunction = 'runScopedReactionEvidence'
const digest = (text) => createHash('sha256').update(text).digest('hex')
const roles = ['subject-first', 'owner-first', 'both']
const sameSpan = (left, right) =>
  left?.file === right.file &&
  left.start === right.start &&
  left.end === right.end &&
  left.sha256 === right.sha256

function authoredSubjects(source) {
  const file = realpathSync(source.fileName)
  const sha256 = digest(source.text)
  const span = (node) => ({ file, sha256, start: node.getStart(source), end: node.getEnd() })
  const calls = []
  const definitions = new Map()
  const functions = new Map()
  const visit = (node) => {
    if (ts.isCallExpression(node)) calls.push(node)
    if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer)
      definitions.set(node.name.text, node.initializer)
    if (ts.isFunctionDeclaration(node) && node.name) functions.set(node.name.text, node)
    ts.forEachChild(node, visit)
  }
  visit(source)
  const [attachment, refusal] = calls.filter(
    ({ expression }) => expression.getText(source) === 'runtime.react',
  )
  assert.ok(attachment && refusal)
  assert.deepEqual(
    attachment.arguments.slice(0, 3).map((node) => node.getText(source)),
    ['plugin.handle', 'Restriction', 'subject.handle'],
  )
  const [install] = calls.filter(({ expression }) => expression.getText(source) === 'runtime.install')
  const callers = calls.filter(({ expression }) => expression.getText(source) === 'attach')
  assert.equal(callers.length, roles.length)
  assert.deepEqual(
    callers.map(({ arguments: args }) => args.map((node) => node.getText(source))),
    [
      ['first', 'alpha'],
      ['first', 'beta'],
      ['second', 'replacement'],
    ],
  )
  const refused = calls.filter(({ expression }) => expression.getText(source) === 'refused')
  assert.equal(refused.length, 5)
  const owner = definitions.get('Plugin')
  const subject = definitions.get('AgentScope')
  const component = definitions.get('Restriction')
  const service = definitions.get('Scope')
  const projection = definitions.get('Subject')
  const runtime = definitions.get('runtime')
  assert.ok(owner && ts.isCallExpression(owner))
  assert.ok(subject && component && ts.isCallExpression(component) && install)
  assert.ok(service && projection && runtime)
  const descriptor = owner.arguments[0]
  const activation = component.arguments[1]
  assert.ok(ts.isObjectLiteralExpression(descriptor) && ts.isArrowFunction(activation))
  const reactions = descriptor.properties.find(({ name }) => name?.getText(source) === 'reactions')
  assert.ok(
    reactions &&
      ts.isPropertyAssignment(reactions) &&
      ts.isArrayLiteralExpression(reactions.initializer),
  )
  const [declaration, ...otherDeclarations] = reactions.initializer.elements
  assert.ok(declaration && ts.isObjectLiteralExpression(declaration))
  assert.deepEqual(otherDeclarations, [])
  const installHelper = functions.get('install')
  const agentHelper = functions.get('agent')
  const attachHelper = functions.get('attach')
  assert.ok(installHelper && agentHelper && attachHelper)
  const [agentInstall] = calls.filter(
    ({ expression, arguments: args }) =>
      expression.getText(source) === 'install' && args[0].getText(source) === 'AgentScope',
  )
  assert.ok(agentInstall)
  const paths = callers.map((caller) => {
    const [installer, watched] = caller.arguments.map((argument) =>
      definitions.get(argument.getText(source)),
    )
    assert.ok(installer && watched && ts.isCallExpression(installer) && ts.isCallExpression(watched))
    assert.equal(installer.expression.getText(source), 'install')
    assert.equal(watched.expression.getText(source), 'agent')
    return {
      caller: span(caller),
      owner: {
        component: span(owner),
        install: span(install),
        frames: [{ site: span(installer), entry: span(installHelper) }],
      },
      subject: {
        component: span(subject),
        install: span(install),
        frames: [
          { site: span(watched), entry: span(agentHelper) },
          { site: span(agentInstall), entry: span(installHelper) },
        ],
      },
    }
  })
  return {
    attachment: span(attachment),
    refusal: span(refusal),
    declaration: span(declaration),
    component: span(component),
    runtime: span(runtime),
    service: span(service),
    projection: span(projection),
    activation: span(activation),
    install: span(install),
    attachHelper: span(attachHelper),
    paths,
  }
}

async function measure(run) {
  const start = performance.now()
  const result = await run()
  return { result, elapsedMs: Number((performance.now() - start).toFixed(1)) }
}

function relativeSpan(span) {
  return { ...span, file: relative(root, span.file) }
}

function tracePosition(events, predicate) {
  const positions = events.flatMap((event, position) => (predicate(event) ? [position] : []))
  assert.equal(positions.length, 1, 'Expected one exact lifecycle receipt')
  return positions[0]
}

async function traceReactionScenario() {
  const original = await runScopedReactionEvidence()
  const attempts = []
  const api = {
    ...cordisSafe,
    createLifecycleRuntime(options) {
      const runtime = cordisSafe.createLifecycleRuntime(options)
      const installations = new WeakMap()
      return Object.freeze({
        install(component, configuration, options) {
          const handle = runtime.install(component, configuration, options)
          const row = runtime
            .inspect()
            .instances.find(
              ({ scope }) =>
                scope.length === 1 && scope[0][0] === 'root' && scope[0][1] === options.instance,
            )
          assert.ok(row?.phase === 'active')
          installations.set(handle, {
            instance: row.instance,
            generation: row.generation,
            slot: options.instance,
          })
          return handle
        },
        react(ownerHandle, component, subjectHandle, configuration) {
          const owner = installations.get(ownerHandle)
          const subject = installations.get(subjectHandle)
          assert.ok(owner && subject)
          const before = runtime.inspect()
          const active = ({ generation }) =>
            before.instances.some((row) => row.generation === generation && row.phase === 'active')
          const activeSubjectSlot = before.instances.find(
            ({ scope, phase }) =>
              phase === 'active' &&
              scope.length === 1 &&
              scope[0][0] === 'root' &&
              scope[0][1] === subject.slot,
          )
          const attempt = {
            owner,
            subject,
            ownerActive: active(owner),
            subjectActive: active(subject),
            subjectSlotGeneration: activeSubjectSlot?.generation ?? null,
          }
          try {
            const handle = runtime.react(ownerHandle, component, subjectHandle, configuration)
            attempts.push({ ...attempt, outcome: 'attached' })
            return handle
          } catch (error) {
            assert.ok(error instanceof TypeError)
            assert.match(error.message, /two live endpoint generations/)
            assert.deepEqual(runtime.inspect(), before)
            attempts.push({ ...attempt, outcome: 'refused' })
            throw error
          }
        },
        inspect: runtime.inspect.bind(runtime),
        requestDispose: runtime.requestDispose.bind(runtime),
        dispose: runtime.dispose.bind(runtime),
        takeLifecycleTrace: runtime.takeLifecycleTrace.bind(runtime),
        takeChronologicalTrace: runtime.takeChronologicalTrace.bind(runtime),
      })
    },
  }
  const observed = await runScopedReactionEvidence(api)
  assert.deepEqual(observed.attachments, original.attachments)
  assert.deepEqual(observed.audit.toSorted(), original.audit.toSorted())
  const { trace, chronology, attachments, audit } = observed
  assert.deepEqual(
    chronology.filter(({ kind }) => kind === 'lifecycle').map(({ event }) => event),
    trace,
  )
  const admitted = attempts.filter(({ outcome }) => outcome === 'attached')
  const denied = attempts.filter(({ outcome }) => outcome === 'refused')
  assert.equal(admitted.length, roles.length)
  assert.equal(attachments.length, roles.length)
  assert.equal(denied.length, 5)
  assert.ok(denied.every(({ ownerActive, subjectActive }) => !ownerActive || !subjectActive))
  assert.ok(admitted.every(({ ownerActive, subjectActive }) => ownerActive && subjectActive))

  const grouped = attachments.map((attachment, index) => {
    const { instance, service, owner, subject } = attachment
    const { owner: installer, subject: watched } = admitted[index]
    const attach = tracePosition(trace, (event) => event === attachment)
    const begin = tracePosition(trace, (event) => event.kind === 'begin' && event.instance === instance)
    const child = trace[begin]
    assert.ok(begin > attach)
    assert.deepEqual(child.view, [[service, subject]])
    assert.deepEqual([installer.generation, watched.generation], [owner, subject])

    const finishPosition = (generation) =>
      tracePosition(trace, (event) => event.kind === 'finish' && event.generation === generation)
    const closePosition = (generation) =>
      tracePosition(trace, (event) => event.kind === 'close' && event.generation === generation)
    const childFinish = finishPosition(child.generation)
    const childRemove = tracePosition(
      trace,
      (event) => event.kind === 'remove' && event.instance === instance,
    )
    const ownerClose = closePosition(owner)
    const subjectClose = closePosition(subject)
    const firstClose = trace[Math.min(ownerClose, subjectClose)]
    assert.ok(firstClose.generations.includes(child.generation))
    assert.ok(childFinish < childRemove)
    assert.ok(childRemove < finishPosition(subject) && childRemove < finishPosition(owner))
    if (roles[index] === 'subject-first')
      assert.ok(subjectClose < childRemove && childRemove < ownerClose)
    if (roles[index] === 'owner-first')
      assert.ok(ownerClose < childRemove && childRemove < subjectClose)
    if (roles[index] === 'both') assert.ok(ownerClose < childRemove && subjectClose < childRemove)
    return {
      role: roles[index],
      owner,
      subject,
      child: child.generation,
      instance,
      service,
      attach,
      begin,
      ownerClose,
      subjectClose,
      childRemove,
    }
  })
  const [initial, , replacement] = admitted
  assert.equal(initial.subject.slot, replacement.subject.slot)
  assert.notEqual(initial.subject.generation, replacement.subject.generation)
  const stale = denied.find(
    ({ owner, subject }) =>
      owner.generation === replacement.owner.generation &&
      subject.generation === initial.subject.generation,
  )
  assert.ok(stale?.ownerActive && !stale.subjectActive)
  assert.equal(stale.subjectSlotGeneration, replacement.subject.generation)
  return {
    scenario: 'unchanged DSH tool restriction with observed runtime calls',
    directReceipts: trace.length,
    chronologicalReceipts: chronology.length,
    attachments: grouped,
    refused: denied,
    teardown: audit,
  }
}

function runtimeProbe(directory) {
  const output = join(directory, 'runtime.json')
  const scenario = spawnSync(process.execPath, [script, '--runtime-oracle', output], {
    encoding: 'utf8',
    timeout: 90_000,
    maxBuffer: 4 * 1024 * 1024,
  })
  if (scenario.error) throw scenario.error
  assert.equal(scenario.status, 0, scenario.stderr + scenario.stdout)
  return JSON.parse(readFileSync(output, 'utf8'))
}

function graphSummary(observations, subjects) {
  const match = (site, target) =>
    observations.some(
      (row) => sameSpan(row.site, site) && row.targets.some((entry) => sameSpan(entry, target)),
    )
  return {
    ordinaryAttachCallers: subjects.paths.filter(({ caller }) => match(caller, subjects.attachHelper))
      .length,
    childActivationTargets: Number(match(subjects.attachment, subjects.activation)),
    exactTargetsAtRefusedSite:
      observations.find(({ site }) => sameSpan(site, subjects.refusal))?.targets.map(relativeSpan) ??
      [],
  }
}

function decisionSummary({ source, verdict, missing, conditionalOn, premises, slots }) {
  return {
    site: relativeSpan(source.site),
    verdict,
    ...(missing && { missing }),
    ...(conditionalOn && { conditionalOn, premises }),
    slots: slots.map(({ kind, status, demand }) => ({
      kind,
      status,
      ...(demand.callers.length && { caller: relativeSpan(demand.callers[0]) }),
      ...(demand.evidence.kind === 'known' && { target: relativeSpan(demand.evidence.target) }),
    })),
  }
}

function expectDelivery(delivery, path, subjects) {
  for (const [role, expected] of Object.entries({
    site: subjects.attachment,
    caller: path.caller,
    entry: subjects.activation,
    runtime: subjects.runtime,
    declaration: subjects.declaration,
    component: subjects.component,
    service: subjects.service,
    projection: subjects.projection,
  })) {
    assert.ok(sameSpan(delivery[role], expected), role)
  }
  for (const role of ['owner', 'subject']) {
    const expected = path[role]
    const candidate = delivery[role]
    assert.ok(sameSpan(candidate.component, expected.component), role + ' component')
    assert.ok(sameSpan(candidate.install, expected.install), role + ' install')
    assert.equal(candidate.frames.length, expected.frames.length, role + ' frame count')
    for (const [index, frame] of candidate.frames.entries()) {
      assert.ok(sameSpan(frame.site, expected.frames[index].site), role + ' call frame')
      assert.ok(sameSpan(frame.entry, expected.frames[index].entry), role + ' helper frame')
    }
    assert.ok(delivery[role + 'Candidates'].some((span) => sameSpan(span, expected.component)))
  }
  assert.deepEqual(delivery.status, { owner: 'flowed', subject: 'flowed', activation: 'flowed' })
}

export async function compareDshReactions(engineDir, { candidateOutput } = {}) {
  const directory = mkdtempSync(join(tmpdir(), 'cordis-jelly-reaction-'))
  try {
    const config = join(directory, 'tsconfig.json')
    writeFileSync(
      config,
      JSON.stringify({
        extends: resolve(root, 'tsconfig.base.json'),
        compilerOptions: {
          allowJs: true,
          checkJs: false,
          types: ['node'],
          typeRoots: [resolve(root, 'node_modules/@types')],
          allowImportingTsExtensions: true,
        },
        files: [resolve(root, entry)],
      }),
    )
    const parsed = parseProject(config)
    const program = ts.createProgram({ rootNames: parsed.fileNames, options: parsed.options })
    assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
    const source = program.getSourceFile(resolve(root, entry))
    assert.ok(source)
    const subjects = authoredSubjects(source)
    const a = await measure(() => ({
      effects: analyzeEffectsSource(program, source),
      source: [subjects.attachment, subjects.refusal].map(({ start: offset }) =>
        inspectReactionSourceAuthority(program, source, { entry: entryFunction, offset }),
      ),
    }))
    assert.equal(a.result.effects.verdict, 'unknown')
    const [positive, negative] = a.result.source
    assert.equal(positive.status, 'candidate')
    assert.equal(negative.status, 'unknown')
    assert.deepEqual(
      positive.evidence.paths.map(({ call }) => call.offset),
      subjects.paths.map(({ caller }) => caller.start),
    )
    const b = await measure(() =>
      analyzeJelly({
        engineDir,
        baseDir: root,
        projectConfig: config,
        entries: [entry],
        queries: [
          subjects.attachment,
          subjects.refusal,
          subjects.install,
          ...subjects.paths.map(({ caller }) => caller),
        ],
        timeoutSeconds: 90,
        spread: true,
      }),
    )
    assert.equal(b.result.diagnostics.incomplete, false)
    const sourceProof = inspectReactionCoverage(program)
    const c = await measure(() =>
      inspectJellyProject(config, {
        engineDir,
        baseDir: root,
        entry,
        reactions: true,
        timeoutSeconds: 90,
      }),
    )
    const graph = c.result.engine
    assert.deepEqual(graph.engine, b.result.engine)
    assert.equal(graph.diagnostics.incomplete, false)
    const rawGraph = graphSummary(b.result.raw, subjects)
    const augmentedGraph = graphSummary(graph.augmented, subjects)
    assert.deepEqual(graphSummary(graph.raw, subjects), rawGraph)
    assert.equal(rawGraph.ordinaryAttachCallers, 3)
    assert.equal(rawGraph.childActivationTargets, 0)
    assert.equal(augmentedGraph.childActivationTargets, 1)
    const activationEdges = graph.modeledCalls.filter(({ kind }) => kind === 'reaction-activation')
    assert.equal(activationEdges.length, 1)
    assert.ok(sameSpan(activationEdges[0].site, subjects.attachment))
    assert.ok(sameSpan(activationEdges[0].entry, subjects.activation))

    const deliveries = graph.reactionDeliveries
    assert.equal(deliveries.length, subjects.paths.length)
    for (const path of subjects.paths) {
      const delivery = deliveries.find(({ caller }) => sameSpan(caller, path.caller))
      assert.ok(delivery)
      expectDelivery(delivery, path, subjects)
    }
    const refine = (engine) =>
      refineReactions(sourceProof.reactions, auditJellyCoverage(sourceProof.demands, engine))
    const selected = (rows, site) => {
      const row = rows.find(({ source }) => sameSpan(source.site, site))
      assert.ok(row)
      return row
    }
    const d = await measure(() => refine(graph))
    const verified = selected(d.result, subjects.attachment)
    assert.equal(verified.verdict, 'verified')
    assert.equal(verified.conditionalOn, 'runtime-admits-exact-endpoints')
    assert.equal(verified.slots.length, deliveries.length * 3)
    assert.equal(selected(d.result, subjects.refusal).verdict, 'unknown')
    assert.deepEqual(c.result.reactions.map(decisionSummary), d.result.map(decisionSummary))

    const controls = []
    for (const [index, delivery] of deliveries.entries()) {
      for (const role of ['owner', 'subject', 'activation']) {
        const changed = { ...delivery, status: { ...delivery.status, [role]: 'open' } }
        const weakened = { ...graph, reactionDeliveries: deliveries.with(index, changed) }
        const result = selected(refine(weakened), subjects.attachment)
        assert.equal(result.verdict, 'unknown')
        assert.equal(result.missing, 'reaction-' + role)
        controls.push({ caller: relativeSpan(delivery.caller), dropped: role, verdict: result.verdict })
      }
    }
    const [first, second] = deliveries
    for (const [changedRole, changed] of [
      ['swapped endpoints', { ...first, owner: first.subject, subject: first.owner }],
      ['wrong context', { ...first, caller: second.caller }],
    ]) {
      const weakened = { ...graph, reactionDeliveries: deliveries.with(0, changed) }
      const result = selected(refine(weakened), subjects.attachment)
      assert.equal(result.verdict, 'unknown')
      controls.push({ changed: changedRole, missing: result.missing, verdict: result.verdict })
    }
    const oracle = runtimeProbe(directory)
    if (candidateOutput) writeFileSync(candidateOutput, JSON.stringify(c.result) + '\n')
    return {
      schema: 1,
      node: process.version,
      typescript: ts.version,
      jelly: b.result.engine,
      inputDigests: Object.fromEntries(
        [
          entry,
          fixture + 'scoped-tools.mjs',
          fixture + 'package-lock.json',
          'packages/cordis-safe/lib/effects/runtime.js',
        ].map((file) => [file, digest(readFileSync(resolve(root, file)))]),
      ),
      A: {
        effects: a.result.effects.verdict,
        coverage: a.result.effects.coverage,
        authority: positive.status,
        paths: positive.evidence.paths.map(({ call }) => call.line),
        unsupportedRefusal: negative.status,
        elapsedMs: a.elapsedMs,
      },
      B: {
        property: 'unknown',
        elapsedMs: b.elapsedMs,
        graph: rawGraph,
        diagnostics: b.result.diagnostics,
      },
      C: {
        property: 'unknown',
        elapsedMs: c.elapsedMs,
        graph: augmentedGraph,
        modeledChildTargets: activationEdges.length,
        contextualDeliveryRoles: verified.slots.length,
        diagnostics: graph.diagnostics,
        roleCandidates: deliveries.map(({ caller, status, ownerCandidates, subjectCandidates }) => ({
          caller: relativeSpan(caller),
          status,
          ownerCandidates: ownerCandidates.map(relativeSpan),
          subjectCandidates: subjectCandidates.map(relativeSpan),
        })),
      },
      D: {
        elapsedMs: d.elapsedMs,
        selected: decisionSummary(verified),
        unsupportedRefusal: decisionSummary(selected(d.result, subjects.refusal)),
        controls,
      },
      oracle,
    }
  } finally {
    rmSync(directory, { recursive: true, force: true })
  }
}

if (process.argv[1] && realpathSync(process.argv[1]) === script) {
  if (process.argv[2] === '--runtime-oracle') {
    writeFileSync(process.argv[3], JSON.stringify(await traceReactionScenario()))
  } else {
    const { values } = parseArgs({
      options: {
        jelly: { type: 'string' },
        output: { type: 'string' },
        'candidate-output': { type: 'string' },
      },
    })
    if (!values.jelly) throw new TypeError('Supply --jelly <checkout> for the pinned Jelly engine.')
    const report = await compareDshReactions(resolve(values.jelly), {
      candidateOutput: values['candidate-output'],
    })
    const encoded = JSON.stringify(report, null, 2) + '\n'
    if (values.output) writeFileSync(values.output, encoded)
    else process.stdout.write(encoded)
  }
}
