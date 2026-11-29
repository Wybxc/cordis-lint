import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import ts from 'typescript'
import {
  analyzeEffectsSource,
  inspectEffectsCertificates,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import { runLexicalGuardedEvidence } from './lexical-guarded-evidence.mjs'
import { observeGuardedLexicalReadsInChild } from './lexical-guarded-reads.mjs'
import { checkReplay } from './direct-lifecycle.mjs'

function locusKey({ start, end }) {
  return start + ':' + end
}

function checkedSources(program, sources) {
  const seen = new Set()
  return sources.map(({ file, sha256 }) => {
    const source = program.getSourceFile(file)
    assert.ok(source && !source.isDeclarationFile)
    assert.ok(!program.isSourceFileFromExternalLibrary(source))
    assert.ok(!seen.has(file), 'The certificate must list each source once.')
    seen.add(file)
    for (const bytes of [source.text, readFileSync(file)]) {
      assert.equal(createHash('sha256').update(bytes).digest('hex'), sha256, file)
    }
    const positions = new Map()
    function index(node) {
      const key = locusKey({ start: node.getStart(source), end: node.end })
      const bucket = positions.get(key)
      if (bucket) bucket.push(node)
      else positions.set(key, [node])
      ts.forEachChild(node, index)
    }
    index(source)
    return positions
  })
}

function exactNode(sources, locus, predicate, description) {
  const matches = sources[locus.source]?.get(locusKey(locus))?.filter(predicate) ?? []
  assert.equal(matches.length, 1, description)
  return matches[0]
}

function word(value) {
  assert.ok(Number.isSafeInteger(value) && value >= 0 && value <= 1_000_000)
  return String(value)
}

function valueWord(value) {
  switch (value.kind) {
    case 'boolean':
      assert.equal(typeof value.value, 'boolean')
      return `bool:${value.value}`
    case 'numeric':
      assert.match(value.bits, /^[0-9a-f]{16}$/)
      return 'f64:' + value.bits
    case 'closure':
      return 'closure:' + word(value.closure)
    case 'undefined':
    case 'opaque':
      return value.kind
    default:
      assert.fail('Unknown certificate value.')
  }
}

function initExpression(name, frame) {
  const declaration = name.parent
  if (ts.isVariableDeclaration(declaration)) return declaration.initializer
  if (ts.isParameter(declaration) && frame.call) {
    const runtimeParameters = declaration.parent.parameters.filter(
      ({ name }) => !ts.isIdentifier(name) || name.text !== 'this',
    )
    return frame.call.arguments[runtimeParameters.indexOf(declaration)]
  }
}

function unwrap(node) {
  while (
    node &&
    (ts.isParenthesizedExpression(node) ||
      ts.isAsExpression(node) ||
      ts.isSatisfiesExpression(node) ||
      ts.isTypeAssertionExpression(node) ||
      ts.isNonNullExpression(node))
  ) {
    node = node.expression
  }
  return node
}

function primitiveLiteralWord(expression) {
  const node = unwrap(expression)
  if (!node) return
  if (node.kind === ts.SyntaxKind.TrueKeyword || node.kind === ts.SyntaxKind.FalseKeyword) {
    return 'bool:' + (node.kind === ts.SyntaxKind.TrueKeyword)
  }
  const signed =
    ts.isPrefixUnaryExpression(node) &&
    ts.isNumericLiteral(node.operand) &&
    (node.operator === ts.SyntaxKind.MinusToken || node.operator === ts.SyntaxKind.PlusToken)
  if (ts.isNumericLiteral(node) || signed) {
    const number = signed
      ? (node.operator === ts.SyntaxKind.MinusToken ? -1 : 1) * Number(node.operand.text)
      : Number(node.text)
    const bits = Buffer.alloc(8)
    bits.writeDoubleBE(number)
    return 'f64:' + bits.toString('hex')
  }
}

const callable = (node) =>
  ts.isArrowFunction(node) ||
  ts.isFunctionExpression(node) ||
  ts.isFunctionDeclaration(node) ||
  ts.isMethodDeclaration(node)

// These are wire tags from LexicalBindingExtract.v.
const comparisons = new Map([
  [ts.SyntaxKind.LessThanToken, 0],
  [ts.SyntaxKind.LessThanEqualsToken, 1],
  [ts.SyntaxKind.GreaterThanToken, 2],
  [ts.SyntaxKind.GreaterThanEqualsToken, 3],
  [ts.SyntaxKind.EqualsEqualsEqualsToken, 4],
  [ts.SyntaxKind.ExclamationEqualsEqualsToken, 5],
])

function containingCallable(node) {
  for (let parent = node.parent; parent; parent = parent.parent) {
    if (callable(parent)) return parent
  }
}

function precedingRead(reads, current, event, expression) {
  const target = unwrap(expression)
  if (!ts.isIdentifier(target)) return
  const key = locusKey({ start: target.getStart(), end: target.end })
  return reads.get(current.id + '/' + event.source + '/' + key)
}

function checkedGuard(reads, current, event, expression) {
  let target = unwrap(expression)
  let negated = false
  while (ts.isPrefixUnaryExpression(target) && target.operator === ts.SyntaxKind.ExclamationToken) {
    target = unwrap(target.operand)
    negated = !negated
  }
  const read = precedingRead(reads, current, event, target)
  const address = ({ frame, slot, defining }) => [word(frame), word(slot), word(defining)]
  if (read?.value.kind === 'boolean') {
    return ['read', ...address(read), 'bool:' + (event.result !== negated)]
  }
  if (!ts.isBinaryExpression(target)) return
  const operator = comparisons.get(target.operatorToken.kind)
  if (operator === undefined) return
  for (const reversed of [false, true]) {
    const selected = unwrap(reversed ? target.right : target.left)
    const other = unwrap(reversed ? target.left : target.right)
    if (
      (operator === 4 || operator === 5) &&
      ts.isTypeOfExpression(selected) &&
      ts.isStringLiteral(other)
    ) {
      const typed = precedingRead(reads, current, event, selected.expression)
      if (typed && typed.value.kind !== 'opaque') {
        const invert = negated !== (operator === 5)
        if (other.text === 'number') {
          return ['check-is-number', ...address(typed), invert, event.result]
        }
        if (other.text === 'boolean') {
          assert.equal(event.result !== invert, typed.value.kind === 'boolean', 'Checked Boolean type.')
          return ['read', ...address(typed), valueWord(typed.value)]
        }
      }
    }
    const pivot = primitiveLiteralWord(other)
    const observed = precedingRead(reads, current, event, selected)
    if (pivot?.startsWith('f64:') && observed?.value.kind === 'numeric') {
      return ['check-order', ...address(observed), pivot, operator, reversed, negated, event.result]
    }
  }
}

const effectDeclaration = new URL('../../packages/cordis-safe/lib/effects/', import.meta.url)

function checkManagedCall(checker, call, action) {
  const declaration = checker.getResolvedSignature(call)?.declaration
  assert.ok(declaration)
  const file = realpathSync(declaration.getSourceFile().fileName)
  if (action === 'register') {
    assert.equal(file, realpathSync(new URL('service-protocol.d.ts', effectDeclaration)))
    assert.ok(ts.isFunctionTypeNode(declaration))
    let owner = declaration.parent
    while (ts.isConditionalTypeNode(owner)) owner = owner.parent
    assert.ok(ts.isTypeAliasDeclaration(owner) && owner.name.text === 'RegistrationMember')
  } else {
    assert.equal(file, realpathSync(new URL('definitions.d.ts', effectDeclaration)))
    assert.ok(ts.isMethodSignature(declaration) && ts.isIdentifier(declaration.name))
    assert.ok(ts.isInterfaceDeclaration(declaration.parent))
    assert.equal(declaration.parent.name.text, 'ActivationScope')
    assert.equal(declaration.name.text, action, 'Managed call action.')
  }
}

/** Check source spans and real compiler symbols before constructing any model commands. */
export function lexicalBindingCommands(program, certificate) {
  assert.equal(certificate.profile, 'finite-lexical-callback-v1')
  assert.ok(certificate.events.length > 0 && certificate.events.length <= 4096)
  const sources = checkedSources(program, certificate.sources)
  const checker = program.getTypeChecker()
  const declarations = new Map()
  const bySymbol = new Map()
  for (const { slot, declaration } of certificate.bindings) {
    const name = exactNode(sources, declaration, ts.isIdentifier, 'Exact declared binding name.')
    const symbol = checker.getSymbolAtLocation(name)
    assert.ok(symbol?.valueDeclaration?.name === name, 'The slot must name its actual declaration.')
    assert.ok(!declarations.has(slot) && !bySymbol.has(symbol))
    declarations.set(slot, { name, symbol })
    bySymbol.set(symbol, slot)
  }
  exactNode(sources, certificate.component, ts.isCallExpression, 'Exact component definition.')
  const callback = exactNode(sources, certificate.callback, callable, 'Exact entered callback.')
  const active = []
  const frames = new Map()
  const closures = new Map()
  const commands = []
  const managed = []
  const capabilities = new Set()
  const reads = new Map()
  let checkedGuards = 0
  let uncheckedGuards = 0
  let foreignOwnerProbe = 0
  let wrongValueProbe = 0
  let reinitializeProbe = 0

  for (const event of certificate.events) {
    const current = active.at(-1)
    const fields = [event.kind]
    switch (event.kind) {
      case 'enter-root':
      case 'invoke': {
        const root = event.kind === 'enter-root'
        assert.equal(root, frames.size === 0)
        assert.ok(!frames.has(event.frame))
        assert.ok(event.slots.every((slot) => declarations.has(slot)))
        let frame
        if (root) {
          const entered = exactNode(sources, event, callable, 'Entered root callable.')
          assert.equal(entered, callback)
          frame = { id: event.frame, declaration: callback }
        } else {
          assert.ok(current && closures.has(event.closure))
          const call = exactNode(sources, event, ts.isCallExpression, 'Exact nested call expression.')
          const declaration = closures.get(event.closure)
          const callee = unwrap(call.expression)
          if (callee !== declaration) {
            const target = precedingRead(reads, current, event, callee)?.value
            assert.equal(target?.kind, 'closure', 'A nested call must target the checked closure.')
            assert.equal(target.closure, event.closure)
          }
          frame = { id: event.frame, declaration, call }
          fields.push(word(event.closure))
        }
        frames.set(event.frame, frame)
        active.push(frame)
        fields.push(word(event.frame), event.slots.map(word).join(',') || '-')
        break
      }
      case 'capture': {
        assert.equal(event.defining, current?.id)
        assert.ok(!closures.has(event.closure))
        closures.set(event.closure, exactNode(sources, event, callable, 'Exact captured callable.'))
        fields.push(word(event.closure))
        break
      }
      case 'initialize':
      case 'read-value': {
        assert.equal(event.frame, current?.id)
        const binding = declarations.get(event.slot)
        const at = exactNode(sources, event, ts.isIdentifier, 'Exact lexical binding use.')
        assert.equal(checker.getSymbolAtLocation(at), binding?.symbol)
        const encoded = valueWord(event.value)
        fields.push(word(event.frame), word(event.slot))
        if (event.kind === 'initialize') {
          assert.equal(at, binding.name)
          assert.equal(containingCallable(at), current.declaration)
          const initializer = unwrap(initExpression(at, current))
          const literal = primitiveLiteralWord(initializer)
          if (literal !== undefined) assert.equal(encoded, literal)
          if (capabilities.has(initializer))
            assert.equal(encoded, 'opaque', 'Managed capability value.')
          if (!reinitializeProbe) {
            commands.push({
              command: ['read', word(event.frame), word(event.slot), word(event.frame), encoded].join(
                ' ',
              ),
              probe: 'read the slot before initialization',
            })
          }
          fields.push(encoded)
        } else {
          assert.ok(frames.has(event.defining))
          fields[0] = 'read'
          fields.push(word(event.defining), encoded)
          if (event.frame !== event.defining && !foreignOwnerProbe++) {
            commands.push({
              command: ['read', word(event.frame), word(event.slot), word(event.frame), encoded].join(
                ' ',
              ),
              probe: 'read as if the binding came from the current invocation',
            })
          }
          if (event.value.kind === 'boolean' && !wrongValueProbe++) {
            commands.push({
              command: [...fields.slice(0, -1), 'bool:' + !event.value.value].join(' '),
              probe: 'replace a captured Boolean with its opposite',
            })
          }
          reads.set(event.frame + '/' + event.source + '/' + locusKey(event), event)
        }
        break
      }
      case 'leave': {
        const left = exactNode(sources, event, callable, 'Exited callable.')
        assert.equal(event.frame, current?.id)
        assert.equal(left, current.declaration)
        fields.push(word(event.frame))
        active.pop()
        break
      }
      case 'guard': {
        assert.equal(event.frame, current?.id)
        assert.equal(typeof event.result, 'boolean')
        const expression = exactNode(sources, event, ts.isExpression, 'Exact guard expression.')
        const check = event.test === 'truth' && checkedGuard(reads, current, event, expression)
        if (check) {
          commands.push({ command: check.join(' ') })
          if (check[0] === 'check-order') {
            commands.push({
              command: [...check.slice(0, -1), !event.result].join(' '),
              probe: 'invert the guarded numeric comparison',
            })
          }
          checkedGuards++
        } else {
          uncheckedGuards++
        }
        continue
      }
      case 'managed': {
        assert.equal(event.frame, current?.id)
        const call = exactNode(sources, event, ts.isCallExpression, 'Exact managed effect call.')
        checkManagedCall(checker, call, event.action)
        if (event.reference)
          exactNode(sources, event.reference, ts.isCallExpression, 'Exact reference.')
        if (event.action === 'use') capabilities.add(call)
        managed.push(event.action)
        continue
      }
      default:
        assert.fail('Unknown lexical certificate event ' + event.kind)
    }
    const command = fields.join(' ')
    commands.push({ command })
    if (event.kind === 'initialize' && !reinitializeProbe++) {
      commands.push({ command, probe: 'initialize the same immutable slot twice' })
    }
  }
  assert.deepEqual(active, [])
  return { commands, managed, checkedGuards, uncheckedGuards }
}

export function verifyLexicalBindingCertificate(replay, program, certificate, note) {
  const evidence = lexicalBindingCommands(program, certificate)
  checkReplay(replay, evidence.commands, note)
  return evidence
}

function compareRead(program, certificate, observation, text) {
  const { file, line } = observation.at
  const source = program.getSourceFile(file)
  assert.ok(source)
  const observations = certificate.events.filter(
    (event) =>
      event.kind === 'read-value' &&
      certificate.sources[event.source].file === file &&
      source.getLineAndCharacterOfPosition(event.start).line + 1 === line &&
      source.text.slice(event.start, event.end) === text,
  )
  assert.ok(observations.length > 0, 'The certificate must read the observed source binding.')
  assert.equal(observation.answer.kind, 'value')
  const value = observation.answer.value
  for (const read of observations) {
    if (typeof value === 'boolean') {
      assert.deepEqual(read.value, { kind: 'boolean', value })
    } else {
      const bits = Buffer.alloc(8)
      bits.writeDoubleBE(value)
      assert.deepEqual(read.value, { kind: 'numeric', bits: bits.toString('hex') })
    }
  }
}

export async function verifyGuardedSourceBindings(replay) {
  const runtime = await runLexicalGuardedEvidence()
  const config = ts.getParsedCommandLineOfConfigFile(
    runtime.project,
    {},
    {
      ...ts.sys,
      onUnRecoverableConfigFileDiagnostic: assert.fail,
    },
  )
  assert.ok(config)
  const program = ts.createProgram(config.fileNames, config.options)
  assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
  const source = program.getSourceFile(runtime.file)
  assert.ok(source)
  const components = new Map()
  for (const statement of source.statements) {
    if (!ts.isVariableStatement(statement)) continue
    for (const { name, initializer } of statement.declarationList.declarations) {
      if (initializer && ts.isIdentifier(name) && ts.isCallExpression(initializer))
        components.set(name.text, initializer.getStart(source))
    }
  }
  const certificates = inspectEffectsCertificates(program, source)
  const certificatesByComponent = (name, phase) =>
    certificates.filter(
      (certificate) =>
        certificate.phase === phase &&
        certificate.sources[certificate.component.source].file === source.fileName &&
        certificate.component.start === components.get(name),
    )
  const widget = certificatesByComponent('WidgetBranch', 'activation')
  const cached = certificatesByComponent('CachedRequest', 'ordered-continuation')
  assert.equal(widget.length, 1)
  assert.equal(cached.length, 1)
  assert.deepEqual(certificatesByComponent('AbortedWidget', 'activation'), [])
  assert.deepEqual(certificatesByComponent('DuplicateRequest', 'ordered-continuation'), [])

  const reports = analyzeEffectsSource(program, source).obligations.filter(
    ({ check }) => check === 'ordered-continuation',
  )
  const cachedLine = source.getLineAndCharacterOfPosition(cached[0].callback.start).line + 1
  const result = reports.find(({ line }) => line === cachedLine)
  assert.equal(result?.verdict, 'verified')
  const [repeat] = reports.filter(({ verdict }) => verdict === 'refuted')
  assert.equal(repeat?.conditionalOn, 'admitted-invocation')
  assert.equal(repeat.evidence.sites.length, runtime.duplicate.attempts.length)

  const [version, numeric, tdz, earlierCache, earlierRepeat] = observeGuardedLexicalReadsInChild()
  compareRead(program, widget[0], version, 'version')
  compareRead(program, widget[0], numeric, 'capturedVersion')
  compareRead(program, cached[0], earlierCache, 'refresh')
  assert.deepEqual(earlierCache.contrast, { kind: 'value', value: true })
  assert.deepEqual(earlierRepeat.answer, { kind: 'value', value: true })
  assert.deepEqual(earlierRepeat.contrast, { kind: 'value', value: false })
  assert.deepEqual(tdz.answer, { kind: 'unavailable' })
  assert.deepEqual(tdz.contrast, { kind: 'value', value: true })

  const activation = verifyLexicalBindingCertificate(replay, program, widget[0], 'guarded widget')
  const continuation = verifyLexicalBindingCertificate(replay, program, cached[0], 'cached closure')
  const booleanTypeGuard = cached[0].events.find(
    ({ kind, start, end }) =>
      kind === 'guard' && source.text.slice(start, end) === "typeof refresh === 'boolean'",
  )
  assert.ok(booleanTypeGuard)
  const mutated = {
    ...cached[0],
    events: cached[0].events.map((event) =>
      event === booleanTypeGuard ? { ...event, result: !event.result } : event,
    ),
  }
  assert.throws(() => lexicalBindingCommands(program, mutated), /Checked Boolean type/)
  const provide = widget[0].events.find(
    (event) => event.kind === 'managed' && event.action === 'provide',
  )
  const spawn = widget[0].events.find((event) => event.kind === 'managed' && event.action === 'spawn')
  assert.ok(provide && spawn)
  const misattributed = {
    ...widget[0],
    events: widget[0].events.map((event) =>
      event === provide ? { ...spawn, action: 'provide' } : event,
    ),
  }
  assert.throws(() => lexicalBindingCommands(program, misattributed), /Managed call action/)
  const { branch } = runtime.activation
  const charges = new Map([
    [branch.provision, 'provide'],
    [branch.spawn, 'spawn'],
    [branch.registration, 'register'],
  ])
  assert.deepEqual(
    activation.managed.filter((effect) => effect !== 'use'),
    runtime.activation.trace.filter((event) => charges.has(event)).map((event) => charges.get(event)),
  )
  assert.equal(result.evidence.continuationUpperBound, runtime.cached.attempts.length)
  assert.ok(activation.commands.some(({ command }) => command.startsWith('check-order ')))
  const commands = [...activation.commands, ...continuation.commands]
  const refused = commands.filter(({ probe }) => probe).length
  const guards = activation.checkedGuards + continuation.checkedGuards
  const unchecked = activation.uncheckedGuards + continuation.uncheckedGuards
  console.log(
    `Rocq guarded source bindings: ${commands.length - refused} accepted reports, ${guards} checked guards, ${unchecked} unchecked guard reports and ${refused} refused changes.`,
  )
  return runtime
}
