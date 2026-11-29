import { realpathSync } from 'node:fs'
import { dirname, isAbsolute, relative, resolve, sep } from 'node:path'
import { DEFAULT_ACTIVATION_EFFECT_LIMIT } from 'cordis-safe'
import ts from 'typescript'
import { expandLexicalCatalog, type LexicalContext } from './lexical-catalog.js'
import { rankReactionCatalog } from './effects-reaction-catalog.js'
import { effectDeclarations } from './effects-source.js'
import { constInitializer } from './native-provenance.js'
import { parseProject } from './project.js'
import type { SourceOccurrence } from './report.js'

type Check =
  | 'source'
  | 'bounds'
  | 'totalProvision'
  | 'kAbove'
  | 'globalInheritance'
  | 'localCapture'
  | 'requiredOnly'
type Judgment = 'verified' | 'refused' | 'unknown'

export interface Reference extends SourceOccurrence {
  readonly id: string
}

interface ProjectionGrant {
  readonly reference: Reference
  readonly activate: readonly string[]
  readonly invoke: readonly string[]
  readonly startup?: readonly string[]
}

interface RealmImport {
  readonly service: Reference
  readonly from: Reference
  readonly origin: Reference
  readonly allow?: readonly Reference[]
}

interface RealmDefinition {
  readonly reference: Reference
  readonly imports: ReadonlyMap<string, RealmImport>
}

type Step =
  | {
      readonly op: 'provide' | 'provideAsync'
      readonly service: Reference
      readonly at: SourceOccurrence
    }
  | { readonly op: 'spawn'; readonly component: Reference; readonly at: SourceOccurrence }

export interface DeclaredReaction {
  readonly component: Reference
  readonly service: Reference
  readonly projection?: Reference
  readonly at: SourceOccurrence
}

export interface Row {
  readonly component: Reference
  readonly realm?: Reference
  readonly name: string
  readonly budget: number
  /** Includes charged registrations and startup reservations during activation. */
  readonly activationEffectUpperBound?: number
  readonly requirements: readonly {
    readonly service: Reference
    readonly local: boolean
    readonly optional: boolean
    readonly directAccess?: boolean
    readonly projections?: readonly ProjectionGrant[]
  }[]
  readonly provisions: readonly { readonly service: Reference; readonly priority: number | null }[]
  readonly declaredChildren: readonly Reference[]
  readonly declaredReactions?: readonly DeclaredReaction[]
  readonly resources: readonly Reference[]
  readonly word?: readonly Step[]
}

interface Issue {
  readonly check: Check | 'reactions'
  readonly verdict: 'refused' | 'unknown'
  readonly message: string
  readonly at?: SourceOccurrence
}

export interface EffectsAssemblyOptions {
  /** Authored TypeScript entry path, relative to its configuration file. */
  readonly entry: string
  readonly exportName?: string
  /** Also inspect a separate proof candidate with private names scoped by declaring placement. */
  readonly lexical?: boolean
}

interface LexicalAssembly {
  readonly status: 'candidate' | 'refused' | 'unknown'
  readonly roots?: readonly Reference[]
  readonly rows?: readonly Row[]
  readonly contexts?: readonly LexicalContext[]
  readonly ranks?: readonly (readonly [component: string, rank: number])[]
  readonly issues: readonly Issue[]
}

export interface EffectsAssembly {
  readonly kind: 'conditional-source-assembly'
  readonly schemaVersion: 1
  readonly status: 'candidate' | 'refused' | 'unknown'
  readonly entry: string
  readonly exportName: string
  readonly roots: readonly Reference[]
  readonly realms?: readonly {
    readonly reference: Reference
    readonly imports: readonly RealmImport[]
  }[]
  readonly rows: readonly Row[]
  /** Covers literal declaration edges only. Attachments and their bodies require separate evidence. */
  readonly reactionCatalog?: {
    readonly status: Judgment
    readonly ranks?: readonly (readonly [component: string, rank: number])[]
  }
  readonly lexical?: LexicalAssembly
  /** Bound on the structural provide, provideAsync and spawn projection. */
  readonly programBound?: number
  readonly ranks?: readonly (readonly [component: string, rank: number])[]
  readonly checks: Readonly<Record<Check, Judgment>>
  readonly issues: readonly Issue[]
}

class Unknown extends Error {
  constructor(
    readonly at: ts.Node | undefined,
    message: string,
  ) {
    super(message)
  }
}

function unwrap(input: ts.Expression): ts.Expression {
  while (
    ts.isParenthesizedExpression(input) ||
    ts.isAsExpression(input) ||
    ts.isTypeAssertionExpression(input) ||
    ts.isNonNullExpression(input) ||
    ts.isSatisfiesExpression(input)
  )
    input = input.expression
  return input
}

function fields(input: ts.Expression, names: readonly string[]): ReadonlyMap<string, ts.Expression> {
  const expression = unwrap(input)
  if (!ts.isObjectLiteralExpression(expression))
    throw new Unknown(input, 'Expected an inline declaration record.')
  const result = new Map<string, ts.Expression>()
  for (const property of expression.properties) {
    const value = ts.isPropertyAssignment(property)
      ? property.initializer
      : ts.isShorthandPropertyAssignment(property) && !property.objectAssignmentInitializer
        ? property.name
        : undefined
    if (
      !value ||
      !property.name ||
      !(ts.isIdentifier(property.name) || ts.isStringLiteral(property.name)) ||
      !names.includes(property.name.text) ||
      result.has(property.name.text)
    ) {
      throw new Unknown(property, 'Expected unique, explicit, known declaration fields.')
    }
    result.set(property.name.text, value)
  }
  return result
}

function elements(input: ts.Expression | undefined): readonly ts.Expression[] {
  if (!input) return []
  const array = unwrap(input)
  if (
    !ts.isArrayLiteralExpression(array) ||
    array.elements.some((item) => ts.isSpreadElement(item) || ts.isOmittedExpression(item))
  ) {
    throw new Unknown(input, 'Expected an inline array with explicit entries.')
  }
  return array.elements
}

function natural(input: ts.Expression | undefined, defaultValue: number): number {
  if (!input) return defaultValue
  const value = unwrap(input)
  const parsed = ts.isNumericLiteral(value) ? Number(value.text) : NaN
  if (!Number.isSafeInteger(parsed) || parsed < 0)
    throw new Unknown(input, 'Expected a nonnegative safe integer literal.')
  return parsed
}

function frozenValue(value: ts.Expression | undefined, program: ts.Program): ts.Expression | undefined {
  if (
    !value ||
    !ts.isCallExpression(value) ||
    ts.isOptionalChain(value) ||
    value.arguments.length !== 1 ||
    !ts.isPropertyAccessExpression(value.expression) ||
    value.expression.name.text !== 'freeze' ||
    !ts.isIdentifier(value.expression.expression) ||
    value.expression.expression.text !== 'Object'
  )
    return
  const checker = program.getTypeChecker()
  const object = checker.getSymbolAtLocation(value.expression.expression)
  const signature = checker.getResolvedSignature(value)?.declaration
  if (
    signature &&
    program.isSourceFileDefaultLibrary(signature.getSourceFile()) &&
    object?.declarations?.every((item) => program.isSourceFileDefaultLibrary(item.getSourceFile()))
  )
    return value.arguments[0]
}

function selectRoots(program: ts.Program, source: ts.SourceFile, exportName: string) {
  const checker = program.getTypeChecker()
  const module = checker.getSymbolAtLocation(source)
  let symbol = module && checker.getExportsOfModule(module).find((item) => item.name === exportName)
  const visited = new Set<ts.Symbol>()
  while (symbol && visited.size < 128) {
    if (symbol.flags & ts.SymbolFlags.Alias) symbol = checker.getAliasedSymbol(symbol)
    if (visited.has(symbol)) break
    visited.add(symbol)
    const declaration = symbol.valueDeclaration
    if (
      !declaration ||
      !ts.isVariableDeclaration(declaration) ||
      !ts.isVariableDeclarationList(declaration.parent) ||
      !ts.isVariableStatement(declaration.parent.parent) ||
      !ts.isSourceFile(declaration.parent.parent.parent) ||
      !ts.isExternalModule(declaration.getSourceFile())
    )
      break
    const input = constInitializer(symbol)
    const value = input && unwrap(input)
    if (value && ts.isIdentifier(value)) {
      symbol = checker.getSymbolAtLocation(value)
      continue
    }
    const array = frozenValue(value, program)
    if (array) return elements(array)
    throw new Unknown(value, 'Select roots through an exported Object.freeze([Root, ...]) declaration.')
  }
  throw new Unknown(source, 'No inspectable immutable module export named ' + exportName + '.')
}

const userRows = [
  'name',
  'maxEffects',
  'requires',
  'optional',
  'provides',
  'exports',
  'children',
  'reactions',
  'resources',
]

function rowChecks(
  roots: readonly Reference[],
  rows: readonly Row[],
  complete: boolean,
  issues: Issue[],
  includeDeclaredChildren = false,
): readonly (readonly [component: string, rank: number])[] | undefined {
  const byId = new Map(rows.map((row) => [row.component.id, row]))
  const childSites = (row: Row): readonly { component: Reference; at: SourceOccurrence }[] =>
    includeDeclaredChildren
      ? row.declaredChildren.map((component) => ({ component, at: component }))
      : (row.word ?? []).filter((step) => step.op === 'spawn')
  const consumers = new Map<string, Set<string>>()
  const edges = new Map(rows.map((row) => [row.component.id, new Set<string>()]))
  const capture = new Map(roots.map(({ id }) => [id, new Set<string>()]))
  const globals = new Map<string, Set<string>>()
  for (const row of rows) {
    const global = new Set<string>()
    for (const item of row.requirements) {
      if (item.optional) continue
      let owners = consumers.get(item.service.id)
      if (!owners) consumers.set(item.service.id, (owners = new Set()))
      owners.add(row.component.id)
      if (!item.local) global.add(item.service.id)
    }
    globals.set(row.component.id, global)
  }
  const refuse = (check: Check, at: SourceOccurrence, message: string) =>
    issues.push({ check, at, message, verdict: 'refused' })
  for (const row of rows) {
    const outgoing = edges.get(row.component.id)!
    for (const { service } of row.provisions) {
      for (const consumer of consumers.get(service.id) ?? []) outgoing.add(consumer)
    }
    for (const step of childSites(row)) {
      if (!byId.has(step.component.id)) continue
      outgoing.add(step.component.id)
      for (const required of globals.get(step.component.id)!) {
        if (!globals.get(row.component.id)!.has(required)) {
          refuse(
            'globalInheritance',
            step.at,
            'Spawn target needs a global service the parent does not require: ' + required,
          )
        }
      }
    }
  }
  const incoming = new Map(rows.map((row) => [row.component.id, 0]))
  for (const targets of edges.values())
    for (const target of targets) {
      incoming.set(target, incoming.get(target)! + 1)
    }
  const order = [...incoming].flatMap(([id, count]) => (count === 0 ? [id] : []))
  const ranks = new Map(rows.map((row) => [row.component.id, 0]))
  for (let i = 0; i < order.length; i++) {
    const id = order[i]!
    const row = byId.get(id)!
    for (const target of edges.get(id)!) {
      ranks.set(target, Math.max(ranks.get(target)!, ranks.get(id)! + 1))
      incoming.set(target, incoming.get(target)! - 1)
      if (incoming.get(target) === 0) order.push(target)
    }
    const inherited = capture.get(id)
    if (!complete || !inherited) continue
    for (const dep of row.requirements) {
      if (dep.local && !dep.optional && !inherited.has(dep.service.id)) {
        refuse(
          'localCapture',
          row.component,
          'Required local service is missing on a selected ancestry: ' + dep.service.id,
        )
      }
    }
    const visible = new Set(inherited)
    for (const { service, priority } of row.provisions) if (priority === null) visible.add(service.id)
    for (const step of childSites(row)) {
      if (!byId.has(step.component.id)) continue
      const other = capture.get(step.component.id)
      capture.set(
        step.component.id,
        other ? new Set([...visible].filter((id) => other.has(id))) : visible,
      )
    }
  }
  if (order.length < rows.length) {
    const blocked = rows.find(({ component }) => incoming.get(component.id)! > 0)!
    refuse(
      'kAbove',
      blocked.component,
      includeDeclaredChildren
        ? 'The required-name provider and declared-child edges contain a cycle.'
        : 'The required-name provider and startup-spawn edges contain a cycle.',
    )
  }
  return complete && order.length === rows.length ? [...ranks] : undefined
}

function lexicalAssembly(
  roots: readonly Reference[],
  rows: readonly Row[],
  complete: boolean,
  issues: readonly Issue[],
): LexicalAssembly {
  const retained = issues.filter(({ check }) => check !== 'kAbove' && check !== 'localCapture')
  const knownRefusal = retained.some(({ verdict }) => verdict === 'refused')
  if (!complete) return { status: knownRefusal ? 'refused' : 'unknown', issues: retained }
  const expanded = expandLexicalCatalog(roots, rows)
  const checked = [...retained]
  if (expanded.kind !== 'expanded') {
    checked.push({
      check: 'localCapture',
      verdict: expanded.kind,
      message: expanded.message,
      at: expanded.at,
    })
    return { status: knownRefusal ? 'refused' : expanded.kind, issues: checked }
  }
  const ranks = rowChecks(expanded.roots, expanded.rows, true, checked, true)
  const status = checked.some(({ verdict }) => verdict === 'refused')
    ? 'refused'
    : ranks && !checked.length
      ? 'candidate'
      : 'unknown'
  return {
    status,
    roots: expanded.roots,
    rows: expanded.rows,
    contexts: expanded.contexts,
    ranks,
    issues: checked,
  }
}

/** Inspect a finite source candidate; execution and Rocq replay are independent evidence. */
export function inspectEffectsAssembly(
  tsconfigPath: string,
  { entry, exportName = 'roots', lexical: expandLexical = false }: EffectsAssemblyOptions,
): EffectsAssembly {
  const config = realpathSync(resolve(tsconfigPath))
  const directory = dirname(config)
  const requested = resolve(directory, entry)
  const parsed = parseProject(config)
  const program = ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
  })
  const declarations = effectDeclarations(program)
  const issues: Issue[] = []
  const roots: Reference[] = []
  const rows: Row[] = []
  const pending = new Map<
    string,
    { call: ts.CallExpression; component: Reference; realm?: RealmDefinition }
  >()
  const realms = new Map<ts.CallExpression, RealmDefinition>()
  const resolving = new Set<ts.CallExpression>()
  let hasReactionMetadata = false
  const paths = new Map<ts.SourceFile, string>()
  const sources = new Map<string, number>()
  const relativePath = (file: string) => relative(directory, file).split(sep).join('/')
  for (const source of program.getSourceFiles()) {
    if (source.isDeclarationFile || program.isSourceFileFromExternalLibrary(source)) continue
    let canonical: string
    try {
      canonical = realpathSync(source.fileName)
    } catch {
      continue
    }
    paths.set(source, canonical)
    sources.set(canonical, (sources.get(canonical) ?? 0) + 1)
  }
  function site(node: ts.Node): SourceOccurrence {
    const source = node.getSourceFile()
    const canonical = paths.get(source)
    const file = canonical && relativePath(canonical)
    if (
      !canonical ||
      !file ||
      file === '..' ||
      file.startsWith('../') ||
      isAbsolute(file) ||
      sources.get(canonical) !== 1
    ) {
      throw new Unknown(undefined, 'The source occurrence has no unique project-local module path.')
    }
    const offset = node.getStart(source)
    const { line, character } = source.getLineAndCharacterOfPosition(offset)
    return { file, offset, line: line + 1, column: character + 1 }
  }
  function reference(
    call: ts.CallExpression,
    role: 'component' | 'service',
    realm?: RealmDefinition,
  ): Reference {
    const kind = declarations.kind(call)
    if (!kind || (kind === 'component') !== (role === 'component')) {
      throw new Unknown(call, 'Expected an authenticated ' + role + ' constructor.')
    }
    const at = site(call)
    const id = role + ':' + JSON.stringify([at.file, at.offset])
    return { ...at, id: realm ? `placement:${JSON.stringify([realm.reference.id, id])}` : id }
  }
  function token(
    input: ts.Expression,
    role: 'component' | 'service',
    realm?: RealmDefinition,
  ): Reference {
    const call = declarations.singleton(input)
    if (!call)
      throw new Unknown(input, 'Expected an immutable module-singleton ' + role + ' reference.')
    if (role === 'service' && declarations.projection(call)) {
      throw new Unknown(input, 'A projection can only be used as a dependency in this profile.')
    }
    const ref = reference(call, role, realm)
    if (role === 'component' && !pending.has(ref.id)) {
      pending.set(ref.id, { call, component: ref, realm })
    }
    return ref
  }
  function protocolOf(call: ts.CallExpression): Reference {
    const projection = declarations.projection(call)
    if (projection && !projection.base) {
      throw new Unknown(call, 'Expected a singleton base protocol for this projection.')
    }
    return reference(projection?.base ?? call, 'service')
  }
  function laneOf(service: Reference, realm?: Reference): Reference {
    return realm ? { ...service, id: `lane:${JSON.stringify([realm.id, service.id])}` } : service
  }
  function refuseSource(node: ts.Node, message: string): void {
    issues.push({ check: 'source', at: site(node), verdict: 'refused', message })
  }
  function realmOf(input: ts.Expression): RealmDefinition {
    const call = declarations.realm(input)
    if (!call || resolving.has(call)) {
      throw new Unknown(
        input,
        'Expected an immutable Realm with an acyclic, inspectable import environment.',
      )
    }
    const known = realms.get(call)
    if (known) return known
    const name = call.arguments[0] && unwrap(call.arguments[0])
    if (!name || !ts.isStringLiteralLike(name) || !name.text.trim() || call.arguments.length > 2) {
      throw new Unknown(call, 'Expected a literal Realm name and optional import declaration.')
    }
    const at = site(call)
    const referenceRealm = { ...at, id: 'realm:' + JSON.stringify([at.file, at.offset]) }
    const definition = call.arguments[1] && fields(call.arguments[1], ['imports'])
    const imports = new Map<string, RealmImport>()
    resolving.add(call)
    try {
      for (const inputRow of elements(definition?.get('imports'))) {
        const row = fields(inputRow, ['service', 'from', 'allow'])
        const target = row.get('service')
        const parent = row.get('from')
        if (!target || !parent)
          throw new Unknown(inputRow, 'Expected service and from in a Realm import.')
        const service = token(target, 'service')
        const from = realmOf(parent)
        const upstream = from.imports.get(service.id)
        if (imports.has(service.id)) refuseSource(inputRow, 'Realm imports the same protocol twice.')
        let allow = upstream?.allow
        const explicit = row.get('allow')
        if (explicit) {
          const entries = new Map<string, Reference>()
          for (const item of elements(explicit)) {
            const identity = declarations.singleton(item)
            if (!identity)
              throw new Unknown(item, 'Expected an immutable Realm import authority reference.')
            const grant = reference(identity, 'service')
            if (
              protocolOf(identity).id !== service.id ||
              (upstream?.allow && !upstream.allow.some(({ id }) => id === grant.id))
            ) {
              refuseSource(item, 'Realm import cannot widen its source authority or change protocol.')
            }
            if (entries.has(grant.id)) refuseSource(item, 'Duplicate Realm import authority.')
            entries.set(grant.id, grant)
          }
          allow = [...entries.values()]
        }
        imports.set(service.id, {
          service,
          from: from.reference,
          origin: upstream?.origin ?? from.reference,
          ...(allow && { allow }),
        })
      }
    } finally {
      resolving.delete(call)
    }
    const realm = { reference: referenceRealm, imports }
    realms.set(call, realm)
    return realm
  }
  function addUnknown(check: Issue['check'], error: Unknown): void {
    let at: SourceOccurrence | undefined
    try {
      if (error.at) at = site(error.at)
    } catch (failure) {
      if (!(failure instanceof Unknown)) throw failure
    }
    issues.push({ check, at, verdict: 'unknown', message: error.message })
  }
  function refuseReaction(at: SourceOccurrence, message: string): void {
    issues.push({ check: 'reactions', at, verdict: 'refused', message })
  }
  function reactionEdges(
    input: ts.Expression | undefined,
    realm: RealmDefinition | undefined,
  ): readonly DeclaredReaction[] | undefined {
    if (!input) return
    hasReactionMetadata = true
    const reactions: DeclaredReaction[] = []
    const components = new Set<string>()
    try {
      for (const entry of elements(input)) {
        const record = fields(entry, ['component', 'subject'])
        const effect = record.get('component')
        const subject = record.get('subject')
        if (!effect || !subject) {
          throw new Unknown(entry, 'Expected component and subject in the reaction declaration.')
        }
        const component = token(effect, 'component', realm)
        const constructor = declarations.singleton(subject)
        if (!constructor || declarations.kind(constructor) === 'component') {
          throw new Unknown(
            subject,
            'Expected an immutable service or projection for the reaction subject.',
          )
        }
        const access = reference(constructor, 'service')
        const protocol = protocolOf(constructor)
        const imported = realm?.imports.get(protocol.id)
        if (imported?.allow && !imported.allow.some(({ id }) => id === access.id)) {
          refuseReaction(site(subject), 'Realm does not grant this exact reaction subject reference.')
        }
        const at = site(entry)
        if (components.has(component.id)) {
          refuseReaction(at, 'A component can declare a reaction target only once.')
          continue
        }
        components.add(component.id)
        reactions.push({
          component,
          service: laneOf(protocol, imported?.origin ?? realm?.reference),
          ...(declarations.projection(constructor) && { projection: access }),
          at,
        })
      }
    } catch (error) {
      if (!(error instanceof Unknown)) throw error
      addUnknown('reactions', error)
    }
    return reactions
  }
  function row(call: ts.CallExpression, component: Reference, realm?: RealmDefinition): Row {
    if (call.arguments.length !== 2)
      throw new Unknown(call, 'Expected a two-argument component definition.')
    const data = fields(call.arguments[0], userRows)
    const declaredReactions = reactionEdges(data.get('reactions'), realm)
    const title = data.get('name')
    const name = title && unwrap(title)
    if (!name || !ts.isStringLiteralLike(name) || !name.text.trim()) {
      throw new Unknown(title ?? call, 'Expected a nonempty literal component name for this profile.')
    }
    const budget = natural(data.get('maxEffects'), DEFAULT_ACTIVATION_EFFECT_LIMIT)
    const provisions: Row['provisions'][number][] = []
    const declaredChildren = elements(data.get('children')).map((item) =>
      token(item, 'component', realm),
    )
    const resources = elements(data.get('resources')).map((item) =>
      laneOf(token(item, 'service'), realm?.reference),
    )
    const grants = new Set<string>()
    const offers = new Set<string>()
    const dependencies = new Map<
      string,
      {
        service: Reference
        local: boolean
        optional: boolean
        at: ts.Node
        directAccess: boolean
        projections: ProjectionGrant[]
      }
    >()
    for (const mode of ['requires', 'optional'] as const) {
      for (const item of elements(data.get(mode))) {
        const ref = unwrap(item)
        const local = ts.isCallExpression(ref) && declarations.local(ref)
        if (local && ref.arguments.length !== 1) throw new Unknown(item, 'Expected local(Service).')
        const input = local ? ref.arguments[0] : ref
        const constructor = declarations.singleton(input)
        if (!constructor)
          throw new Unknown(input, 'Expected an immutable module-singleton service reference.')
        const access = reference(constructor, 'service')
        const projection = declarations.projection(constructor)
        const protocol = protocolOf(constructor)
        const imported = local ? undefined : realm?.imports.get(protocol.id)
        if (imported?.allow && !imported.allow.some(({ id }) => id === access.id)) {
          refuseSource(item, 'Realm does not grant this exact service or projection reference.')
        }
        const service = laneOf(protocol, imported?.origin ?? realm?.reference)
        if (grants.has(access.id)) {
          issues.push({
            check: 'source',
            verdict: 'refused',
            at: site(item),
            message: 'Duplicate dependency identity.',
          })
          continue
        }
        grants.add(access.id)
        let dependency = dependencies.get(protocol.id)
        if (dependency && dependency.local !== local) {
          issues.push({
            check: 'source',
            verdict: 'refused',
            at: site(item),
            message: 'One base protocol cannot be resolved as both a local and a global dependency.',
          })
          continue
        }
        if (!dependency) {
          dependency = {
            service,
            local,
            optional: true,
            at: item,
            directAccess: false,
            projections: [],
          }
          dependencies.set(protocol.id, dependency)
        }
        dependency.optional &&= mode === 'optional'
        if (projection) {
          dependency.projections.push({
            reference: access,
            activate: projection.activate,
            invoke: projection.invoke,
            ...(projection.startup.length > 0 && { startup: projection.startup }),
          })
        } else dependency.directAccess = true
      }
    }
    const requirements: Row['requirements'][number][] = []
    for (const { service, local, optional, at, directAccess, projections } of dependencies.values()) {
      requirements.push({
        service,
        local,
        optional,
        ...(projections.length && { directAccess, projections }),
      })
      if (optional)
        issues.push({
          check: 'requiredOnly',
          at: site(at),
          verdict: 'refused',
          message: 'Scoped endpoint agreement requires a manifest with no optional dependencies.',
        })
    }
    for (const mode of ['provides', 'exports'] as const) {
      for (const item of elements(data.get(mode))) {
        const ref = unwrap(item)
        const record =
          mode === 'exports' && ts.isObjectLiteralExpression(ref)
            ? fields(ref, ['service', 'priority'])
            : undefined
        const input = record ? record.get('service') : ref
        if (!input) throw new Unknown(item, 'Expected an exported service reference.')
        const protocol = token(input, 'service')
        if (mode === 'exports' && realm?.imports.has(protocol.id)) {
          refuseSource(item, 'Realm cannot publicly export an imported protocol.')
        }
        const service = laneOf(protocol, realm?.reference)
        if (offers.has(service.id))
          issues.push({
            check: 'source',
            verdict: 'refused',
            at: site(item),
            message: 'Duplicate provision identity.',
          })
        offers.add(service.id)
        provisions.push({
          service,
          priority: mode === 'provides' ? null : natural(record?.get('priority'), 0),
        })
      }
    }
    const proof = declarations.activation(call)
    const structural = proof.structural
    const obstruction = structural?.kind === 'unknown' ? structural : proof.obstruction
    let word: Step[] | undefined
    if (structural?.kind === 'word') {
      word = structural.steps.map(({ op, identity, site: at }) =>
        op === 'spawn'
          ? { op, component: reference(identity, 'component', realm), at: site(at) }
          : { op, service: laneOf(reference(identity, 'service'), realm?.reference), at: site(at) },
      )
    } else {
      addUnknown(
        'source',
        new Unknown(
          obstruction?.node ?? call,
          obstruction?.reason ?? 'No exact structural word was established.',
        ),
      )
    }
    const stages = new Set<string>()
    for (const step of word ?? []) {
      if (step.op === 'spawn') {
        if (!declaredChildren.some(({ id }) => id === step.component.id)) {
          issues.push({
            check: 'source',
            verdict: 'refused',
            at: step.at,
            message: 'Spawn target is outside the component declaration.',
          })
        }
      } else {
        if (!offers.has(step.service.id) || stages.has(step.service.id)) {
          issues.push({
            check: 'source',
            verdict: 'refused',
            at: step.at,
            message: 'Provision is undeclared or repeated in the structural word.',
          })
        }
        stages.add(step.service.id)
      }
    }
    const activationEffectUpperBound = proof.effectUpperBound
    if (activationEffectUpperBound === undefined || activationEffectUpperBound > budget) {
      addUnknown(
        'bounds',
        new Unknown(
          proof.obstruction?.node ?? call,
          activationEffectUpperBound === undefined
            ? 'No upper bound was established for all charged activation effects.'
            : 'The bound of ' +
                activationEffectUpperBound +
                ' charged activation effects exceeds maxEffects ' +
                budget +
                '.',
        ),
      )
    }
    if (word) {
      for (const { service } of provisions)
        if (!stages.has(service.id)) {
          issues.push({
            check: 'totalProvision',
            verdict: 'refused',
            at: component,
            message: 'No provision for declared service ' + service.id + '.',
          })
        }
    }
    return {
      component,
      ...(realm && { realm: realm.reference }),
      name: name.text,
      budget,
      activationEffectUpperBound,
      requirements,
      provisions,
      declaredChildren,
      ...(declaredReactions && { declaredReactions }),
      resources,
      word,
    }
  }
  try {
    const source = program.getSourceFile(requested)
    if (!source) throw new Unknown(undefined, 'The selected entry is outside this TypeScript program.')
    site(source)
    const error = ts
      .getPreEmitDiagnostics(program)
      .find(({ category }) => category === ts.DiagnosticCategory.Error)
    if (error)
      throw new Unknown(
        error.file ?? source,
        'TypeScript error TS' +
          error.code +
          ': ' +
          ts.flattenDiagnosticMessageText(error.messageText, ' '),
      )
    for (const input of selectRoots(program, source, exportName)) {
      const entry = unwrap(input)
      if (ts.isObjectLiteralExpression(entry)) {
        throw new Unknown(entry, 'Freeze each Realm placement record for source assembly evidence.')
      }
      const frozen = frozenValue(entry, program)
      const placement = frozen ? fields(frozen, ['component', 'realm']) : undefined
      const component = placement ? placement.get('component') : entry
      const realm = placement?.get('realm')
      if (!component || (placement && !realm)) {
        throw new Unknown(input, 'Expected component and realm in an explicit root placement.')
      }
      const root = token(component, 'component', realm ? realmOf(realm) : undefined)
      if (!roots.some(({ id }) => id === root.id)) roots.push(root)
    }
    if (!roots.length) throw new Unknown(source, 'Select at least one root.')
  } catch (error) {
    if (!(error instanceof Unknown)) throw error
    addUnknown('source', error)
    roots.length = 0
    pending.clear()
    realms.clear()
  }
  for (const { call, component, realm } of pending.values()) {
    try {
      rows.push(row(call, component, realm))
    } catch (error) {
      if (!(error instanceof Unknown)) throw error
      addUnknown('source', error)
    }
  }
  const allRows = roots.length > 0 && rows.length === pending.size
  const complete = !hasReactionMetadata && allRows && rows.every((item) => item.word !== undefined)
  const ranks = hasReactionMetadata ? undefined : rowChecks(roots, rows, complete, issues)
  let reactionCatalog: EffectsAssembly['reactionCatalog']
  if (hasReactionMetadata) {
    const refusal = () =>
      issues.some(
        ({ check, verdict }) => (check === 'reactions' || check === 'source') && verdict === 'refused',
      )
    const known = allRows && !issues.some(({ check }) => check === 'reactions')
    const reactionRanks =
      known && !refusal() ? rankReactionCatalog(roots, rows, refuseReaction) : undefined
    reactionCatalog = refusal()
      ? { status: 'refused' }
      : reactionRanks
        ? { status: 'verified', ranks: reactionRanks }
        : { status: 'unknown' }
  }
  const judge = (check: Check, eligible: boolean): Judgment =>
    issues.some((issue) => issue.check === check && issue.verdict === 'refused')
      ? 'refused'
      : eligible && !issues.some((issue) => issue.check === check)
        ? 'verified'
        : 'unknown'
  const checks = {
    source: judge('source', complete),
    bounds: judge('bounds', allRows),
    totalProvision: judge('totalProvision', complete),
    kAbove: judge('kAbove', complete),
    globalInheritance: judge('globalInheritance', complete),
    localCapture: judge('localCapture', ranks !== undefined),
    requiredOnly: judge('requiredOnly', allRows),
  }
  const status =
    reactionCatalog?.status === 'refused' || Object.values(checks).includes('refused')
      ? 'refused'
      : Object.values(checks).includes('unknown')
        ? 'unknown'
        : 'candidate'
  const lexical = expandLexical ? lexicalAssembly(roots, rows, complete, issues) : undefined
  const programBound = complete
    ? rows.reduce((max, item) => Math.max(max, item.word!.length), 0)
    : undefined
  return {
    kind: 'conditional-source-assembly',
    schemaVersion: 1,
    status,
    entry: relativePath(requested),
    exportName,
    roots,
    ...(realms.size && {
      realms: [...realms.values()].map(({ reference, imports }) => ({
        reference,
        imports: [...imports.values()],
      })),
    }),
    rows,
    ...(reactionCatalog && { reactionCatalog }),
    ...(lexical && { lexical }),
    programBound,
    ranks,
    checks,
    issues,
  }
}
