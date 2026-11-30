import { readFileSync, realpathSync } from 'node:fs'
import { createRequire } from 'node:module'
import ts from 'typescript'
import {
  builtInNodeResource,
  installedResourceFile,
  type BuiltInNodeResource,
  type BuiltInNodeResourceKind,
} from './built-in-node-resource.js'
import { effectDeclarations } from './effects-source.js'
import {
  jellySlotKey,
  jellySourceSpan,
  type JellyCoverageAudit,
  type JellyCoverageDemand,
} from './jelly-coverage.js'
import type { JellyResourcePair } from './jelly-engine.js'
import { locate } from './jelly-source-location.js'
import type { AnalysisObligation, DirectEffectObligation } from './report.js'

type BuiltInResourceSource = {
  readonly source: DirectEffectObligation
  readonly demands: readonly JellyCoverageDemand[]
}

function frozenRecord(expression: ts.Expression | undefined) {
  if (
    !expression ||
    !ts.isCallExpression(expression) ||
    !ts.isPropertyAccessExpression(expression.expression) ||
    expression.expression.expression.getText() !== 'Object' ||
    expression.expression.name.text !== 'freeze' ||
    expression.arguments.length !== 1 ||
    !ts.isObjectLiteralExpression(expression.arguments[0])
  )
    return
  return { freeze: expression, literal: expression.arguments[0] }
}

function returnedExpression(body: ts.Block) {
  const returns = body.statements.filter(ts.isReturnStatement)
  if (returns.length === 1 && body.statements.at(-1) === returns[0]) return returns[0].expression
}

/** Locate the installed driver's two own callbacks and its separately returned private lease. */
function installedDriver(resource: BuiltInNodeResource) {
  try {
    const file = realpathSync(createRequire(import.meta.url).resolve(resource.module))
    if (!installedResourceFile(file, resource, ['.js'])) return
    const source = ts.createSourceFile(file, readFileSync(file, 'utf8'), ts.ScriptTarget.Latest, true)
    const factory = source.statements.find(
      (node): node is ts.FunctionDeclaration =>
        ts.isFunctionDeclaration(node) && node.name?.text === resource.factory,
    )
    if (!factory?.body) return
    const record = frozenRecord(returnedExpression(factory.body))
    if (!record || record.literal.properties.length !== 2) return
    const [acquire, release] = ['acquire', 'release'].map((name) =>
      record.literal.properties.find(
        (node): node is ts.MethodDeclaration =>
          ts.isMethodDeclaration(node) && ts.isIdentifier(node.name) && node.name.text === name,
      ),
    )
    if (!acquire?.body || !release?.body) return
    const returned = returnedExpression(acquire.body)
    if (!returned || !ts.isIdentifier(returned)) return
    const declaration = acquire.body.statements
      .filter(ts.isVariableStatement)
      .flatMap(({ declarationList }) =>
        declarationList.flags & ts.NodeFlags.Const ? declarationList.declarations : [],
      )
      .find(({ name }) => ts.isIdentifier(name) && name.text === returned.text)
    const lease = frozenRecord(declaration?.initializer)
    if (!lease) return
    return {
      entry: jellySourceSpan(factory),
      record: jellySourceSpan(record.literal),
      freeze: jellySourceSpan(record.freeze),
      acquire: jellySourceSpan(acquire),
      release: jellySourceSpan(release),
      lease: jellySourceSpan(lease.literal),
      leaseFreeze: jellySourceSpan(lease.freeze),
    }
  } catch {
    // A missing or unreadable installed implementation leaves the Jelly demand open.
  }
}

export function inspectBuiltInResources(
  program: ts.Program,
  sources: ReadonlyMap<string, ts.SourceFile>,
  obligations: readonly AnalysisObligation[],
) {
  const pairs: JellyResourcePair[] = []
  const resources: BuiltInResourceSource[] = []
  const declarations = effectDeclarations(program)
  const implementations = new Map<BuiltInNodeResourceKind, ReturnType<typeof installedDriver>>()
  for (const item of obligations) {
    if (
      item.kind !== 'direct-effects' ||
      item.verdict !== 'verified' ||
      item.evidence.kind !== 'async-work-ownership' ||
      !item.evidence.builtInDriver
    )
      continue
    const demands: JellyCoverageDemand[] = []
    resources.push({ source: item, demands })
    const { site: location, builtInDriver } = item.evidence
    const resource = builtInNodeResource(builtInDriver.kind)
    if (!implementations.has(builtInDriver.kind)) {
      implementations.set(builtInDriver.kind, installedDriver(resource))
    }
    const implementation = implementations.get(builtInDriver.kind)
    const call = locate(sources, location, ts.isCallExpression)
    const factory = locate(sources, builtInDriver.factory, ts.isCallExpression)
    if (!call) continue
    const site = jellySourceSpan(call)
    const argument = item.phase === 'startup-scope' ? 0 : 1
    if (
      !implementation ||
      !factory ||
      call.arguments.length !== argument + 1 ||
      declarations.valueCall(call.arguments[argument]) !== factory
    ) {
      demands.push({
        site,
        callers: [],
        relation: 'resource-acquire',
        evidence: { kind: 'open', reason: 'The installed ' + resource.label + ' could not be paired.' },
      })
      continue
    }
    const { entry, record, freeze, acquire, release, lease, leaseFreeze } = implementation
    const factorySite = jellySourceSpan(factory)
    pairs.push({
      site,
      acquire,
      release,
      lease,
      factory: { site: factorySite, entry, record, freeze, leaseFreeze, argument },
    })
    demands.push(
      {
        site: factorySite,
        callers: [site],
        relation: 'javascript',
        evidence: { kind: 'known', target: entry },
      },
      { site, callers: [], relation: 'resource-acquire', evidence: { kind: 'known', target: acquire } },
      {
        site,
        callers: [acquire],
        relation: 'private-release',
        evidence: { kind: 'known', target: release, lease },
      },
    )
  }
  return { pairs, resources, demands: resources.flatMap(({ demands }) => demands) }
}

export function refineBuiltInResources(
  sources: readonly BuiltInResourceSource[],
  coverage: JellyCoverageAudit,
) {
  const rows = new Map(coverage.slots.map((row) => [jellySlotKey(row), row]))
  return sources.map(({ source, demands }) => {
    if (demands.length !== 3 || demands.some(({ evidence }) => evidence.kind === 'open')) {
      return { source, jellyCoverage: { verdict: 'unknown', missing: 'source' } } as const
    }
    const missing = demands.findIndex((demand) => rows.get(jellySlotKey(demand))?.status !== 'covered')
    const role = (['factory', 'acquire', 'private-release'] as const)[missing]
    const jellyCoverage: NonNullable<DirectEffectObligation['jellyCoverage']> = role
      ? { verdict: 'unknown', missing: role }
      : { verdict: 'covered' }
    return { source, jellyCoverage }
  })
}
