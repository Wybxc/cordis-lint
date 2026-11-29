import { realpathSync } from 'node:fs'
import ts from 'typescript'
import { analyzeEffectsSource } from './effects-source.js'
import type { FrameworkModel } from './framework-model.js'
import { jellySourceSpan, type JellyCoverageDemand } from './jelly-coverage.js'
import type { JellySourceSpan } from './jelly-engine.js'
import type { AnalysisLocation } from './report.js'

/** Match the source analyzer's exact occurrence to the authored syntax node. */
function locate(
  sources: ReadonlyMap<string, ts.SourceFile>,
  location: AnalysisLocation,
  match: (node: ts.Node) => boolean,
): JellySourceSpan | undefined {
  const { file, line, column, endLine, endColumn } = location
  if (!file || !line || !column || !endLine || !endColumn) return
  const source = sources.get(realpathSync(file))
  if (!source) return
  const start = source.getPositionOfLineAndCharacter(line - 1, column - 1)
  const end = source.getPositionOfLineAndCharacter(endLine - 1, endColumn - 1)
  function visit(node: ts.Node): JellySourceSpan | undefined {
    const at = node.getStart(source)
    if (at > start || node.end < end) return
    if (at === start && node.end === end && match(node)) return jellySourceSpan(node)
    return ts.forEachChild(node, visit)
  }
  return visit(source)
}

const callable = (node: ts.Node) =>
  ts.isFunctionDeclaration(node) ||
  ts.isFunctionExpression(node) ||
  ts.isArrowFunction(node) ||
  ts.isMethodDeclaration(node)

/** Build the call demands of the supported private FileHandle lease handoff. */
export function nativeHandoffCoverageEnvelope(
  program: ts.Program,
  model: FrameworkModel,
): readonly JellyCoverageDemand[] {
  const sources = new Map(
    program
      .getSourceFiles()
      .filter((source) => !source.isDeclarationFile && !program.isSourceFileFromExternalLibrary(source))
      .map((source) => [realpathSync(source.fileName), source]),
  )
  const acquireSites = new Map<string, JellySourceSpan[]>()
  const key = ({ file, start, end }: JellySourceSpan) => JSON.stringify([file, start, end])
  for (const { kind, site, entry } of model.calls) {
    if (kind !== 'resource-acquire') continue
    const previous = acquireSites.get(key(site))
    if (previous) previous.push(entry)
    else acquireSites.set(key(site), [entry])
  }
  const demands: JellyCoverageDemand[] = []
  // Discover demands from authored reports even when the framework graph omitted a site.
  for (const source of sources.values()) {
    for (const obligation of analyzeEffectsSource(program, source).obligations) {
      if (obligation.kind !== 'direct-effects' || obligation.evidence?.kind !== 'native-file-handoff')
        continue
      const evidence = obligation.evidence
      const scope = locate(sources, evidence.scopeCall, ts.isCallExpression)
      if (!scope) {
        demands.push({
          site: jellySourceSpan(source),
          callers: [],
          relation: 'resource-acquire',
          evidence: {
            kind: 'open',
            reason: 'The reported acquired-resource site could not be authenticated.',
          },
        })
        continue
      }
      const routes = acquireSites.get(key(scope))
      const driver = routes?.[0]
      const digest = driver && model.sources[driver.file]
      const unique = driver && routes?.every((route) => key(route) === key(driver))
      demands.push({
        site: scope,
        callers: [],
        relation: 'resource-acquire',
        evidence:
          driver && digest && unique
            ? { kind: 'known', target: { ...driver, sha256: digest } }
            : {
                kind: 'open',
                reason: 'The managed driver entry did not have an exact framework identity.',
              },
      })

      const factory = locate(sources, evidence.factory, callable)
      const acquire = locate(sources, evidence.acquireCall, ts.isCallExpression)
      demands.push({
        site: acquire ?? scope,
        callers: [scope],
        relation: 'javascript',
        evidence:
          factory && acquire
            ? { kind: 'known', target: factory }
            : { kind: 'open', reason: 'The authored factory call or callable could not be located.' },
      })

      const release = locate(sources, evidence.releaseCall, ts.isCallExpression)
      const releaseEntry =
        evidence.disposition === 'protected-transfer'
          ? locate(sources, evidence.releaseEntry, callable)
          : undefined
      demands.push({
        site: release ?? scope,
        callers: [scope],
        relation: 'javascript',
        evidence:
          release && releaseEntry && obligation.verdict === 'verified'
            ? { kind: 'known', target: releaseEntry }
            : {
                kind: 'open',
                reason: 'This release receiver lacks an authored private lease identity.',
              },
      })
    }
  }
  return demands
}
