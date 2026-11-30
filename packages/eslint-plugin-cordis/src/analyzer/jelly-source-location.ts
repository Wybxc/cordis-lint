import { realpathSync } from 'node:fs'
import ts from 'typescript'
import type { AnalysisLocation } from './report.js'

/** Match the source analyzer's exact occurrence to the authored syntax node. */
export function locate<T extends ts.Node>(
  sources: ReadonlyMap<string, ts.SourceFile>,
  location: AnalysisLocation,
  match: (node: ts.Node) => node is T,
): T | undefined {
  const { file, line, column, endLine, endColumn } = location
  if (!file || !line || !column || !endLine || !endColumn) return
  const source = sources.get(realpathSync(file))
  if (!source) return
  const start = source.getPositionOfLineAndCharacter(line - 1, column - 1)
  const end = source.getPositionOfLineAndCharacter(endLine - 1, endColumn - 1)
  function visit(node: ts.Node): T | undefined {
    const at = node.getStart(source)
    if (at > start || node.end < end) return
    if (at === start && node.end === end && match(node)) return node
    return ts.forEachChild(node, visit)
  }
  return visit(source)
}

export const callable = (node: ts.Node): node is ts.FunctionLikeDeclaration =>
  ts.isFunctionDeclaration(node) ||
  ts.isFunctionExpression(node) ||
  ts.isArrowFunction(node) ||
  ts.isMethodDeclaration(node)
