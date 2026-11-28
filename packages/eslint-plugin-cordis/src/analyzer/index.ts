import { checkPlan } from 'cordis-safe'
import { modelIssue, planObligation, report, type AnalysisReport } from './report.ts'

export {
  renderDiagnostic,
  nativeDiagnosticCatalog,
  sourceDiagnosticCatalog,
  sourceDiagnosticCode,
  type AnalysisCoverage,
  type AnalysisDiagnostic,
  type AnalysisEvidence,
  type AnalysisLocation,
  type AnalysisObligation,
  type AnalysisReport,
  type AnalysisVerdict,
} from './report.ts'
export { analyzeProject, type ProjectAnalysisOptions } from './project.ts'
export { analyzeSource } from './source.ts'
export { analyzeNativeSource, type NativeFinding } from './native.ts'

export function analyzePlan(input: unknown): AnalysisReport {
  const diagnostics = checkPlan(input).map((issue) => modelIssue(issue))
  const obligation = planObligation(diagnostics.length ? 'refuted' : 'verified', {
    kind: 'model-checker',
    checker: 'checkPlan',
  })
  return report(1, diagnostics, [obligation], 0)
}
