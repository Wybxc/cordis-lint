import { checkPlan } from '@cordis-lint/model'
import { modelIssue, planObligation, report, type AnalysisReport } from './report.ts'

export {
  renderDiagnostic,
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
export { analyzeProject } from './project.ts'
export { analyzeSource } from './source.ts'

export function analyzePlan(input: unknown): AnalysisReport {
  const diagnostics = checkPlan(input).map((issue) => modelIssue(issue))
  const obligation = planObligation(diagnostics.length ? 'refuted' : 'verified', {
    kind: 'model-checker',
    checker: 'checkPlan',
  })
  return report(1, diagnostics, [obligation], 0)
}
