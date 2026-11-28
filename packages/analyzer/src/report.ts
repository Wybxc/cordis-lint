import { diagnosticCode, type Diagnostic } from '@cordis-lint/model'

const sourceCodes = {
  ROCQ_IMPORT: 'CL2001',
  ROCQ_DECLARATION: 'CL2002',
  ROCQ_LITERAL: 'CL2003',
  ROCQ_NO_PLAN: 'CL2004',
  NO_ANALYSIS_SOURCE: 'CL2005',
  TYPESCRIPT_SOURCE: 'CL2006',
  ROCQ_TYPES: 'CL2007',
} as const

export const sourceDiagnosticCatalog: Readonly<Record<string, { title: string; description: string }>> =
  {
    CL2001: {
      title: 'Unresolved plan constructor',
      description:
        'The plan constructor must be a direct value import from the installed Cordis model.',
    },
    CL2002: {
      title: 'Open plan declaration',
      description:
        'Use a top-level const initialized by a direct call to definePlan with one inline argument.',
    },
    CL2003: {
      title: 'Non-literal plan data',
      description:
        'Plan source uses inline JSON data with explicit properties and no executable expressions.',
    },
    CL2004: {
      title: 'No recognized plan',
      description: 'The analyzer has no closed Cordis plan declaration to check in the given source.',
    },
    CL2005: {
      title: 'Source outside the TypeScript program',
      description:
        'The analyzer needs the source and its bindings from the same TypeScript compiler program.',
    },
    CL2006: {
      title: 'TypeScript source error',
      description: 'TypeScript reported a compilation error before the project could be admitted.',
    },
    CL2007: {
      title: 'Missing TypeScript parser services',
      description:
        'Configure the ESLint TypeScript parser with projectService, project or an explicit TypeScript Program.',
    },
    CL2099: {
      title: 'Unknown source diagnostic',
      description: 'The analysis reported an unrecognized source condition.',
    },
  }

export function sourceDiagnosticCode(rawCode: string): string {
  if (/^TS[0-9]+$/.test(rawCode)) return sourceCodes.TYPESCRIPT_SOURCE
  return Object.hasOwn(sourceCodes, rawCode)
    ? sourceCodes[rawCode as keyof typeof sourceCodes]
    : 'CL2099'
}

export type AnalysisVerdict = 'admitted' | 'refused' | 'unknown'

export interface AnalysisLocation {
  readonly file?: string
  readonly line?: number
  readonly column?: number
}

export interface AnalysisDiagnostic extends Diagnostic, AnalysisLocation {
  readonly stableCode: string
  readonly category: 'refusal' | 'unknown'
}

export type AnalysisEvidence =
  | { readonly kind: 'model-checker'; readonly checker: 'checkPlan' }
  | { readonly kind: 'front-end-refusal' }
  | { readonly kind: 'unsupported-source' }

export interface AnalysisObligation extends AnalysisLocation {
  readonly kind: 'plan-admission'
  readonly verdict: 'verified' | 'refuted' | 'unknown'
  readonly evidence: AnalysisEvidence
}

export interface AnalysisCoverage {
  readonly sources: number
  readonly declarations: number
  readonly checkedDeclarations: number
  readonly verified: number
  readonly refuted: number
  readonly unknown: number
}

export interface AnalysisReport {
  readonly verdict: AnalysisVerdict
  readonly plans: number
  readonly diagnostics: readonly AnalysisDiagnostic[]
  readonly obligations: readonly AnalysisObligation[]
  readonly coverage: AnalysisCoverage
}

export function sourceIssue(
  raw: Diagnostic,
  category: AnalysisDiagnostic['category'],
  location: AnalysisLocation = {},
): AnalysisDiagnostic {
  return { ...raw, ...location, category, stableCode: sourceDiagnosticCode(raw.code) }
}

export function modelIssue(raw: Diagnostic, location: AnalysisLocation = {}): AnalysisDiagnostic {
  return { ...raw, ...location, category: 'refusal', stableCode: diagnosticCode(raw.code) }
}

export function planObligation(
  verdict: AnalysisObligation['verdict'],
  evidence: AnalysisEvidence,
  location: AnalysisLocation = {},
): AnalysisObligation {
  return { kind: 'plan-admission', verdict, evidence, ...location }
}

export function report(
  plans: number,
  diagnostics: readonly AnalysisDiagnostic[],
  obligations: readonly AnalysisObligation[],
  sources: number,
): AnalysisReport {
  let verdict: AnalysisVerdict = 'admitted'
  if (diagnostics.some((item) => item.category === 'refusal')) verdict = 'refused'
  else if (!plans || diagnostics.some((item) => item.category === 'unknown')) verdict = 'unknown'

  const coverage = {
    sources,
    declarations: plans,
    checkedDeclarations: 0,
    verified: 0,
    refuted: 0,
    unknown: 0,
  }
  for (const obligation of obligations) {
    coverage[obligation.verdict] += 1
    if (obligation.evidence.kind === 'model-checker') coverage.checkedDeclarations += 1
  }
  return Object.freeze({
    verdict,
    plans,
    diagnostics: Object.freeze(
      diagnostics.map((item) => Object.freeze({ ...item, path: Object.freeze([...item.path]) })),
    ),
    obligations: Object.freeze(
      obligations.map((item) =>
        Object.freeze({ ...item, evidence: Object.freeze({ ...item.evidence }) }),
      ),
    ),
    coverage: Object.freeze(coverage),
  })
}

export function renderDiagnostic(issue: AnalysisDiagnostic): string {
  const path = issue.path.reduce<string>(
    (output, key) =>
      typeof key === 'number' ? output + '[' + key + ']' : output + '[' + JSON.stringify(key) + ']',
    '$',
  )
  return issue.stableCode + ' ' + path + ' ' + issue.message
}
