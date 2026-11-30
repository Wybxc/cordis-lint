import { isAbsolute, relative, sep } from 'node:path'
import { pathToFileURL } from 'node:url'
import {
  nativeDiagnosticCatalog,
  sourceDiagnosticCatalog,
  type AnalysisReport,
} from '../analyzer/index.js'
import { diagnosticCatalog } from 'cordis-safe'

export type Format = 'terminal' | 'json' | 'sarif'
export interface Io {
  out(text: string): void
  err(text: string): void
}

interface Rule {
  readonly title: string
  readonly description: string
}

export const malformedJsonCode = 'CL3001'
const missingRuleCode = 'CL3099'
export const rules: ReadonlyMap<string, Rule> = new Map([
  ...Object.values(diagnosticCatalog).map(
    (entry) =>
      [
        entry.code,
        {
          title: entry.summary,
          description: entry.remedy,
        },
      ] as const,
  ),
  ...Object.entries(sourceDiagnosticCatalog),
  ...Object.entries(nativeDiagnosticCatalog),
  [
    malformedJsonCode,
    {
      title: 'Invalid JSON plan text.',
      description: 'Correct the JSON syntax and run the command again.',
    },
  ],
  [
    missingRuleCode,
    {
      title: 'Unregistered admission diagnostic.',
      description: 'Use the diagnostic message and underlying rule for details.',
    },
  ],
])

export type InputDiagnostic = AnalysisReport['diagnostics'][number]

interface Diagnostic {
  readonly code: string
  readonly rule: string
  readonly message: string
  readonly category: InputDiagnostic['category']
  readonly path: InputDiagnostic['path']
  readonly file?: string
  readonly uri?: string
  readonly line?: number
  readonly column?: number
  readonly endLine?: number
  readonly endColumn?: number
  readonly subject?: string
}

export interface Report {
  readonly formatVersion: 1
  readonly mode?: AnalysisReport['mode']
  readonly verdict: AnalysisReport['verdict']
  readonly strict: boolean
  readonly plans: number
  readonly components?: number
  readonly diagnostics: readonly Diagnostic[]
  readonly coverage: AnalysisReport['coverage']
  readonly obligations: AnalysisReport['obligations']
  readonly structuralWords?: AnalysisReport['structuralWords']
}

function comparable(a: string, b: string): number {
  return a < b ? -1 : a > b ? 1 : 0
}

function fileLocation(cwd: string, file?: string): Pick<Diagnostic, 'file' | 'uri'> {
  if (file === undefined) return {}
  const path = relative(cwd, file)
  const external = path === '..' || path.startsWith('..' + sep) || isAbsolute(path)
  return {
    file: path.split(sep).join('/') || '.',
    uri: external ? pathToFileURL(file).href : path.split(sep).map(encodeURIComponent).join('/') || '.',
  }
}

export function makeReport(reports: readonly AnalysisReport[], strict: boolean, cwd: string): Report {
  const mode = reports.find((entry) => entry.mode !== undefined)?.mode
  const verdict = reports.some((report) => report.verdict === 'refused')
    ? 'refused'
    : reports.some((report) => report.verdict === 'unknown')
      ? 'unknown'
      : 'admitted'
  const diagnostics = reports
    .flatMap((report) =>
      report.diagnostics.map((issue) => ({
        code: rules.has(issue.stableCode) ? issue.stableCode : missingRuleCode,
        rule: issue.code,
        category: issue.category,
        message: issue.message,
        path: issue.path,
        ...fileLocation(cwd, issue.file),
        line: issue.line,
        column: issue.column,
        endLine: issue.endLine,
        endColumn: issue.endColumn,
        subject: issue.subject,
      })),
    )
    .sort(
      (a, b) =>
        comparable(a.file ?? '', b.file ?? '') ||
        (a.line ?? 0) - (b.line ?? 0) ||
        (a.column ?? 0) - (b.column ?? 0) ||
        comparable(a.code, b.code) ||
        comparable(JSON.stringify(a.path), JSON.stringify(b.path)) ||
        comparable(a.message, b.message),
    )
  const relativeLocation = <Location extends { readonly file?: string }>(location: Location) => ({
    ...location,
    file: fileLocation(cwd, location.file).file,
  })
  const obligations = reports
    .flatMap((report) =>
      report.obligations.map((obligation): AnalysisReport['obligations'][number] => {
        if (
          obligation.kind === 'direct-effects' &&
          obligation.evidence.kind === 'direct-effect-witness'
        ) {
          return {
            ...relativeLocation(obligation),
            evidence: {
              ...obligation.evidence,
              sites: obligation.evidence.sites.map(relativeLocation),
            },
          }
        }
        if (obligation.kind === 'direct-effects' && obligation.evidence.kind === 'host-contract') {
          return {
            ...relativeLocation(obligation),
            evidence: {
              ...obligation.evidence,
              site: relativeLocation(obligation.evidence.site),
              borrowed: obligation.evidence.borrowed.map(relativeLocation),
            },
          }
        }
        if (
          obligation.kind === 'direct-effects' &&
          obligation.evidence.kind === 'native-file-handoff'
        ) {
          const evidence = obligation.evidence
          return {
            ...relativeLocation(obligation),
            evidence: {
              ...evidence,
              acquisition: relativeLocation(evidence.acquisition),
              acquireCall: relativeLocation(evidence.acquireCall),
              releaseCall: relativeLocation(evidence.releaseCall),
              scopeCall: relativeLocation(evidence.scopeCall),
              factory: relativeLocation(evidence.factory),
              ...(evidence.disposition === 'protected-transfer'
                ? {
                    protectedSetup: relativeLocation(evidence.protectedSetup),
                    compensation: relativeLocation(evidence.compensation),
                    transfer: relativeLocation(evidence.transfer),
                    release: relativeLocation(evidence.release),
                    releaseEntry: relativeLocation(evidence.releaseEntry),
                  }
                : {
                    boundary: relativeLocation(evidence.boundary),
                    ...(evidence.disposition === 'abandoned-before-transfer' && {
                      thrown: relativeLocation(evidence.thrown),
                    }),
                  }),
            },
          }
        }
        if (
          obligation.kind === 'direct-effects' &&
          obligation.evidence.kind === 'native-file-release'
        ) {
          const evidence = obligation.evidence
          return {
            ...relativeLocation(obligation),
            evidence: {
              ...evidence,
              acquisition: relativeLocation(evidence.acquisition),
              boundary: relativeLocation(evidence.boundary),
              helpers: evidence.helpers.map(relativeLocation),
              ...(evidence.close && { close: relativeLocation(evidence.close) }),
              ...(evidence.otherAcquisition && {
                otherAcquisition: relativeLocation(evidence.otherAcquisition),
              }),
            },
          }
        }
        if (
          obligation.kind === 'direct-effects' &&
          obligation.evidence.kind === 'resource-release-completion'
        ) {
          const evidence = obligation.evidence
          return {
            ...relativeLocation(obligation),
            evidence: {
              ...evidence,
              scopeCall: relativeLocation(evidence.scopeCall),
              acquireEntry: relativeLocation(evidence.acquireEntry),
              releaseEntry: relativeLocation(evidence.releaseEntry),
              boundary: relativeLocation(evidence.boundary),
              ...(evidence.site && { site: relativeLocation(evidence.site) }),
              ...(evidence.operation && { operation: relativeLocation(evidence.operation) }),
              ...(evidence.factory && { factory: relativeLocation(evidence.factory) }),
            },
          }
        }
        if (obligation.kind === 'direct-effects' && obligation.evidence.kind === 'native-file-work') {
          return {
            ...relativeLocation(obligation),
            evidence: {
              ...obligation.evidence,
              site: relativeLocation(obligation.evidence.site),
              boundary: relativeLocation(obligation.evidence.boundary),
              helpers: obligation.evidence.helpers.map(relativeLocation),
            },
          }
        }
        if (
          obligation.kind === 'direct-effects' &&
          obligation.evidence.kind === 'unproved-resource-driver'
        ) {
          return {
            ...relativeLocation(obligation),
            evidence: {
              ...obligation.evidence,
              driver: relativeLocation(obligation.evidence.driver),
            },
          }
        }
        if (
          obligation.kind === 'direct-effects' &&
          obligation.evidence.kind === 'async-work-ownership'
        ) {
          const { builtInDriver } = obligation.evidence
          return {
            ...relativeLocation(obligation),
            evidence: {
              ...obligation.evidence,
              site: relativeLocation(obligation.evidence.site),
              helpers: obligation.evidence.helpers.map(relativeLocation),
              ...(builtInDriver && {
                builtInDriver: { ...builtInDriver, factory: relativeLocation(builtInDriver.factory) },
              }),
            },
          }
        }
        if (
          obligation.kind === 'direct-effects' &&
          obligation.evidence.kind === 'direct-effect-source' &&
          obligation.evidence.continuationCandidate
        ) {
          const evidence = obligation.evidence
          const candidate = evidence.continuationCandidate!
          const attemptLocation = ({ site, via }: (typeof candidate.attempts)[number]) => ({
            site: relativeLocation(site),
            via: via.map(relativeLocation),
          })
          return {
            ...relativeLocation(obligation),
            evidence: {
              ...evidence,
              continuationCandidate: {
                ...candidate,
                attempts: [
                  attemptLocation(candidate.attempts[0]),
                  attemptLocation(candidate.attempts[1]),
                ],
              },
            },
          }
        }
        if (
          obligation.kind === 'direct-effects' &&
          obligation.evidence.kind === 'managed-staged-rollback'
        ) {
          const { evidence } = obligation
          return {
            ...relativeLocation(obligation),
            evidence: {
              ...evidence,
              activation: relativeLocation(evidence.activation),
              registration: relativeLocation(evidence.registration),
              acquisition: relativeLocation(evidence.acquisition),
              driver: relativeLocation(evidence.driver),
              driverBody: relativeLocation(evidence.driverBody),
            },
          }
        }
        if (obligation.kind === 'native-rollback') {
          const { evidence } = obligation
          return {
            ...relativeLocation(obligation),
            evidence: {
              ...evidence,
              setup: relativeLocation(evidence.setup),
              insertion: relativeLocation(evidence.insertion),
              interruption: relativeLocation(evidence.interruption),
              effectBody: relativeLocation(evidence.effectBody),
              enrollment: relativeLocation(evidence.enrollment),
              deletion: relativeLocation(evidence.deletion),
              ...(evidence.guard && {
                guard: { ...evidence.guard, site: relativeLocation(evidence.guard.site) },
              }),
            },
          }
        }
        if (obligation.kind === 'native-cancellation') {
          const { evidence } = obligation
          return {
            ...relativeLocation(obligation),
            evidence: Object.fromEntries(
              Object.entries(evidence).map(([field, value]) => [
                field,
                value && typeof value === 'object' && 'file' in value ? relativeLocation(value) : value,
              ]),
            ) as typeof evidence,
          }
        }
        if (obligation.kind === 'native-recovery') {
          const evidence = obligation.evidence
          return {
            ...relativeLocation(obligation),
            evidence: {
              ...evidence,
              cache: relativeLocation(evidence.cache),
              insertion: relativeLocation(evidence.insertion),
              ...(evidence.loader && {
                loader: {
                  ...evidence.loader,
                  anchorFile: fileLocation(cwd, evidence.loader.anchorFile).file!,
                  entryFile: fileLocation(cwd, evidence.loader.entryFile).file!,
                  declarationFile: fileLocation(cwd, evidence.loader.declarationFile).file!,
                },
              }),
              skipped: evidence.skipped.map((item) => ({ ...item, site: relativeLocation(item.site) })),
            },
          }
        }
        return relativeLocation(obligation)
      }),
    )
    .sort(
      (a, b) =>
        comparable(a.file ?? '', b.file ?? '') ||
        (a.line ?? 0) - (b.line ?? 0) ||
        (a.column ?? 0) - (b.column ?? 0) ||
        comparable(a.verdict, b.verdict),
    )
  const relativeOccurrence = <Occurrence extends { file: string }>(occurrence: Occurrence) => ({
    ...occurrence,
    file: fileLocation(cwd, occurrence.file).file!,
  })
  const structuralWords = reports
    .flatMap((entry) => entry.structuralWords ?? [])
    .map((receipt) => ({
      ...receipt,
      component: relativeOccurrence(receipt.component),
      ...(receipt.status === 'exact'
        ? {
            steps: receipt.steps.map((step) => ({
              ...step,
              at: relativeOccurrence(step.at),
              target: relativeOccurrence(step.target),
            })),
          }
        : { at: relativeOccurrence(receipt.at) }),
    }))
  const coverage = {
    sources: 0,
    declarations: 0,
    checkedDeclarations: 0,
    verified: 0,
    refuted: 0,
    unknown: 0,
  }
  const fields = Object.keys(coverage) as (keyof AnalysisReport['coverage'])[]
  for (const report of reports) {
    for (const field of fields) coverage[field] += report.coverage[field]
  }
  return {
    formatVersion: 1,
    ...(mode === undefined ? {} : { mode }),
    ...(mode === 'effects'
      ? { components: reports.reduce((sum, entry) => sum + (entry.components ?? 0), 0) }
      : {}),
    verdict,
    strict,
    plans: reports.reduce((sum, report) => sum + report.plans, 0),
    coverage,
    obligations,
    ...(mode === 'effects' && { structuralWords }),
    diagnostics,
  }
}

export function exitStatus(report: Report): number {
  const failed =
    report.verdict === 'refused' ||
    (report.strict && report.verdict === 'unknown') ||
    report.diagnostics.some(({ category }) => category === 'finding')
  return failed ? 1 : 0
}

export function printJson(io: Io, value: unknown): void {
  io.out(JSON.stringify(value, null, 2) + '\n')
}

function jsonPath(path: Diagnostic['path']): string {
  return '$' + path.map((part) => '[' + JSON.stringify(part) + ']').join('')
}

function terminal(report: Report, io: Io): void {
  for (const issue of report.diagnostics) {
    const coordinates = issue.line === undefined ? '' : `:${issue.line}:${issue.column ?? 1}`
    const location = issue.file ? `${issue.file}${coordinates} ` : ''
    const path = issue.path.length ? ` ${jsonPath(issue.path)}` : ''
    io.err(`${location}${issue.code}${path} ${issue.message}\n`)
  }
  const suffix = report.plans === 1 ? 'plan' : 'plans'
  const verdict =
    report.verdict === 'unknown' && report.strict ? 'unknown (strict check failed)' : report.verdict
  if (report.mode === 'native') {
    const findings = report.diagnostics.filter(({ category }) => category === 'finding').length
    io.out(
      `Cordis native lifecycle audit ${verdict}. ${findings} ${findings === 1 ? 'finding' : 'findings'}.\n`,
    )
  } else if (report.mode === 'effects') {
    const count = report.components ?? 0
    io.out(
      `Cordis direct effect audit ${verdict} for ${count} ${count === 1 ? 'component' : 'components'}.\n`,
    )
  } else {
    io.out(`Cordis admission ${verdict} for ${report.plans} ${suffix}.\n`)
  }
}

function sarif(report: Report, version: string) {
  const ids = [...new Set(report.diagnostics.map((issue) => issue.code))].sort()
  const ruleIndex = new Map(ids.map((id, index) => [id, index]))
  return {
    $schema:
      'https://raw.githubusercontent.com/oasis-tcs/sarif-spec/master/Schemata/sarif-schema-2.1.0.json',
    version: '2.1.0',
    runs: [
      {
        tool: {
          driver: {
            name: 'cordis-lint',
            semanticVersion: version,
            rules: ids.map((id) => ({
              id,
              shortDescription: { text: rules.get(id)?.title ?? id },
              ...(rules.has(id) ? { help: { text: rules.get(id)!.description } } : {}),
            })),
          },
        },
        properties: {
          verdict: report.verdict,
          ...(report.mode === undefined ? {} : { mode: report.mode }),
          plans: report.plans,
          strict: report.strict,
          coverage: report.coverage,
        },
        results: report.diagnostics.map((issue) => ({
          ruleId: issue.code,
          ruleIndex: ruleIndex.get(issue.code),
          level: issue.category === 'refusal' ? 'error' : 'warning',
          message: { text: issue.message },
          properties: {
            rule: issue.rule,
            category: issue.category,
            path: issue.path,
            ...(issue.subject === undefined ? {} : { subject: issue.subject }),
          },
          ...(issue.uri === undefined
            ? {}
            : {
                locations: [
                  {
                    physicalLocation: {
                      artifactLocation: { uri: issue.uri },
                      region: {
                        startLine: issue.line ?? 1,
                        ...(issue.column === undefined ? {} : { startColumn: issue.column }),
                        ...(issue.endLine === undefined ? {} : { endLine: issue.endLine }),
                        ...(issue.endColumn === undefined ? {} : { endColumn: issue.endColumn }),
                      },
                    },
                  },
                ],
              }),
        })),
      },
    ],
  }
}

export function printReport(report: Report, format: Format, version: string, io: Io): void {
  if (format === 'terminal') terminal(report, io)
  else if (format === 'sarif') printJson(io, sarif(report, version))
  else
    printJson(io, {
      ...report,
      diagnostics: report.diagnostics.map(({ uri: _uri, ...issue }) => issue),
    })
}
