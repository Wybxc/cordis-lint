export interface Diagnostic {
  readonly code: string
  readonly message: string
  readonly path: readonly (string | number)[]
}

export interface DiagnosticCatalogEntry {
  readonly code: string
  readonly summary: string
  readonly remedy: string
}

export const diagnosticCatalog: Readonly<Record<string, DiagnosticCatalogEntry>> = Object.freeze({
  shape: {
    code: 'CL1001',
    summary: 'Unexpected declaration shape.',
    remedy: 'Use a plain record or a dense array at the indicated path.',
  },
  'unknown-field': {
    code: 'CL1002',
    summary: 'Unknown field in the plan.',
    remedy: 'Remove the field or spell a declared field name as documented.',
  },
  name: {
    code: 'CL1003',
    summary: 'Missing declaration name.',
    remedy: 'Use a nonempty service, component, slot, event or payload name.',
  },
  'duplicate-name': {
    code: 'CL1004',
    summary: 'A name is listed more than once.',
    remedy: 'Keep a single declaration of each name in the list.',
  },
  'json-value': {
    code: 'CL1005',
    summary: 'A payload is outside finite JSON.',
    remedy: 'Provide plain immutable data with finite numbers and string-keyed objects.',
  },
  'json-cycle': {
    code: 'CL1006',
    summary: 'A JSON value contains a cycle.',
    remedy: 'Express references as ordinary finite JSON values.',
  },
  priority: {
    code: 'CL1007',
    summary: 'Invalid contribution priority.',
    remedy: 'Use a nonnegative safe integer.',
  },
  instruction: {
    code: 'CL1008',
    summary: 'Unknown startup instruction.',
    remedy: 'Choose provide, put, read, put-read, acquire, spawn or fail.',
  },
  unreachable: {
    code: 'CL1009',
    summary: 'An instruction follows explicit failure.',
    remedy: 'End the startup list at fail.',
  },
  'undeclared-provision': {
    code: 'CL1010',
    summary: 'A component provides an undeclared key.',
    remedy: 'Declare the key in provides or remove the instruction.',
  },
  'duplicate-provision': {
    code: 'CL1011',
    summary: 'A startup path provides the same key twice.',
    remedy: 'Keep one provide instruction, then use put for contributions.',
  },
  'undeclared-access': {
    code: 'CL1012',
    summary: 'An operation cannot resolve its target service.',
    remedy:
      'Declare the service in requires, put it in the selected optional presence set or provide it earlier in the program.',
  },
  'total-provision': {
    code: 'CL1013',
    summary: 'A successful startup may omit a declared provision.',
    remedy: 'Provide every declared key in each program that can finish.',
  },
  'optional-overlap': {
    code: 'CL1014',
    summary: 'A key is both required and optional.',
    remedy: 'Choose a single dependency kind.',
  },
  'undeclared-optional': {
    code: 'CL1015',
    summary: 'A variant refers to an undeclared optional key.',
    remedy: 'Declare the key in optional or remove it from when.',
  },
  'ambiguous-variant': {
    code: 'CL1016',
    summary: 'Multiple variants match the same optional presence set.',
    remedy: 'Keep one program for that set.',
  },
  'unknown-component': {
    code: 'CL1017',
    summary: 'A child names an undefined component.',
    remedy: 'Declare the target component or correct its name.',
  },
  'rank-cycle': {
    code: 'CL1018',
    summary: 'Lifecycle declarations contain a cycle.',
    remedy: 'Break a required, optional, spawn or reaction edge in the reported cycle.',
  },
  'unreadable-data': {
    code: 'CL1019',
    summary: 'Admission could not read the declaration.',
    remedy: 'Use plain finite input or load it from trusted JSON text.',
  },
  'scoped-dependency': {
    code: 'CL1030',
    summary: 'Unknown scoped dependency kind.',
    remedy: 'Declare the dependency as local or global.',
  },
  'scoped-instruction': {
    code: 'CL1031',
    summary: 'The operation is outside scoped startup.',
    remedy: 'Use provide, put, spawn or fail.',
  },
  'scoped-local-provider': {
    code: 'CL1032',
    summary: 'A private dependency has no guaranteed ancestor provider.',
    remedy: 'Supply it privately on every reachable parent path, or declare a global dependency.',
  },
  'scoped-global-inheritance': {
    code: 'CL1033',
    summary:
      'A startup or reaction child requires a global service absent from its parent’s dependencies.',
    remedy:
      'Declare the missing service as a global dependency on this parent so it can commit the selection the child inherits.',
  },
  'prepared-read-answer': {
    code: 'CL1024',
    summary: 'Invalid answer in a component world.',
    remedy: 'Use a value answer carrying finite JSON or an explicit refusal.',
  },
  'unknown-read-request': {
    code: 'CL1025',
    summary: 'A read has no declared world response.',
    remedy: 'Declare a fixed answer for the request in this component’s world.',
  },
  'duplicate-read-binding': {
    code: 'CL1026',
    summary: 'A read binding is declared more than once.',
    remedy: 'Choose a different binding name for the additional read.',
  },
  'unknown-read-binding': {
    code: 'CL1027',
    summary: 'An operation refers to an unavailable read binding.',
    remedy: 'Bind the read earlier in the same base or variant program.',
  },
  'resource-runtime-required': {
    code: 'CL1021',
    summary: 'The declaration requires the resource runtime.',
    remedy: 'Use createResourceRuntime with a driver for each acquire instruction.',
  },
  'resource-profile': {
    code: 'CL1022',
    summary: 'The declaration is outside the resource accounting profile.',
    remedy: 'Use core startup programs and static reaction targets within the resource runtime.',
  },
  'missing-resource-driver': {
    code: 'CL1023',
    summary: 'The declared resource driver is unavailable.',
    remedy: 'Install an own callable driver under the name used by acquire.',
  },
  'failure-profile': {
    code: 'CL1020',
    summary: 'The plan is outside the confluent startup profile.',
    remedy:
      'Use root orchestration over core programs with nonproviding startup children, or choose the general runtime profile.',
  },
})

export function diagnosticCode(code: string): string {
  return Object.hasOwn(diagnosticCatalog, code) ? diagnosticCatalog[code].code : code
}
