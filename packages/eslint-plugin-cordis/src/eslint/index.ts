import { resolve } from 'node:path'
import {
  analyzeEffectsSource,
  analyzeNativeSource,
  analyzeSource,
  compileSource,
  renderDiagnostic,
  sourceDiagnosticCode,
} from '../analyzer/index.js'
import type { Linter, Rule } from 'eslint'
import ts from 'typescript'

export { createJellyEffectsConfig, type JellyEffectsConfigOptions } from './jelly-effects.js'

interface ParserServices {
  readonly program?: ts.Program
  readonly esTreeNodeToTSNodeMap?: { get(node: object): ts.Node | undefined }
}

interface SourceDiagnostic {
  readonly detail: string
  readonly line?: number
  readonly column?: number
  readonly endLine?: number
  readonly endColumn?: number
}

function sourceRule(
  name: string,
  description: string,
  analyze: (
    program: ts.Program,
    source: ts.SourceFile,
    options: readonly unknown[],
    cwd: string,
  ) => readonly SourceDiagnostic[],
  schema: Rule.RuleMetaData['schema'] = [],
): Rule.RuleModule {
  return {
    meta: {
      type: 'problem',
      docs: {
        description,
        url: `https://github.com/Wybxc/cordis-lint/tree/main/packages/eslint-plugin-cordis#${name}`,
      },
      messages: { diagnostic: '{{detail}}' },
      schema,
    },
    create(context) {
      return {
        Program(node) {
          const services = context.sourceCode.parserServices as ParserServices | undefined
          const program = services?.program
          const source = services?.esTreeNodeToTSNodeMap?.get(node)
          if (!program || !source || !ts.isSourceFile(source)) {
            context.report({
              node,
              messageId: 'diagnostic',
              data: {
                detail:
                  sourceDiagnosticCode('ROCQ_TYPES') +
                  ' Configure the TypeScript ESLint parser with a project.',
              },
            })
            return
          }

          for (const { detail, line, column, endLine, endColumn } of analyze(
            program,
            source,
            context.options,
            context.cwd,
          )) {
            const messageId = 'diagnostic'
            const data = { detail }
            if (line === undefined || column === undefined) {
              context.report({ node, messageId, data })
              continue
            }
            const start = { line, column: column - 1 }
            const loc =
              endLine === undefined || endColumn === undefined
                ? start
                : { start, end: { line: endLine, column: endColumn - 1 } }
            context.report({ loc, messageId, data })
          }
        },
      }
    },
  }
}

const closedPlan = sourceRule(
  'closed-plan',
  'Check a closed Cordis plan using the model admission checker.',
  (program, source) =>
    analyzeSource(program, source).diagnostics.map((issue) => ({
      ...issue,
      detail: renderDiagnostic(issue),
    })),
)

const nativeLifecycle = sourceRule(
  'native-lifecycle',
  'Report supported lifecycle migration findings in native Cordis plugins.',
  (program, source) =>
    analyzeNativeSource(program, source).map((issue) => ({
      ...issue,
      detail: issue.code + ' ' + issue.message,
    })),
)

const directEffects = sourceRule(
  'direct-effects',
  'Report definite lifetime and host-effect violations in direct Cordis components.',
  (program, source) =>
    analyzeEffectsSource(program, source)
      .diagnostics.filter(({ category }) => category === 'refusal')
      .map((issue) => {
        const detail = renderDiagnostic(issue)
        return issue.file === source.fileName ? { ...issue, detail } : { detail }
      }),
)

const compiledPlan = sourceRule(
  'compiled-plan',
  'Interpret a named component plan and check its generated lifecycle IR.',
  (program, source, options, cwd) => {
    const settings = options[0] as
      { readonly exportName?: string; readonly config?: string } | undefined
    const config = settings?.config === undefined ? undefined : resolve(cwd, settings.config)
    const result = compileSource(program, source, { exportName: settings?.exportName, config })
    return result.diagnostics.map((issue) => {
      const detail = renderDiagnostic(issue)
      if (issue.file === source.fileName) return { ...issue, detail }
      const location =
        issue.file === undefined ? '' : `${issue.file}:${issue.line ?? 1}:${issue.column ?? 1} `
      return { detail: location + detail }
    })
  },
  [
    {
      type: 'object',
      properties: {
        exportName: { type: 'string', minLength: 1 },
        config: { type: 'string', minLength: 1 },
      },
      additionalProperties: false,
    },
  ],
)

const strict: Linter.Config = {
  name: 'cordis/strict',
  linterOptions: { noInlineConfig: true },
  rules: { 'cordis/closed-plan': 'error' },
}

const native: Linter.Config = {
  name: 'cordis/native',
  rules: { 'cordis/native-lifecycle': 'warn' },
}

const compiled: Linter.Config = {
  name: 'cordis/compiled',
  linterOptions: { noInlineConfig: true },
  rules: { 'cordis/compiled-plan': 'error' },
}

const effects: Linter.Config = {
  name: 'cordis/effects',
  rules: { 'cordis/direct-effects': 'error' },
}

export const rules = {
  'closed-plan': closedPlan,
  'direct-effects': directEffects,
  'compiled-plan': compiledPlan,
  'native-lifecycle': nativeLifecycle,
} as const
export const configs: {
  readonly strict: Linter.Config
  readonly compiled: Linter.Config
  readonly native: Linter.Config
  readonly effects: Linter.Config
} = { strict, compiled, native, effects }

interface CordisLintPlugin {
  readonly meta: { readonly name: string; readonly version: string }
  readonly rules: typeof rules
  readonly configs: typeof configs
}

const plugin: CordisLintPlugin = {
  meta: { name: 'eslint-plugin-cordis', version: '0.1.0' },
  rules,
  configs,
}
strict.plugins = { cordis: plugin }
compiled.plugins = { cordis: plugin }
native.plugins = { cordis: plugin }
effects.plugins = { cordis: plugin }

export default plugin
