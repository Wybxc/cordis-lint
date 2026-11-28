import { analyzeSource, renderDiagnostic, sourceDiagnosticCode } from '@cordis-lint/analyzer'
import type { Linter, Rule } from 'eslint'
import ts from 'typescript'

interface ParserServices {
  readonly program?: ts.Program
  readonly esTreeNodeToTSNodeMap?: { get(node: object): ts.Node | undefined }
}

const closedPlan: Rule.RuleModule = {
  meta: {
    type: 'problem',
    docs: {
      description: 'Check a closed Cordis plan using the model admission checker.',
      url: 'https://github.com/Wybxc/cordis-lint/tree/main/packages/eslint-plugin#closed-plan',
    },
    messages: { diagnostic: '{{detail}}' },
    schema: [],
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

        for (const issue of analyzeSource(program, source).diagnostics) {
          const data = { detail: renderDiagnostic(issue) }
          if (issue.line !== undefined && issue.column !== undefined) {
            context.report({
              loc: { line: issue.line, column: issue.column - 1 },
              messageId: 'diagnostic',
              data,
            })
          } else {
            context.report({ node, messageId: 'diagnostic', data })
          }
        }
      },
    }
  },
}

const strict: Linter.Config = {
  name: 'cordis-lint/strict',
  linterOptions: { noInlineConfig: true },
  rules: { 'cordis-lint/closed-plan': 'error' },
}

export const rules = { 'closed-plan': closedPlan } as const
export const configs: { readonly strict: Linter.Config } = { strict }

interface CordisLintPlugin {
  readonly meta: { readonly name: string; readonly version: string }
  readonly rules: typeof rules
  readonly configs: typeof configs
}

const plugin: CordisLintPlugin = {
  meta: { name: 'eslint-plugin-cordis-lint', version: '0.1.0' },
  rules,
  configs,
}
strict.plugins = { 'cordis-lint': plugin }

export default plugin
