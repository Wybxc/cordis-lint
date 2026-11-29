import type { ToolSchema } from '@deepseek-ai/dsh-llm'
import { isJsonValue } from '@deepseek-ai/dsh-util-values'
import {
  projectToolSchema,
  type ToolDefinition,
  type ToolExecutionResult,
} from '@deepseek-ai/dsh-tools'
import {
  catalogedCallback,
  defineComponent,
  defineService,
  select,
  type JsonValue,
} from '../../../packages/cordis-safe/lib/index.js'

type ToolCall = { id: string; args: unknown }
type ToolConfiguration = {
  definition: ToolDefinition | undefined
  execute(
    definition: ToolDefinition,
    input: ToolCall,
    signal: AbortSignal,
  ): Promise<ToolExecutionResult>
}

type JSONParameters = Record<string, JsonValue>
type CatalogSchema = Omit<ToolSchema, 'parameters'> & { parameters: JSONParameters }

function hasJsonParameters(parameters: ToolSchema['parameters']): parameters is JSONParameters {
  return isJsonValue(parameters)
}

const catalog = catalogedCallback<[name: string], ToolCall, ToolExecutionResult, CatalogSchema>()
const Prompt = defineService('prompt dependency', {})
export const Tools = defineService('DSH tools', {
  schemas: catalog.entries,
  execute: catalog.callback,
})
const Register = select(Tools, { activate: ['execute'] })

export const PromptProvider = defineComponent({ name: 'prompt provider', exports: [Prompt] }, (ctx) => {
  ctx.provide(Prompt)
})

export const ToolsProvider = defineComponent(
  {
    name: 'tools provider',
    requires: [Prompt],
    exports: [Tools],
  },
  (ctx) => {
    ctx.provide(Tools)
  },
)

export const CacheSearch = defineComponent(
  { name: 'cache_search', requires: [Register] },
  (ctx, { definition, execute }: ToolConfiguration) => {
    if (!definition) return
    const { parameters, ...schema } = projectToolSchema(definition, true)
    if (!hasJsonParameters(parameters)) throw new TypeError('Expected lossless JSON tool parameters.')
    ctx.use(Register).execute(definition.name, {
      value: { ...schema, parameters },
      handle: (input, scope) => execute(definition, input, scope.signal),
    })
  },
)
