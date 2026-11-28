# ESLint for Cordis plans

Enable the strict flat config on TypeScript plan files. Configure the parser
with a project that includes those files.

```js
import parser from '@typescript-eslint/parser'
import cordis from 'eslint-plugin-cordis-lint'

export default [
  {
    ...cordis.configs.strict,
    files: ['src/**/*.plan.ts'],
    languageOptions: { parser, parserOptions: { projectService: true } },
  },
]
```

## `closed-plan`

Declare each plan as a top-level `const` initialized by `definePlan` from
`@cordis-lint/model`. A renamed direct import is supported. Inline objects and
arrays can contain strings, finite numbers, booleans, and null. Properties use
explicit keys. The strict config reports model admission diagnostics,
unresolved constructor bindings, unsupported source expressions, and missing
TypeScript parser services.

This rule checks admission of the literal plan from the same model checker
the runtime uses. A selected file without a recognized plan has an unknown
verdict. Scope the ESLint config to your plan files.
