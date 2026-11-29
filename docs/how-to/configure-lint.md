# Configure lint for TypeScript components

Enable the typed effects preset in the application's ESLint flat config.
The TypeScript project must include the files selected by the glob.
[ESLint package and presets](../../packages/eslint-plugin-cordis/README.md)

```js
import parser from '@typescript-eslint/parser'
import cordis from 'eslint-plugin-cordis'

export default [
  {
    ...cordis.configs.effects,
    files: ['src/components/**/*.ts'],
    languageOptions: { parser, parserOptions: { projectService: true } },
  },
]
```

Use the standalone CLI to review per-obligation results. From the repository
root after building the packages, try the real HTTP app.

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check \
  --effects --project examples/lifecycle-effects/tsconfig.json
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs explain CL6002
```

The HTTP example reports Unknown for obligations that depend on opaque I/O,
resource drivers, or other facts the checker cannot establish. A Verified
result establishes its named obligation. A Refused result supplies evidence
of a violation. Inspect the source location before changing the code.

Add `--format json` for machine-readable coverage or `--format sarif` for a
CI report. The default audit can succeed with Unknown obligations. Add
`--strict` when the selected project should require every reported obligation
to be verified. Use `cordis.configs.native` or `check --native` for the
supported migration findings in native Cordis source. [CLI reference](../reference/cli.md)
