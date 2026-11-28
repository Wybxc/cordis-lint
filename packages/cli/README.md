# @cordis-lint/cli

Access Cordis lifecycle-plan admission from a shell, CI runner, or SARIF consumer. Install the
package as a project dependency and invoke its `cordis-lint` executable.

```sh
cordis-lint init
cordis-lint check cordis.plan.json --strict
cordis-lint check --project tsconfig.json --strict --format sarif
cordis-lint explain CL1012
cordis-lint inspect cordis.plan.json --format json
```

Checks return 1 for a refusal or for unknown coverage under `--strict`. The `json` and `sarif`
formats write results to stdout. The CLI checks TypeScript declarations without executing their modules.
