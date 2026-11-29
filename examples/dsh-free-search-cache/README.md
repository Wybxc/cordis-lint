# Migrating a real DSH tool to Cordis Safe

This example ports the complete `cache_search` registration from `dsh-free-search@0.9.82`.
It uses the published plugin's localized tool definition, argument validation, result schema,
renderer, and SQLite search. The migration gives one managed contribution both a model-facing
schema and a callable handler. [Pinned plugin source](https://github.com/DDDMUC/dsh-free-search/blob/adbbcbb2b91bf1b73b6535db8b24b0c33a6ceddb/lib/research.js#L1375-L1415)
· [Managed protocol](fixture/managed-tools.ts)

## Run the comparison

Use Node 24 or later. From the repository root, build Cordis Safe and install the fixture's
locked dependencies in its independent npm project.

```sh
pnpm --filter cordis-safe build
npm --prefix examples/dsh-free-search-cache/fixture ci --ignore-scripts --legacy-peer-deps
npm --prefix examples/dsh-free-search-cache/fixture test
```

The comparison uses temporary SQLite data and standalone in-process calls. The npm installation
fetches the exact package releases in [the fixture lockfile](fixture/package-lock.json).

## What the comparison checks

- Native Cordis 4.1.0 runs the actual DSH `systemPrompt`, `tools`, and native executor from
  release `0.2.2-rc.5`. The fixture mounts the published tool with the plugin's context-keyed
  apply guard and the relevant dependencies. After a prompt provider restart, the new native tools
  service loses the tool from both prompt assembly and dispatch. Explicit plugin reinstall
  restores it. [Original apply guard](https://github.com/DDDMUC/dsh-free-search/blob/adbbcbb2b91bf1b73b6535db8b24b0c33a6ceddb/lib/index.js#L1543-L1550)
  · [DSH Tools package](https://www.npmjs.com/package/@deepseek-ai/dsh-tools/v/0.2.2-rc.5)
  · [Report and real-host replay](https://github.com/Wybxc/cordis-rocq/blob/dd021defaa23d6320e5d7af2507484c12b3276f9/checker/real/README.md)
- In Cordis Safe, the prompt provider, tools provider and plugin form the same dependency chain.
  The DSH execution pipeline resolves the definition supplied by the managed contribution. The
  comparison checks the model-visible JSON schemas and complete DSH results for a successful
  lookup, a clamped limit, an empty query result and invalid arguments. It also checks the
  Chinese schema and disabled state through managed reconfiguration.
- Two real DSH execution hooks pause calls before dispatch and after the tool body completes.
  On the native side, the first call loses its tool at dispatch while the second completes.
  On the managed side, fresh calls are refused during retirement and both admitted calls
  settle through the old registration. The providers and plugin then get fresh generations,
  and discovery and dispatch recover without reinstalling the plugin.

Both runs use the upstream process-global SQLite cache. The hold checks managed registration,
invocation and provider lifetime. A scoped SQLite driver, the settings HTTP bridge, and the
other search tools would each require separate migration work. [Upstream cache implementation](https://github.com/DDDMUC/dsh-free-search/blob/adbbcbb2b91bf1b73b6535db8b24b0c33a6ceddb/lib/cache.js)

The fixture consumes MIT-licensed releases of the plugin and DSH packages.
[Plugin license](https://github.com/DDDMUC/dsh-free-search/blob/adbbcbb2b91bf1b73b6535db8b24b0c33a6ceddb/LICENSE)
· [DSH source repository](https://github.com/deepseek-ai/deepseek-harness)
