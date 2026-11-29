# Migrating the DSH Free Search settings editor

This example migrates the two POST routes behind the settings editor in
`dsh-free-search@0.9.82`. It compares a native Cordis profile running the unmodified
plugin with a Cordis Safe profile using owned route callbacks. Both use the published
DSH WebServer, Connection session authentication, SettingsForms, ConfigEditor, and
Loader on temporary profiles. [Settings routes](https://github.com/DDDMUC/dsh-free-search/blob/adbbcbb2b91bf1b73b6535db8b24b0c33a6ceddb/lib/index.js#L975-L1016)
· [Report and stock-host scenarios](https://github.com/Wybxc/cordis-rocq/blob/dd021defaa23d6320e5d7af2507484c12b3276f9/checker/real/README.md)

## Run

Use Node 24 or later. The launcher runs the two profiles in a child process with
a private home, cache and credential store. It uses `sandbox-exec` on macOS and a
loopback-only network namespace on Linux. The Linux launcher needs user/network
namespaces, `unshare`, and `ip`. The comparison has been run on macOS. Package
installation fetches lockfile dependencies before the isolated execution begins.

```sh
pnpm --filter cordis-safe build
npm --prefix examples/dsh-free-search-settings/fixture ci --ignore-scripts --legacy-peer-deps
npm --prefix examples/dsh-free-search-settings/fixture test
```

## What it checks

- Both editors return the same settings metadata, redaction fields, revisioned write
  results, and error replies. The test renames Schemastery's process-local schema
  identifiers before it compares the complete schema graph. It signs in through
  the normal DSH browser-session flow and verifies that a `promptLanguage` edit
  reaches the actual profile YAML. Unauthenticated, invalid-body, wrong-method,
  unexposed-namespace, and stale-revision requests exercise the existing policy.
- The native plugin remains active when another owner has already registered the
  exact mutation route. The competing handler answers the request. Restarting
  `systemPrompt` after an explicit remount leaves an active native plugin with
  the describe route gone.
- The managed listener reserves one ingress seat per pathname. Two managed owners
  produce HTTP 409 in both registration orders. Neither handler executes, and
  the other route stays available. Removing the competing owner restores the
  mutation route.
- A real profile file lock holds an admitted mutation. After a logical provider
  restart is requested, the old generation drains and the stable HTTP listener
  refuses fresh editor requests. The admitted write completes after the lock is
  released. The editor binds to a new generation without reinstalling the plugin.

The managed adapter owns the two exact-path registrations and the profile-facing
generation. The published HTTP listener and native settings services stay live
during that logical restart. Settings edits are durable business effects.
Coexistence with additional native route owners would require those owners to share
the same ingress authority. [Managed ownership and scope](fixture/managed-routes.ts)

## Provenance

The native side loads the unmodified npm release. The managed side checks the
SHA-256 of the same release's `lib/index.js` and adds an export for its private
route factory in a temporary package copy. The original handler bodies and Config
schema are used in both profiles. The new loader entry exposes the published
schema and leaves route registration to Cordis Safe. The fixture covers the
settings read/write pair. The plugin's search, credential-management, and
maintenance routes remain separate workflows.

The published packages are MIT-licensed. The fixture installs the pinned DSH
`0.2.2-rc.5` components and Cordis `4.1.0`. The upstream notices are included with
the installed packages and the temporary copy. [Plugin license at the pinned source](https://github.com/DDDMUC/dsh-free-search/blob/adbbcbb2b91bf1b73b6535db8b24b0c33a6ceddb/LICENSE)
· [DSH source repository](https://github.com/deepseek-ai/deepseek-harness)
· [Dependency lock](fixture/package-lock.json)
