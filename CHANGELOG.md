# Changelog

## Unreleased

- Ship construction and runtime as `cordis-safe` and static tooling as `eslint-plugin-cordis`.
- Add strict declaration checks, structured diagnostics and SARIF output.
- Pin the Rocq lifecycle model by Git submodule and replay core, extension and failure traces.
- Exercise actual HTTP, provider replacement, payload reactions and native Cordis integration.
- Inherit scoped global service choices across startup and reaction child edges. Admission reports
  missing parent dependencies as `CL1033`. Eligible plan metadata reports `spawnConfluence.declarationEligible`.
- Block child activation when an inherited public binding retires, loses to a higher priority,
  or ties. A child can still inherit a genuinely absent optional binding.

- Execute typed TypeScript components directly, including registered async handlers, generation-pinned
  calls, optional and private service views, and owned resource cleanup.
- Analyze direct component source through `check --effects`, the standalone analyzer, and the typed ESLint preset.
- Track whether a joined file-opening Promise delivers the exact handle to its caller. Report
  a supported path that drops the handle through `CL6010` and reuse the existing close
  check when the caller receives it.
- Follow a checked helper's rejection through an explicit `await` into the caller's `catch`.
  Apply the finalizer before deciding whether a returned Promise is adopted.
- Compose direct activation effect bounds across branches and helper calls. Assembly `bounds`
  uses charged activation effects, and `programBound` still describes structural projection.
- Track ordered continuations through inspectable helpers and report evidenced repeat calls.
- Report known module-initialization effects as separate Unknown obligations and prune literal
  unreachable branches in the direct callback audit.
- Adopt upstream scoped instance identities and verify dynamic confluence and static assembly from checked reference runs.
- Add typed domain callback services and shared registration and dispatch projectors. Separate the
  callback registry algebra from component scheduling.
