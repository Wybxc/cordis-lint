# Draining a Whale widget request on DSH

This comparison runs `dsh-whale-widget@0.4.2` on two temporary DSH
`0.2.2-rc.5` profiles. The native profile installs the published plugin. The
managed profile uses the published `/dsh-whale/widget.js` handler and the
published desktop index listener, with their lifetimes managed by Cordis Safe.
The native HTTP listener stays open during replacement of the managed core.
The managed outer component also owns Whale's DNS result order.

## Run the comparison

Use Node 24 or later. The launcher isolates the home directory and credentials
and restricts networking to loopback. On macOS it uses `sandbox-exec`. On Linux
it requires permission to create user and network namespaces, plus `unshare`
and `ip`.

From the repository root, prepare the workspace and the two separately locked
fixture installations. The DSH host comes from the Free Search fixture.

```sh
git submodule update --init formal/cordis-rocq
pnpm install --frozen-lockfile
pnpm --filter cordis-safe build
npm --prefix examples/dsh-free-search-settings/fixture ci --ignore-scripts --legacy-peer-deps
npm --prefix examples/dsh-whale-widget/fixture ci --ignore-scripts
npm --prefix examples/dsh-whale-widget/fixture test
```

After the package caches and submodule are present, the setup can use
`pnpm install --offline --frozen-lockfile` and `npm ci --offline`.

## What the fixture observes

1. An authenticated native DSH request obtains the original widget script and
   the original desktop index row.
2. In the managed profile the first request reaches its admitted callback.
   A test barrier pauses it immediately before calling the published handler.
3. Retirement closes new admissions to the old core. A fresh HTTP request gets
   404 while the route has no active owner. The old core's release has yet to run.
4. A replacement core serves the same script bytes. The first request then resumes
   and returns those same bytes before the old core releases.
5. The original desktop index row is present throughout core replacement. Its
   owner removes it when the outer component retires.
6. In the native profile, loading Whale changes Node's DNS result order from
   `verbatim` to `ipv4first`. The setting survives plugin disposal. The
   managed profile acquires the same setting as an owned layer, keeps it during
   core replacement, and restores `verbatim` when the outer component retires.

The fixture prints the script length and hash, the observed handler and release
order, and both profiles' final DNS settings. It covers one route, the desktop
index row, and Node's DNS setting. The test uses temporary local credentials
and invokes no account or search endpoint.

The published script and handler are loaded from the locked npm artifact, and the
fixture checks the SHA-256 of its entry module, served widget asset, and upstream
recorder sources.
The fixture resets the DNS setting between profiles. The root and core recorders
reuse the already loaded published module, so its load-time setter runs once,
during the native comparison. They recreate their own published closures using
the pinned upstream API. The fixture supplies the expected registration shapes
and runs the original cleanup callback for each installed core.
The fixture wraps the handler only to add the barrier and record its completion.
The managed profile supplies the pinned DSH credentials and connection services
to the adapter. The host is responsible for their behavior.
[Dependency lock](fixture/package-lock.json) ·
[Upstream Whale adapter](https://github.com/alpha-beta-eta/cordis-rocq/tree/c7c69077f40021ad19ded9449a8c3f5f65ca11f7/edsl/dsh/whale) ·
[Comparison source](fixture/held-widget.mjs)

## Check the recorded retirement

Install the [verification toolchain](../../verification/README.md) and prepare both
fixture installations above.

```sh
CORDIS_VERIFY_WHALE=1 pnpm verify
```

The checker replays the real admission, acknowledgment, and cleanup queue receipts
through strict completion. A second replay inserts a cleanup enqueue just after
the old core closes, while its admitted request still holds it. The checker rejects
that enqueue and accepts the original suffix. The HTTP comparison supplies the
widget bytes and the observed host cleanup outcome.
