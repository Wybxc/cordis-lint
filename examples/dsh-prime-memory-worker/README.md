# Manage a Prime Memory Worker

Prime Memory runs SQLite reads and metadata writes in a Worker so that background
memory jobs can leave the host event loop responsive. In the audited release, the
plugin starts that Worker and awaits several other initializers before enrolling
its disposer. The first of those initializers loads the room registry.

This comparison uses `dsh-prime-memory@0.26.72`, its published Worker protocol,
and real SQLite files. The fixture checks the installed source hashes before
importing the backend, Worker, database, or room registry. The native run
executes the backend and the next published startup initializer in their original
order. An isolated directory replacement makes the initializer fail with
`EEXIST`. The native Worker is still running when that failure escapes the
startup slice. The fixture then terminates it and confirms its exit.

The managed component prepares the same Worker and room registry in one startup
scope. Before the scope begins the room initialization, the runtime already
owns the Worker. On failure, the Worker remains unpublished. Teardown claims the
startup ticket, waits for the acquired thread's exit, and then records the ticket
as released. The fixture checks that the retired lease refuses message sends and
receives. An explicit restart starts a fresh Worker against the restored database.
The restarted backend matches the native backend's record count, read results,
and metadata write while preserving the record content.

The comparison covers the startup slice through the room registry and these
backend operations. It uses no embedding model, account credentials, or network
requests after package installation. The injected failure targets only an
isolated temporary directory. Durable updates traced by the comparison are
ordinary SQLite writes.

```sh
pnpm build
npm --prefix examples/dsh-prime-memory-worker/fixture ci --ignore-scripts --legacy-peer-deps
npm --prefix examples/dsh-prime-memory-worker/fixture test
CORDIS_VERIFY_PRIME_WORKER=1 opam exec -- pnpm verify
```

Use Node 24. The filesystem failure case runs on POSIX systems that can rename
an open database's containing directory. The [published package](https://www.npmjs.com/package/dsh-prime-memory/v/0.26.72)
provides the backend and Worker. The [managed provider](./fixture/managed-backend.ts)
and [comparison](./fixture/compare.mjs) are part of Cordis Lint.
