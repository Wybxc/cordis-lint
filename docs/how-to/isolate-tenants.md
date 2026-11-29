# Isolate tenants with Realms

Use one Realm for each tenant when its tools, policies, and storage need
separate provider bindings. Put deliberately shared providers in another
Realm and grant specific projections through imports.

The Agent Harness gives Alpha and Beta separate tool and SQLite providers.
It shares one Model provider and grants each tenant just `ModelRead`.
[Realm construction](../../examples/agent-harness/app.ts)

```ts
const shared = defineRealm('shared model')
const modelImport = { service: Model, from: shared, allow: [ModelRead] }
const alpha = defineRealm('alpha workspace', { imports: [modelImport] })
const beta = defineRealm('beta workspace', { imports: [modelImport] })
```

1. Admit root placements as `{ realm, component }` entries in
   `createLifecycleRuntime({ roots })`. Place the Model provider in
   `shared` and a full tool and storage assembly in each tenant Realm.
2. Install and bind with the intended Realm, for example
   `runtime.install(SharedModel, infer, { realm: shared })` and
   `runtime.bind(CatalogRead, { realm: alpha })`.
3. Give each tenant its own workspace and SQLite file. If you add a late
   plugin at runtime, admit it in that tenant with
   `runtime.admit({ realm: alpha, roots: [LatePlugin] })` before installing it.

The Realm acceptance case admits and mounts a tool in Alpha, then verifies
that Beta's catalog, service generations, and session rows stay intact.
Realm routing governs Cordis services. Filesystem, process, and network access
also need boundary checks appropriate to the host.

```sh
node --test tests/integration/agent-realms.test.mjs
```

[Realm reference](../reference/realms.md)
