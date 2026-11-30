# Compare provider rebinding

The same public route runs against the pinned `cordis-rocq` EDSL adapter on
published Cordis 4.1.0 and against the direct `cordis-safe` runtime. Both hosts
call the route after each install or retirement has settled. The response
identifies the provider that the consumer selected.

| Change                                 | Route result                                                 |
| -------------------------------------- | ------------------------------------------------------------ |
| Install the lower-priority provider    | `lower:ping`                                                 |
| Install a higher-priority provider     | `preferred:ping`                                             |
| Install a peer at the highest priority | Conflict. Both providers stay active and the consumer waits. |
| Retire the peer                        | `preferred:ping`                                             |
| Retire the higher-priority provider    | `lower:ping`                                                 |
| Retire the lower-priority provider     | Absent                                                       |
| Install a fresh provider               | `fresh:ping`                                                 |

The upstream consumer reads the provider's frozen label before registering a
route contribution. The direct consumer invokes an operation through its pinned
dependency view. The comparison uses settled route outcomes. It also checks
cached routes separately. The adapter revokes the old closure and throws when
called. The exact `cordis-safe` ingress reports `absent`. Both checks run after
the conflict resolves and again after the preferred provider retires.

The script also runs the unmodified upstream `edsl/test/keys.mjs` in the
archived tree. That suite checks the selector chain and the dependent's teardown
order. The shared route comparison covers synchronous business handlers.
In-flight calls and physical resource release require their own observations.
[Upstream pin](../../verification/rocq.lock.json) · [Host ingress fixture](../../examples/dsh-free-search-settings#native-tool-ingress)

Use Node 24 with `git` and `tar`. Install the existing Free Search fixture to
obtain the published Cordis package and its locked dependencies. The comparison
authenticates the package entry and archives the pinned EDSL source into a
temporary directory. The comparison runs offline after setup.

```sh
git submodule update --init formal/cordis-rocq
pnpm build
npm --prefix examples/dsh-free-search-settings/fixture ci --ignore-scripts --legacy-peer-deps
node evaluation/k4-provider/compare.mjs
```
