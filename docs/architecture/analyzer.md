# Analyzer

The TypeScript frontend authenticates imported plan constructors against the built `cordis-safe` package. It lowers supported literal declarations to immutable data and invokes the same
checker used by the runtime. Source ranges are retained for diagnostics.

The public report includes typed obligations, evidence, and coverage. A verified admission
is a result about the model checker. A candidate plan outside the closed declaration grammar produces a refusal. Source with
no analyzable plan receives an unknown result. The report assesses declarations and leaves
host callbacks to their own contracts. ESLint and the CLI adapt those results.

The direct-effects analyzer authenticates protocol descriptors and phase-specific facades against
the installed package. Immutable aliases and inspectable helper parameters and returns preserve
known service provenance. Each recognized activation registration counts toward the effect
bound. Handler analysis checks known ambient operations and authority escaping its original
phase. The evidence distinguishes the following cases.

| Input                                                                                                    | Evidence                                                                                  |
| -------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------- |
| Closed descriptor table, default finite tuple keys, inspectable handlers and closed JSON contributions   | Verified phase, lifetime and effect bounds when the supported fragment covers every path. |
| Known closed capability used by a deferred handler or a known unmanaged host effect                      | Refused with a source witness.                                                            |
| Opaque service choice, dynamic projection, explicit protocol extension or unresolved invocation behavior | Unknown when the separate evidence for that operation is unavailable.                     |

Startup analysis recognizes reservations through `start` and `provideAsync`. It counts
each inspectable reservation as an activation effect and tracks activation authority
captured in acquire, projection, and release callbacks. An activation can pass a named local
function directly as `release` when its lexical uses resolve to calls and the driver property.
A reassigned or unresolved binding leaves the operation outside the verified fragment. Driver
termination and external effects retain separate Unknown obligations.

Dynamic keys can share a business position. The runtime resolves that position using the declared
key semantics and reports a tie as a conflict. The analyzer certifies only the obligations it can
establish for the actual source.

The native migration audit shares the TypeScript Program and reporter. It authenticates
resolved Cordis and Node declarations, then locates supported startup operations with
source ranges. It emits review findings and an unknown native-lifecycle obligation.
The ESLint rule projects findings to source warnings.

A resolved `ComponentAuthoring.defineComponent` call creates an elaboration obligation.
The frontend recognizes specific direct ambient effects in the callback and leaves other
elaboration results unknown. The TypeScript frontend reads the source without executing it.

The compile command interprets the selected export through an isolated TypeScript declaration
graph. Its construction imports are authenticated against the installed model. Approved
built-ins delegate to the same service, capability and plan construction code as the
runtime API. The interpreter ties writes to the current invocation and bounds computation.
The emitted artifact is the ordinary admitted lifecycle IR.
