# Elaborate component functions to lifecycle programs

This decision records elaboration for the reference profile. Applications use the
direct-execution architecture. [Lifecycle effect system](../architecture/lifecycle-effects.md)

A component function computes a description of effects from configuration and a dependency
view. TypeScript supplies variables, local mutation, functions, branches and iteration.
The result is an ordered lifecycle program whose interpretation belongs to the runtime.

A capability is a construction interface for a declared service. Its domain methods
record service contributions through the existing contribution algebra. The component can
test presence of an optional dependency and access its capability in the corresponding
branch. Capabilities carry no managed service state or live host objects. Resource operations
name a driver and carry immutable input data. The driver acquires and releases the host
resource during a lifecycle transition.

```mermaid
flowchart TD
  component["TypeScript component function"] --> elaboration["Effect elaboration"]
  capabilities["Declared domain capabilities"] --> elaboration
  input["Configuration and dependency presence"] --> elaboration
  elaboration --> ir["Lifecycle IR"]
  ir --> admission["Shared admission checker"]
  admission --> runtime["Lifecycle runtime"]
  runtime --> drivers["Host resource drivers"]
```

For a fixed configuration, elaboration specializes optional presence sets before admission.
The ordinary IR and its variants then enter the existing check for declared access,
bounds, rank and complete provisioning. Changes to a dependency view drain the old episode
before the runtime interprets the new one. Effect call order determines the rollback stack
inside an episode. No cross-episode state is attached to call positions.

## Evidence at the elaboration boundary

The generated plan and the source function have separate obligations. Admission proves a
fact about the generated finite program. It does not by itself prove that the source
function terminates, consults only its inputs, or refrains from host effects.

Trusted elaboration runs application-owned callbacks and service operation adapters
at an explicit host boundary. The callback receives copied configuration and a scoped
recorder. Instruction and optional-presence budgets constrain the output of elaboration.
The host remains responsible for termination and ambient effects in this mode.

The bounded compiler supplies a checked execution model for the selected declaration graph. Its admissible
operations include local mutation, deterministic expressions, and loops whose
iteration range is proven finite. A helper call requires a checked implementation or
a matched trusted operation summary. The report names the source graph, fixed input and elaboration semantics it covers. Ordinary source analysis must produce an unknown
elaboration obligation when evidence is incomplete. An unknown obligation fails strict
certification. A verified IR can still be inspected and replayed independently.

The Rocq reference interprets the admitted lifecycle program. The correspondence between
a TypeScript component and that program needs its own semantic evidence. Host driver
cleanup has a separate contract and runtime outcome, including release failure.
