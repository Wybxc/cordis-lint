# Guarantee boundaries

The closed plan language can express declarations, priority contributions, required and optional
dependencies, children, finite event families, explicit failure and queued replacement.
The strict analyzer establishes admission of these declarations. Arbitrary program calls,
imperative side effects, exceptions from host code and asynchronous acquire or release
protocols require independent evidence.

The proof and test layers use different observations. Service results erase operation tokens.
Audit traces can distinguish those tokens and observe intermediate states. Confluence
requires the applicable orchestration and failure conditions from the
[guarantee matrix](theorem-mapping.md).

The TypeScript implementation has bounded transition conformance evidence. A general machine
proof requires refinement of every runtime transition. Error and extension proofs apply to
their stated models and conditions.
