# Static analysis

A runtime can reject an operation whose capability has expired. A source checker can show which return or assignment tries to carry that capability beyond its lifetime. Similarly, a managed API can enforce declared ownership while a checker points to a directly recognized host effect that never entered the managed API.

Cordis Lint associates findings with individual obligations and locations.

| Verdict  | Meaning                                                                   |
| -------- | ------------------------------------------------------------------------- |
| Verified | The analyzer established the stated obligation in its supported fragment. |
| Refused  | It found evidence of a violation.                                         |
| Unknown  | It lacks the evidence needed for the obligation.                          |

The analysis follows recognized package identities and reference provenance. Text that merely resembles a Cordis API call provides weak evidence. It examines activation synchrony, declared access, managed effects, ownership and escapes within the supported paths. Inferred results can include verified bounds on a finite structural fragment. A report on a real application can contain a mixture of all three verdicts. [Configure Cordis Lint](../how-to/configure-lint.md) · [Analyzer architecture](../architecture/analyzer.md)

Type checking, runtime admission, static evidence and Rocq replay answer related questions. TypeScript constrains the shape of code and capability APIs. Runtime admission validates actual identities and operations. Static analysis describes what it can establish about the source. Replay checks an actual trace against the reference model for the recorded operations.

Use strict mode when the workflow requires evidence for every reported obligation. Resource drivers, dependencies without available implementations, and application-specific I/O often require tests or contracts outside the supported source fragment. [CLI reference](../reference/cli.md)
