export const relay = <Result>(body: () => Result): Result => body()
export const keep = <Result>(body: () => Result): Result => relay(body)

// This ordinary exported value is intentionally mutable. Hosts choose either
// a one-call or a two-call policy for the same authored integration.
export const configured = { relay }
