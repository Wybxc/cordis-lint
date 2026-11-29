import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { observe, specimens } from "./programs.ts";
const source = readFileSync(new URL("programs.ts", import.meta.url));
const manifest = readFileSync(new URL("manifest.json", import.meta.url));
const digest = (bytes) => createHash("sha256").update(bytes).digest("hex");
const { cases } = JSON.parse(manifest);
const findings = [];
assert.deepEqual(
  cases.map(({ id }) => id),
  Object.keys(specimens),
);
for (const c of cases) {
  assert.equal(source.toString().split(c.anchor.text).length, 2, c.id);
  const { admitting, incomplete, outcome, entries, trace } = await observe(
    c.id,
  );
  assert.equal(admitting, "entered", c.id);
  assert.ok(incomplete, c.id);
  assert.deepEqual(entries, ["batch-41"], c.id);
  const [selected] = trace.filter((e) => e.kind === "select");
  const [enter] = trace.filter(
    (e) => e.kind === "ordered-enter" && e.index === 0,
  );
  const [call] = trace.filter(
    (e) => e.kind === "call" && e.call === enter.call,
  );
  const [owned] = trace.filter(
    (e) => e.kind === "own" && e.token === call.registration,
  );
  assert.equal(call.registration, selected.registrations[0], c.id);
  assert.equal(owned.orderKey, "assemble", c.id);
  const [tail] = trace.filter(
    (e) => e.kind === "ordered-enter" && e.index === 1,
  );
  const [ack] = trace.filter((e) => e.kind === "ack" && e.call === enter.call);
  const [tailAck] = trace.filter(
    (e) => e.kind === "ack" && e.call === tail.call,
  );
  assert.ok(
    trace.indexOf(enter) < trace.indexOf(tail) &&
      trace.indexOf(tailAck) < trace.indexOf(ack),
    c.id,
  );
  const attempts = trace.filter(
    (e) => e.kind === "ordered-next" || e.kind === "ordered-next-refused",
  );
  const [started, refused] = attempts;
  assert.equal(started.kind, "ordered-next", c.id);
  assert.equal(started.call, enter.call, c.id);
  if (c.expected === "repeat") {
    assert.equal(c.truth, "violates", c.id);
    assert.equal(attempts.length, 2, c.id);
    assert.deepEqual(
      refused,
      { ...started, kind: "ordered-next-refused" },
      c.id,
    );
    assert.ok(
      trace.indexOf(started) < trace.indexOf(refused) &&
        trace.indexOf(refused) < trace.indexOf(ack),
      c.id,
    );
    assert.ok(outcome.failure instanceof TypeError, c.id);
    assert.match(outcome.failure.message, /already been used/, c.id);
  } else {
    assert.equal(c.truth, "satisfies", c.id);
    assert.equal(attempts.length, 1, c.id);
    assert.deepEqual(
      outcome.response,
      { kind: "value", value: "delivered:batch-41" },
      c.id,
    );
  }
  findings.push({
    id: c.id,
    truth: c.truth,
    registration: owned.token,
    generation: owned.generation,
    attempts,
  });
}
process.stdout.write(
  JSON.stringify(
    {
      node: process.version,
      manifestDigest: digest(manifest),
      sourceDigest: digest(source),
      findings,
    },
    null,
    2,
  ) + "\n",
);
