import {
  createLifecycleRuntime,
  defineComponent,
  defineService,
  executable,
  orderedContinuations,
  type Continuation,
} from "cordis-safe";
type Step = Continuation<string, string>;
const Reports = defineService("warehouse report", {
  deliver: executable<[], string, string>(orderedContinuations()),
});
const Warehouse = defineComponent(
  { name: "warehouse", exports: [Reports] },
  (ctx) => {
    ctx.provide(Reports);
  },
);
type Gate = {
  readonly enter: (value: string) => void;
  readonly released: Promise<void>;
};
const Sink = defineComponent(
  { name: "report sink", requires: [Reports] },
  (ctx, gate: Gate) => {
    ctx.use(Reports).deliver({ key: "sink" }, async (source) => {
      gate.enter(source);
      await gate.released;
      return { kind: "value", value: `delivered:${source}` };
    });
  },
);

export const AliasOnly = defineComponent(
  { name: "AliasOnly", requires: [Reports] },
  (ctx) => {
    ctx
      .use(Reports)
      .deliver({ key: "assemble", priority: 10 }, (aliasOnlyInput, next) => {
        const create = (candidate: Step) => {
          const forward = () => candidate();
          return forward;
        };
        const alias = create;
        const request = alias(next);
        return request();
      });
  },
);

export const AliasRepeated = defineComponent(
  { name: "AliasRepeated", requires: [Reports] },
  (ctx) => {
    ctx
      .use(Reports)
      .deliver(
        { key: "assemble", priority: 10 },
        (aliasRepeatedInput, next) => {
          const create = (candidate: Step) => {
            const forward = () => candidate();
            return forward;
          };
          const alias = create;
          const request = alias(next);
          void request();
          return request();
        },
      );
  },
);

export const DifferentCapture = defineComponent(
  { name: "DifferentCapture", requires: [Reports] },
  (ctx) => {
    ctx
      .use(Reports)
      .deliver(
        { key: "assemble", priority: 10 },
        (differentCaptureInput, next) => {
          const wrap = (run: Step) => () => run();
          const build = (run: Step) => wrap(run);
          const logOnly: Step = async () => ({
            kind: "value",
            value: "skipped",
          });
          const saved = build(logOnly);
          const current = build(next);
          void saved();
          return current();
        },
      );
  },
);

export const SameCapture = defineComponent(
  { name: "SameCapture", requires: [Reports] },
  (ctx) => {
    ctx
      .use(Reports)
      .deliver({ key: "assemble", priority: 10 }, (sameCaptureInput, next) => {
        const wrap = (run: Step) => () => run();
        const build = (run: Step) => wrap(run);
        const saved = build(next);
        const current = build(next);
        void saved();
        return current();
      });
  },
);

export const ClosedRecord = defineComponent(
  { name: "ClosedRecord", requires: [Reports] },
  (ctx) => {
    ctx
      .use(Reports)
      .deliver({ key: "assemble", priority: 10 }, (closedRecordInput, next) => {
        const returnHandler = (run: Step) => {
          const box = { reply: () => run() };
          const { reply } = box;
          return reply;
        };
        const callback = returnHandler(next);
        return callback();
      });
  },
);

export const DuplicateRecord = defineComponent(
  { name: "DuplicateRecord", requires: [Reports] },
  (ctx) => {
    ctx
      .use(Reports)
      .deliver(
        { key: "assemble", priority: 10 },
        (duplicateRecordInput, next) => {
          const returnHandler = (run: Step) => {
            const box = { reply: () => run() };
            const { reply } = box;
            return reply;
          };
          const callback = returnHandler(next);
          const use = callback;
          void callback();
          return use();
        },
      );
  },
);

export const FinallyAgain = defineComponent(
  { name: "FinallyAgain", requires: [Reports] },
  (ctx) => {
    ctx
      .use(Reports)
      .deliver({ key: "assemble", priority: 10 }, (finallyAgainInput, next) => {
        const saved = (
          (step: Step) => () =>
            step()
        )(next);
        try {
          return saved();
        } finally {
          void saved();
        }
      });
  },
);

export const BranchShortCircuit = defineComponent(
  { name: "BranchShortCircuit", requires: [Reports] },
  (ctx) => {
    ctx
      .use(Reports)
      .deliver(
        { key: "assemble", priority: 10 },
        (branchShortCircuitInput, next) => {
          const prepare = (run: Step) => {
            const okay = branchShortCircuitInput === "batch-41";
            const held = () => {
              if (okay) return run();
              return { kind: "value" as const, value: "batch skipped" };
            };
            return held;
          };
          const report = prepare(next);
          return report();
        },
      );
  },
);

export const AwaitAgain = defineComponent(
  { name: "AwaitAgain", requires: [Reports] },
  (ctx) => {
    ctx
      .use(Reports)
      .deliver(
        { key: "assemble", priority: 10 },
        async (awaitAgainInput, next) => {
          const callback = (
            (run: Step) => () =>
              run()
          )(next);
          await callback();
          return callback();
        },
      );
  },
);

export const DiscardAlias = defineComponent(
  { name: "DiscardAlias", requires: [Reports] },
  (ctx) => {
    ctx
      .use(Reports)
      .deliver({ key: "assemble", priority: 10 }, (discardAliasInput, next) => {
        const make = (run: Step) => () => run();
        const discarded = make(next);
        const delivered = make(next);
        void discarded;
        return delivered();
      });
  },
);

export const specimens = {
  AliasOnly,
  AliasRepeated,
  DifferentCapture,
  SameCapture,
  ClosedRecord,
  DuplicateRecord,
  FinallyAgain,
  BranchShortCircuit,
  AwaitAgain,
  DiscardAlias,
};
export async function observe(name: keyof typeof specimens) {
  const subject = specimens[name];
  const entries: string[] = [];
  const entered = Promise.withResolvers<void>();
  const released = Promise.withResolvers<void>();
  const runtime = createLifecycleRuntime({
    roots: [Warehouse, Sink, subject],
    traceLifecycle: true,
  });
  const handles = [
    runtime.install(Warehouse, undefined),
    runtime.install(Sink, {
      enter(source) {
        entries.push(source);
        entered.resolve();
      },
      released: released.promise,
    }),
    runtime.install(subject, undefined),
  ];
  let finished = false;
  await runtime.settle();
  const result = runtime
    .bind(Reports)
    .deliver("batch-41")
    .then(
      (response) => {
        finished = true;
        return { response };
      },
      (failure: unknown) => {
        finished = true;
        return { failure };
      },
    );
  try {
    const admitting = await Promise.race([
      entered.promise.then(() => "entered"),
      result.then(() => "finished"),
    ]);
    const incomplete = !finished;
    released.resolve();
    return {
      admitting,
      incomplete,
      outcome: await result,
      entries,
      trace: runtime.takeLifecycleTrace(),
    };
  } finally {
    released.resolve();
    for (const handle of handles.reverse()) await runtime.dispose(handle);
  }
}
