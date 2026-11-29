export const directCases = [
  {
    id: 'const-destructuring',
    body: "const facade = ctx.use(Slots); const { run } = facade; run('x', () => 'ok')",
  },
  {
    id: 'let-assignment',
    body: "let key = 'wrong'; key = 'x'; ctx.use(Slots).run(key, () => 'ok')",
  },
  {
    id: 'service-component-alias',
    before:
      "const Alias = Slots; const Child = defineComponent({ name: 'child' }, () => {}); const ChildAlias = Child",
    declaration: 'requires: [Alias], children: [ChildAlias]',
    body: "ctx.spawn(ChildAlias, undefined); ctx.use(Alias).run('x', () => 'ok')",
  },
  {
    id: 'if-return',
    parameters: 'ctx, input: boolean',
    config: true,
    body: "if (input) { ctx.use(Slots).run('x', () => 'yes'); return }; ctx.use(Slots).run('x', () => 'no')",
  },
  {
    id: 'switch',
    body: "const key = 'x' as string; switch (key) { case 'x': ctx.use(Slots).run(key, () => 'ok'); break }",
  },
  {
    id: 'for-of',
    body: "for (const key of ['x']) ctx.use(Slots).run(key, () => 'ok')",
  },
  {
    id: 'try-finally',
    body: "try { ctx.use(Slots).run('x', () => 'ok') } finally { void 0 }",
  },
  {
    id: 'throw',
    body: "throw new Error('failed activation')",
  },
  {
    id: 'local-arrow-generic',
    body: "const forward = <T>(value: T) => value; const run = forward(ctx.use(Slots).run); run('x', () => 'ok')",
  },
  {
    id: 'local-function',
    body: "function register() { ctx.use(Slots).run('x', () => 'ok') }; register()",
  },
  {
    id: 'recursive-function',
    body: "function key(n: number): string { if (n === 0) return 'x'; return key(n - 1) }; ctx.use(Slots).run(key(1), () => 'ok')",
  },
  {
    id: 'array-callbacks',
    body: "['x', 'y'].filter(key => key === 'x').map(key => ctx.use(Slots).run(key, () => 'ok'))",
  },
  {
    id: 'source-reexport',
    imports: "import { identity } from './barrel.ts'",
    files: {
      'barrel.ts': "export { identity } from './helper.ts'",
      'helper.ts': 'export const identity = <T>(value: T): T => value',
    },
    body: "const run = identity(ctx.use(Slots).run); run('x', () => 'ok')",
  },
  {
    id: 'visible-js',
    imports: "import { identity } from './visible.mjs'",
    allowJs: true,
    files: {
      'visible.mjs':
        '/** @template T @param {T} value @returns {T} */\nexport const identity = value => value',
    },
    body: "const run = identity(ctx.use(Slots).run); run('x', () => 'ok')",
  },
  {
    id: 'declared-external',
    imports: "import { identity } from './external.mjs'",
    files: {
      'external.mjs': 'export const identity = value => value',
      'external.d.mts': 'export declare function identity<T>(value: T): T',
    },
    body: "const run = identity(ctx.use(Slots).run); run('x', () => 'ok')",
  },
  {
    id: 'property-spread-write',
    body: "const data = { ...{ key: '' } }; const field = 'key'; data[field] = 'x'; ctx.use(Slots).run(data[field], () => 'ok')",
  },
  {
    id: 'class-inheritance',
    body: "class Base { readonly value: string; constructor(value: string) { this.value = value } }; class Key extends Base { key() { return this.value } }; ctx.use(Slots).run(new Key('x').key(), () => 'ok')",
  },
  {
    id: 'async-business',
    imports: "import { readFile } from 'node:fs/promises'",
    body: "ctx.use(Slots).run('x', async () => { const texts = await Promise.all([readFile(new URL('./case.ts', import.meta.url), 'utf8'), Promise.resolve('ok')]); return texts[0].length ? texts[1] : '' })",
  },
  {
    id: 'opaque-dynamic-callee',
    parameters: 'ctx, choose: (key: string) => string',
    config: '(key: string) => key',
    body: "ctx.use(Slots).run(choose('x'), () => 'ok')",
  },
  {
    id: 'genuine-assertions',
    body: "const genuine = ctx.use(Slots).run; const erased: any = genuine; const run = erased as typeof genuine; run!('x', () => 'ok')",
  },
  {
    id: 'forged-type',
    body: "const fake = (() => {}) as unknown as typeof ctx.use; fake(Slots).run('x', () => 'bad')",
  },
  {
    id: 'scope-retained',
    before:
      "let retained: unknown; export const extra = () => { try { (retained as { use(service: typeof Slots): unknown }).use(Slots); return 'allowed' } catch (error) { return error instanceof TypeError ? 'revoked' : 'other failure' } }",
    body: "ctx.use(Slots).run('x', (_, scope) => { retained = scope; return 'ok' })",
  },
  {
    id: 'ambient-listener',
    before:
      "const listener = () => {}; export const extra = () => { const n = process.listeners('beforeExit').filter(entry => entry === listener).length; process.off('beforeExit', listener); return n }",
    body: "process.on('beforeExit', listener); ctx.use(Slots).run('x', () => 'ok')",
  },
  {
    id: 'owned-listener',
    before:
      "const listener = () => {}; export const extra = () => process.listeners('beforeExit').filter(entry => entry === listener).length",
    body: "ctx.acquire({ acquire() { process.on('beforeExit', listener); return listener }, release(fn) { process.off('beforeExit', fn) } }); ctx.use(Slots).run('x', () => 'ok')",
  },
  {
    id: 'typescript-error',
    body: "const text: string = 1; ctx.use(Slots).run('x', () => 'ok')",
  },
  {
    id: 'async-activation',
    modifier: 'async ',
    body: "ctx.use(Slots).run('x', () => 'bad')",
  },
]
