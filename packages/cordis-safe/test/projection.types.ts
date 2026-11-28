import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  local,
  multicast,
  operation,
  select,
  withIdentity,
} from 'cordis-safe'

const Db = defineService('database', {
  read: operation<(key: string) => string>(),
  write: operation<(key: string, value: string) => void>(),
  changed: multicast<string>(),
  lookup: callback<[key: string], number, string>(),
})
const ReadID = Symbol('read')
const AlternateID = Symbol('not declared')
const Read = withIdentity(ReadID, select(Db, { invoke: ['read', 'lookup'], activate: ['changed'] }))
const Alternate = withIdentity(
  AlternateID,
  select(Db, { invoke: ['read', 'lookup'], activate: ['changed'] }),
)
const Write = select(Db, { invoke: ['write'] })

// @ts-expect-error operational methods are never activation members
select(Db, { activate: ['read'] })
// @ts-expect-error a projection is not a protocol identity
select(Read, { invoke: ['read'] })
// @ts-expect-error a projection cannot provide a physical service
void defineComponent({ name: 'invalid', exports: [Read] }, () => {})
// @ts-expect-error a projection does not authorize owning a resource
void defineComponent({ name: 'invalid', resources: [Read] }, () => {})

void defineComponent({ name: 'client', requires: [local(Read)], optional: [Write] }, (ctx) => {
  const read = ctx.use(Read)
  // @ts-expect-error lookup dispatch is invocation-only on this facet
  read.lookup('example', (value) => String(value))
  // @ts-expect-error unselected operational member is absent
  read.write('example', 'value')
  // @ts-expect-error no full-service authority for this base
  ctx.use(Db)
  // @ts-expect-error structurally equal rights with a different nominal ref are denied
  ctx.use(Alternate)
  read.changed(async (value, scope) => {
    const invocation = scope.use(Read)
    const found: string = invocation.read(value)
    void found
    await invocation.lookup(value, 0)
    // @ts-expect-error selected method input retains its type
    await invocation.lookup(value, '0')
    // @ts-expect-error activation-only member is absent from invocation
    invocation.changed(value)
    // @ts-expect-error no access to full service through the invocation facade
    scope.use(Db)
    // @ts-expect-error no access to an unlisted equal-shape nominal projection
    scope.use(Alternate)
  })
})

const host = createLifecycleRuntime({ roots: [] }).bind(Read)
void host.lookup('key', 0)
// @ts-expect-error hosts cannot bind operational members
host.read('key')
// @ts-expect-error unselected host members are absent
host.changed('value')

function dynamicOptions(
  list: ('read' | 'write')[],
  one: 'read' | 'write',
  conditionalTuple: readonly ['read'] | readonly ['write'],
  optionalList: { readonly invoke?: readonly ['read'] },
  alternative: { readonly invoke: readonly ['read'] } | { readonly activate: readonly ['changed'] },
): void {
  // @ts-expect-error a dynamic subset cannot statically expose every member named by its element type
  select(Db, { invoke: list })
  // @ts-expect-error each tuple position must name an exact member
  select(Db, { invoke: [one] })
  // @ts-expect-error a union of tuples has no single granted member list
  select(Db, { invoke: conditionalTuple })
  // @ts-expect-error a possibly absent option cannot grant definite rights
  select(Db, optionalList)
  // @ts-expect-error an alternative set of descriptors cannot grant definite rights
  select(Db, alternative)
}
void dynamicOptions
