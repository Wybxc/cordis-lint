import { Admission } from '../model/admission/validate.js'
import { serviceMetadata, type EffectService } from './definitions.js'
import { physicalService, type ServiceAccess } from './projection.js'

declare const realmIdentity: unique symbol
export interface Realm {
  readonly [realmIdentity]: true
}

export interface RealmImport {
  readonly service: EffectService
  readonly from: Realm
  readonly allow?: readonly ServiceAccess[]
}

export interface RealmOptions {
  readonly imports?: readonly RealmImport[]
}

export interface Lane {
  readonly realm: Realm
  readonly service: EffectService
}

interface ImportedLane {
  readonly from: Realm
  readonly declaredAllow?: ReadonlySet<ServiceAccess>
  readonly lane: Lane
  readonly allow?: ReadonlySet<ServiceAccess>
}

interface RealmMetadata {
  readonly name: string
  readonly imports: ReadonlyMap<EffectService, ImportedLane>
  readonly owned: WeakMap<EffectService, Lane>
}

const realms = new WeakMap<Realm, RealmMetadata>()

export function realmMetadata(realm: Realm): RealmMetadata {
  const result = realms.get(realm)
  if (!result) throw new TypeError('Expected a Realm created by cordis-safe.')
  return result
}

export function assertRealm(realm: Realm): void {
  realmMetadata(realm)
}

export function peekOwnLane(realm: Realm, service: EffectService): Lane | undefined {
  return realms.get(realm)?.owned.get(service)
}

export function ownLane(realm: Realm, service: EffectService): Lane {
  const { owned } = realmMetadata(realm)
  let lane = owned.get(service)
  if (!lane) {
    serviceMetadata(service)
    lane = Object.freeze({ realm, service })
    owned.set(service, lane)
  }
  return lane
}

export function defineRealm(name: string, options: RealmOptions = {}): Realm {
  if (typeof name !== 'string' || !name.trim()) throw new TypeError('Expected a realm name.')
  const admission = new Admission()
  const optionsRecord = admission.record(options, [], ['imports'])
  const rows =
    optionsRecord?.imports === undefined ? [] : admission.array(optionsRecord.imports, ['imports'])
  const imports = new Map<EffectService, ImportedLane>()
  for (const [index, raw] of (rows ?? []).entries()) {
    const row = admission.record(raw, ['imports', index], ['service', 'from', 'allow'])
    if (!row) continue
    const service = row.service as EffectService
    const source = row.from as Realm
    const { name: serviceName } = serviceMetadata(service)
    const prior = realmMetadata(source).imports.get(service)
    if (imports.has(service)) throw new TypeError(`Realm ${name} imports ${serviceName} twice.`)
    let declaredAllow: ReadonlySet<ServiceAccess> | undefined
    if (row.allow !== undefined) {
      const entries = admission.array(row.allow, ['imports', index, 'allow']) ?? []
      const narrowed = new Set<ServiceAccess>()
      for (const entry of entries) {
        const reference = entry as ServiceAccess
        if (physicalService(reference) !== service || (prior?.allow && !prior.allow.has(reference))) {
          throw new TypeError(`Realm ${name} cannot widen its imported ${serviceName} authority.`)
        }
        if (narrowed.has(reference)) throw new TypeError(`Duplicate ${serviceName} import authority.`)
        narrowed.add(reference)
      }
      declaredAllow = narrowed
    }
    imports.set(service, {
      from: source,
      lane: prior?.lane ?? ownLane(source, service),
      declaredAllow,
      allow: declaredAllow ?? prior?.allow,
    })
  }
  const problem = admission.diagnostics[0]
  if (problem) throw new TypeError(problem.message)
  const realm = Object.freeze(Object.create(null)) as Realm
  realms.set(realm, { name, imports, owned: new WeakMap() })
  return realm
}

export const defaultRealm = defineRealm('default')

/** Canonical lookup for declarations whose exact grants were checked on admission. */
export function dependencyLane(realm: Realm, service: EffectService): Lane {
  return realmMetadata(realm).imports.get(service)?.lane ?? ownLane(realm, service)
}

export function resolveLane(realm: Realm, reference: ServiceAccess): Lane {
  const environment = realmMetadata(realm)
  const service = physicalService(reference)
  const imported = environment.imports.get(service)
  if (!imported) return ownLane(realm, service)
  if (imported.allow && !imported.allow.has(reference)) {
    throw new TypeError(`Realm ${environment.name} does not grant this service access.`)
  }
  return imported.lane
}

export function exportLane(realm: Realm, service: EffectService): Lane {
  const environment = realmMetadata(realm)
  if (environment.imports.has(service)) {
    throw new TypeError(`Realm ${environment.name} cannot export an imported service.`)
  }
  return ownLane(realm, service)
}
