import { defineComponent } from 'cordis-safe'
import { configured, joined, proceed } from './api.ts'
import { File, fileDriver, RawFiles, value, Warehouse } from './domain.ts'

export const DirectOnce = defineComponent(
  { name: 'paths/direct-once', requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).forward({ key: 'screen', priority: 10 }, (directOnceInput, next) => {
      return next()
    })
  },
)

export const DirectRepeat = defineComponent(
  { name: 'paths/direct-repeat', requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).forward({ key: 'screen', priority: 10 }, (directRepeatInput, next) => {
      void next()
      return next()
    })
  },
)

export const ImportedOnce = defineComponent(
  { name: 'paths/imported-once', requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).forward({ key: 'screen', priority: 10 }, (importedOnceInput, next) => {
      const go = proceed
      return go(() => next())
    })
  },
)

export const ImportedRepeat = defineComponent(
  { name: 'paths/imported-repeat', requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).forward({ key: 'screen', priority: 10 }, (importedRepeatInput, next) => {
      const go = proceed
      void go(() => next())
      return go(() => next())
    })
  },
)

export const RecordOnce = defineComponent(
  { name: 'paths/record-once', requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).forward({ key: 'screen', priority: 10 }, (recordOnceInput, next) => {
      const envelope = { next }
      const current = envelope
      const { next: forward } = current
      return forward()
    })
  },
)

export const RecordRepeat = defineComponent(
  { name: 'paths/record-repeat', requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).forward({ key: 'screen', priority: 10 }, (recordRepeatInput, next) => {
      const envelope = { next }
      const current = envelope
      const { next: forward } = current
      void forward()
      return envelope.next()
    })
  },
)

export const ShadowOnce = defineComponent(
  { name: 'paths/shadow-once', requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).forward({ key: 'screen', priority: 10 }, (shadowOnceInput, next) => {
      const packet = { transport: { next } }
      const alias = packet
      {
        const next = () => value('preview only')
        void next()
      }
      return alias.transport.next()
    })
  },
)

export const ShadowRepeat = defineComponent(
  { name: 'paths/shadow-repeat', requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).forward({ key: 'screen', priority: 10 }, (shadowRepeatInput, next) => {
      const packet = { transport: { next } }
      const alias = packet
      {
        const { next } = alias.transport
        void next()
      }
      return alias.transport.next()
    })
  },
)

export const CopiedDecoy = defineComponent(
  { name: 'paths/copied-decoy', requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).forward({ key: 'screen', priority: 10 }, (copiedDecoyInput, next) => {
      const envelope = { next }
      const copy = { ...envelope, next: () => value('preview only') }
      void copy.next()
      return envelope.next()
    })
  },
)

export const CopiedAuthority = defineComponent(
  { name: 'paths/copied-authority', requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).forward({ key: 'screen', priority: 10 }, (copiedAuthorityInput, next) => {
      const envelope = { next }
      const preview = { next: () => value('preview only') }
      const copy = { ...preview, ...envelope }
      void copy.next()
      return envelope.next()
    })
  },
)

export const ConfigurableExport = defineComponent(
  { name: 'paths/configurable-export', requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).forward({ key: 'screen', priority: 10 }, (configurableExportInput, next) => {
      return configured.relay(next)
    })
  },
)

export const DirectFile = defineComponent(
  { name: 'paths/direct-file', resources: [File], requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).export(async (directFileState, scope) => {
      const file = await scope.acquire(File, fileDriver(directFileState))
      return await file.read()
    })
  },
)

export const ImportedFile = defineComponent(
  { name: 'paths/imported-file', resources: [File], requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).export(async (importedFileState, scope) => {
      const runImport = joined
      return runImport(async () => {
        const file = await scope.acquire(File, fileDriver(importedFileState, false))
        return await file.read()
      })
    })
  },
)

export const RecordFile = defineComponent(
  { name: 'paths/record-file', resources: [File], requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).export(async (recordFileState, scope) => {
      const owners = { service: { held: scope } }
      const forwarded = owners
      const { held: actual } = forwarded.service
      const file = await actual.acquire(File, fileDriver(recordFileState))
      return await file.read()
    })
  },
)

export const ManagedDetached = defineComponent(
  { name: 'paths/managed-detached', resources: [File], requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).export((managedDetachedState, scope) => {
      void scope.acquire(File, fileDriver(managedDetachedState, true))
      return 'queued'
    })
  },
)

export const RawJoined = defineComponent(
  { name: 'paths/raw-joined', resources: [File], requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).export(async (rawJoinedState, scope) => {
      const aliases = { decoy: RawFiles }
      const { decoy: local } = aliases
      return await local.acquire(File, rawJoinedState)
    })
  },
)

export const RawDetached = defineComponent(
  { name: 'paths/raw-detached', resources: [File], requires: [Warehouse] },
  (ctx) => {
    ctx.use(Warehouse).export((rawDetachedState, scope) => {
      const aliases = { decoy: RawFiles }
      {
        const { decoy: scope } = aliases
        rawDetachedState.detached = scope.acquire(File, rawDetachedState)
      }
      return 'queued'
    })
  },
)

export const subjects = {
  DirectOnce,
  DirectRepeat,
  ImportedOnce,
  ImportedRepeat,
  RecordOnce,
  RecordRepeat,
  ShadowOnce,
  ShadowRepeat,
  CopiedDecoy,
  CopiedAuthority,
  ConfigurableExport,
  DirectFile,
  ImportedFile,
  RecordFile,
  ManagedDetached,
  RawJoined,
  RawDetached,
}
