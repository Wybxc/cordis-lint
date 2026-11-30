import { createHash } from 'node:crypto'
import { statSync } from 'node:fs'
import ts from 'typescript'

type ResolverInput = {
  readonly path: string
  readonly fingerprint: string
} & (
  | { readonly kind: 'fileExists' | 'directoryExists' | 'getDirectories' | 'realpath' }
  | { readonly kind: 'readFile'; readonly encoding?: string }
  | {
      readonly kind: 'readDirectory'
      readonly extensions?: readonly string[]
      readonly excludes?: readonly string[]
      readonly includes?: readonly string[]
      readonly depth?: number
    }
)

export type JellyResolverInput = ResolverInput | { readonly kind: 'inconsistent' }

function fileStamp(path: string): string | null {
  const value = statSync(path, { bigint: true, throwIfNoEntry: false })
  return value
    ? [value.dev, value.ino, value.mode, value.size, value.mtimeNs, value.ctimeNs].join(':')
    : null
}

function encode(result: boolean | string | readonly string[]): string {
  return JSON.stringify(result)
}

function content(text: string | undefined): string {
  return text === undefined ? 'missing' : createHash('sha256').update(text).digest('hex')
}

function queryKey({ fingerprint: _fingerprint, ...query }: ResolverInput): string {
  return JSON.stringify(query)
}

/** Observe resolver inputs using the TypeScript system inside one isolated Jelly worker. */
export function observeJellyResolver(system: ts.System): {
  rows(): readonly JellyResolverInput[]
} {
  const inputs = new Map<string, ResolverInput>()
  let consistent = true

  function record(input: ResolverInput): void {
    const key = queryKey(input)
    const previous = inputs.get(key)
    if (previous) {
      if (previous.fingerprint !== input.fingerprint) consistent = false
    } else inputs.set(key, input)
  }

  function observePath<Result extends boolean | string | readonly string[]>(
    kind: 'fileExists' | 'directoryExists' | 'getDirectories' | 'realpath',
    read: (path: string) => Result,
  ): (path: string) => Result {
    return (path) => {
      const result = read(path)
      record({ kind, path, fingerprint: encode(result) })
      return result
    }
  }

  const readFile = system.readFile.bind(system)
  system.readFile = (path, encoding) => {
    const before = fileStamp(path)
    const text = readFile(path, encoding)
    if (fileStamp(path) !== before) consistent = false
    record({ kind: 'readFile', path, encoding, fingerprint: content(text) })
    return text
  }
  system.fileExists = observePath('fileExists', system.fileExists.bind(system))
  system.directoryExists = observePath('directoryExists', system.directoryExists.bind(system))
  system.getDirectories = observePath('getDirectories', system.getDirectories.bind(system))
  if (system.realpath) system.realpath = observePath('realpath', system.realpath.bind(system))

  const readDirectory = system.readDirectory.bind(system)
  system.readDirectory = (path, extensions, excludes, includes, depth) => {
    const query = {
      kind: 'readDirectory',
      path,
      extensions: extensions && [...extensions],
      excludes: excludes && [...excludes],
      includes: includes && [...includes],
      depth,
    } as const
    const result = readDirectory(path, extensions, excludes, includes, depth)
    record({ ...query, fingerprint: encode(result) })
    return result
  }

  return {
    rows: () => (consistent ? [...inputs.values()] : [{ kind: 'inconsistent' }]),
  }
}

/** Replay observed resolver inputs against the current disk state. A rejected observation stays stale. */
export function jellyResolverCurrent(rows: readonly JellyResolverInput[]): () => boolean {
  const inputs = structuredClone(rows)
  const authenticatedReads = new Map<ResolverInput, string | null>()
  let unchanged = true

  function matches(row: JellyResolverInput): boolean {
    if (row.kind === 'inconsistent') return false
    const { path, fingerprint } = row
    switch (row.kind) {
      case 'readFile': {
        const before = fileStamp(path)
        if (authenticatedReads.get(row) === before) return true
        if (content(ts.sys.readFile(path, row.encoding)) !== fingerprint || fileStamp(path) !== before)
          return false
        authenticatedReads.set(row, before)
        return true
      }
      case 'fileExists':
        return encode(ts.sys.fileExists(path)) === fingerprint
      case 'directoryExists':
        return encode(ts.sys.directoryExists(path)) === fingerprint
      case 'getDirectories':
        return encode(ts.sys.getDirectories(path)) === fingerprint
      case 'realpath':
        return !!ts.sys.realpath && encode(ts.sys.realpath(path)) === fingerprint
      case 'readDirectory':
        return (
          encode(ts.sys.readDirectory(path, row.extensions, row.excludes, row.includes, row.depth)) ===
          fingerprint
        )
    }
  }

  return () => {
    if (!unchanged) return false
    try {
      unchanged = inputs.every(matches)
    } catch {
      unchanged = false
    }
    return unchanged
  }
}
