import { createHash } from 'node:crypto'
import { readFileSync, statSync } from 'node:fs'
import { dirname, join, resolve, sep } from 'node:path'
import ts from 'typescript'

interface Observation {
  readonly fingerprint: string
  readonly current: () => boolean
}

function stamp(path: string): string | undefined {
  const value = statSync(path, { bigint: true, throwIfNoEntry: false })
  return value && [value.dev, value.ino, value.mode, value.size, value.mtimeNs, value.ctimeNs].join(':')
}

export interface JellyProjectSnapshot {
  readonly parsed: ts.ParsedCommandLine
  readonly program: ts.Program
  readonly digest: string
  current(): boolean
}

/** Prepare one compiler snapshot and remember the filesystem facts that determined its graph. */
export function createJellyProjectSnapshot(config: string): JellyProjectSnapshot {
  const file = resolve(config)
  const cwd = ts.sys.getCurrentDirectory()
  const observations = new Map<string, Observation>()
  let sealed = false
  let unchanged = true

  function observe(key: string, result: Observation): void {
    const previous = observations.get(key)
    if (previous) {
      if (previous.fingerprint !== result.fingerprint) unchanged = false
    } else if (sealed) unchanged = false
    else observations.set(key, result)
  }

  function track<Args extends unknown[], Result>(
    name: string,
    operation: (...args: Args) => Result,
  ): (...args: Args) => Result {
    return (...args) => {
      const result = operation(...args)
      const key = JSON.stringify([name, args])
      const fingerprint = JSON.stringify(result) ?? 'undefined'
      const inputs = observations.has(key) ? args : structuredClone(args)
      observe(key, {
        fingerprint,
        current: () => (JSON.stringify(operation(...inputs)) ?? 'undefined') === fingerprint,
      })
      return result
    }
  }

  const reads = new Map<
    string,
    { readonly stamp: string | undefined; readonly text: string | undefined }
  >()
  const readFile: typeof ts.sys.readFile = (path, encoding) => {
    const key = JSON.stringify(['readFile', path, encoding])
    const previous = reads.get(key)
    const before = stamp(path)
    if (previous && previous.stamp === before) return previous.text

    const text = ts.sys.readFile(path, encoding)
    const raw = before === undefined ? undefined : readFileSync(path)
    const after = stamp(path)
    if (before !== after || (raw === undefined) !== (text === undefined)) unchanged = false
    const fingerprint =
      raw === undefined
        ? 'missing'
        : createHash('sha256')
            .update(raw)
            .update('\0')
            .update(text ?? '')
            .digest('hex')
    observe(key, { fingerprint, current: () => stamp(path) === before })
    reads.set(key, { stamp: before, text })
    return text
  }

  const hostFiles = {
    readFile,
    fileExists: track('fileExists', ts.sys.fileExists),
    directoryExists: track('directoryExists', ts.sys.directoryExists),
    getDirectories: track('getDirectories', ts.sys.getDirectories),
    readDirectory: track('readDirectory', ts.sys.readDirectory),
    realpath: track('realpath', (path: string) => ts.sys.realpath?.(path) ?? path),
  }
  const raise = (diagnostic: ts.Diagnostic): never => {
    throw new Error(ts.flattenDiagnosticMessageText(diagnostic.messageText, '\n'))
  }
  // Resolve the config as well as the paths consulted by the compiler's module resolver.
  hostFiles.realpath(file)
  const parsed = ts.getParsedCommandLineOfConfigFile(
    file,
    { noEmit: true },
    { ...ts.sys, ...hostFiles, onUnRecoverableConfigFileDiagnostic: raise },
  )
  if (!parsed) throw new Error('Could not read the TypeScript project: ' + file)
  if (parsed.errors.length) raise(parsed.errors[0])

  const host = Object.assign(ts.createCompilerHost(parsed.options), hostFiles)
  const program = ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
    host,
  })
  // TypeScript resolves some type references lazily when it first checks the program.
  ts.getPreEmitDiagnostics(program)
  // The source provenance checker reads installed declaration manifests independently of TS.
  const traversed = new Set<string>()
  for (const source of program.getSourceFiles()) {
    const path = hostFiles.realpath(source.fileName)
    if (!source.isDeclarationFile || !path.split(sep).includes('node_modules')) continue
    let directory = dirname(path)
    while (!traversed.has(directory)) {
      traversed.add(directory)
      const manifest = hostFiles.readFile(join(directory, 'package.json'))
      if (manifest !== undefined) {
        try {
          const data = JSON.parse(manifest)
          if (typeof data?.name === 'string' && typeof data?.version === 'string') break
        } catch {
          break
        }
      }
      const parent = dirname(directory)
      if (parent === directory) break
      directory = parent
    }
  }
  sealed = true

  const hash = createHash('sha256').update(JSON.stringify([ts.version, cwd, file, parsed.fileNames]))
  for (const key of [...observations.keys()].sort()) {
    hash.update(JSON.stringify([key, observations.get(key)?.fingerprint]))
  }
  return {
    parsed,
    program,
    digest: hash.digest('hex'),
    current() {
      if (ts.sys.getCurrentDirectory() !== cwd) unchanged = false
      if (!unchanged) return false
      try {
        unchanged = [...observations.values()].every((entry) => entry.current())
      } catch {
        unchanged = false
      }
      return unchanged
    },
  }
}
