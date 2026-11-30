import { existsSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from 'node:fs'
import { dirname, join, relative, resolve } from 'node:path'
import { parseArgs } from 'node:util'
import {
  analyzeJellyEffectsProject,
  analyzePlan,
  analyzeProject,
  analyzeScopedPlan,
  compileProject,
  inspectEffectsAssembly,
  inspectJellyProject,
  type AnalysisReport,
} from '../analyzer/index.js'
import {
  definePlan,
  defineScopedPlan,
  describePlan,
  describeScopedPlan,
  type PlanDeclaration,
  type ScopedPlanDeclaration,
} from 'cordis-safe'
import {
  exitStatus,
  makeReport,
  malformedJsonCode,
  printJson,
  printReport,
  rules,
  type Format,
  type Io,
} from './output.js'

const starter: PlanDeclaration = {
  components: {
    host: {
      requires: [],
      provides: ['registry'],
      program: [{ op: 'provide', key: 'registry' }],
    },
    extension: {
      requires: ['registry'],
      provides: [],
      program: [{ op: 'put', key: 'registry', slot: 'status', value: 'ready' }],
    },
  },
}

const standardIo: Io = {
  out: (text) => {
    process.stdout.write(text)
  },
  err: (text) => {
    process.stderr.write(text)
  },
}
const version = (
  JSON.parse(readFileSync(new URL('../../package.json', import.meta.url), 'utf8')) as {
    version: string
  }
).version
const defaultPlan = 'cordis.plan.json'
const help = `Usage\n  cordis-lint check [<plan.json> ... | --project <tsconfig>] [--effects | --native | --scoped] [--strict] [--format terminal|json|sarif]\n  cordis-lint check --effects --jelly <engine> --entry <source> [--project <tsconfig>] [--base-dir <dir>] [--jelly-timeout <seconds>] [--jelly-memory <MiB>] [--jelly-opaque-package <name>] [--publications] [--reactions] [--startups] [--timers] [--middleware] [--multicast] [--workers] [--strict]\n  cordis-lint compile --project <tsconfig> --entry <source.ts> [--export <name>] [--config <settings.json>] [--output <plan.json>] [--format json|terminal]\n  cordis-lint explain [<CL code>] [--format terminal|json]\n  cordis-lint inspect [<plan.json>] [--scoped] [--format terminal|json]\n  cordis-lint inspect --effects [--lexical] --project <tsconfig> --entry <project-relative source.ts> [--export <name>] [--format terminal|json]\n  cordis-lint candidates --jelly <engine> --project <tsconfig> --entry <source> [--base-dir <dir>] [--jelly-timeout <seconds>] [--jelly-memory <MiB>] [--jelly-opaque-package <name>] [--publications] [--reactions] [--startups] [--timers] [--middleware] [--multicast] [--workers] [--strict] [--format terminal|json]\n  cordis-lint init [<new-plan.json>]\n  cordis-lint --version\n\nWithout an explicit input, check uses tsconfig.json first, then cordis.plan.json.\nRefused checks and native findings exit 1. Unknown checks exit 1 under --strict. Incomplete or refused compilation exits 1. Usage and I/O errors exit 2.\n`

class UsageError extends Error {}

const supportedFlags = {
  check: [
    'project',
    'native',
    'scoped',
    'effects',
    'strict',
    'format',
    'jelly',
    'jelly-timeout',
    'jelly-memory',
    'jelly-opaque-package',
    'entry',
    'base-dir',
    'publications',
    'reactions',
    'startups',
    'timers',
    'middleware',
    'multicast',
    'workers',
  ],
  compile: ['project', 'entry', 'export', 'config', 'output', 'format'],
  candidates: [
    'jelly',
    'jelly-timeout',
    'jelly-memory',
    'jelly-opaque-package',
    'project',
    'entry',
    'base-dir',
    'publications',
    'reactions',
    'startups',
    'timers',
    'middleware',
    'multicast',
    'workers',
    'strict',
    'format',
  ],
  explain: ['format'],
  inspect: ['format', 'scoped', 'effects', 'lexical', 'project', 'entry', 'export'],
  init: [],
} as const

type Command = keyof typeof supportedFlags

function isCommand(value: string | undefined): value is Command {
  return value !== undefined && Object.hasOwn(supportedFlags, value)
}

function formatOf(input: string | undefined, command: Command): Format {
  if (input === undefined || input === 'terminal') return 'terminal'
  if (input === 'json' || (input === 'sarif' && command === 'check')) return input
  const choices = command === 'check' ? 'terminal, json or sarif' : 'terminal or json'
  throw new UsageError(`Supported formats for ${command} are ${choices}.`)
}

function jellyLimit(input: string | undefined, option: 'jelly-timeout' | 'jelly-memory') {
  if (input === undefined) return
  const value = Number(input)
  if (!Number.isFinite(value) || value <= 0) {
    throw new UsageError('--' + option + ' requires a positive number.')
  }
  if (option === 'jelly-memory' && (!Number.isSafeInteger(value) || value < 32)) {
    throw new UsageError('--jelly-memory requires an integer of at least 32 MiB.')
  }
  return value
}

function parsePlan(file: string, scoped: boolean): { input: unknown; report: AnalysisReport } {
  const text = readFileSync(file, 'utf8').replace(/^\uFEFF/, '')
  let input: unknown
  try {
    input = JSON.parse(text)
  } catch (error) {
    return {
      input: undefined,
      report: {
        verdict: 'refused',
        plans: 0,
        diagnostics: [
          {
            code: 'CLI_JSON',
            stableCode: malformedJsonCode,
            category: 'refusal',
            path: [],
            file,
            message: error instanceof Error ? error.message : 'The JSON could not be parsed.',
          },
        ],
        obligations: [
          { kind: 'plan-admission', verdict: 'refuted', evidence: { kind: 'front-end-refusal' }, file },
        ],
        coverage: {
          sources: 0,
          declarations: 0,
          checkedDeclarations: 0,
          verified: 0,
          refuted: 1,
          unknown: 0,
        },
      },
    }
  }
  const report = scoped ? analyzeScopedPlan(input) : analyzePlan(input)
  return {
    input,
    report: {
      ...report,
      diagnostics: report.diagnostics.map((issue) => ({ ...issue, file })),
      obligations: report.obligations.map((obligation) => ({ ...obligation, file })),
    },
  }
}

interface CheckOptions {
  readonly project?: string
  readonly jelly?: string
  readonly entry?: string
  readonly baseDir?: string
  readonly timeoutSeconds?: number
  readonly memoryLimitMiB?: number
  readonly opaquePackages?: readonly string[]
  readonly publications?: boolean
  readonly reactions?: boolean
  readonly startups?: boolean
  readonly timers?: boolean
  readonly middleware?: boolean
  readonly multicast?: boolean
  readonly workers?: boolean
  readonly strict: boolean
  readonly native: boolean
  readonly effects: boolean
  readonly scoped: boolean
  readonly format: Format
}

async function check(
  paths: readonly string[],
  {
    project,
    jelly,
    entry,
    baseDir,
    timeoutSeconds,
    memoryLimitMiB,
    opaquePackages,
    publications,
    reactions,
    startups,
    timers,
    middleware,
    multicast,
    workers,
    strict,
    native,
    effects,
    scoped,
    format,
  }: CheckOptions,
  io: Io,
  cwd: string,
): Promise<number> {
  if (effects && (scoped || native))
    throw new UsageError('Choose one of --effects, --scoped or --native.')
  if (scoped && native) throw new UsageError('Choose --scoped or --native.')
  if (project !== undefined && paths.length) throw new UsageError('Choose plan paths or --project.')
  if (project === '') throw new UsageError('--project requires a tsconfig path.')
  const defaultProject =
    paths.length === 0 && existsSync(resolve(cwd, 'tsconfig.json')) ? 'tsconfig.json' : undefined
  const config = project ?? (scoped ? undefined : defaultProject)
  if (publications && jelly === undefined) {
    throw new UsageError('--publications requires a Jelly-backed direct-effects check.')
  }
  if (reactions && jelly === undefined) {
    throw new UsageError('--reactions requires a Jelly-backed direct-effects check.')
  }
  if (startups && jelly === undefined) {
    throw new UsageError('--startups requires a Jelly-backed direct-effects check.')
  }
  if (timers && jelly === undefined) {
    throw new UsageError('--timers requires a Jelly-backed direct-effects check.')
  }
  if (multicast && jelly === undefined) {
    throw new UsageError('--multicast requires a Jelly-backed direct-effects check.')
  }
  if (workers && jelly === undefined) {
    throw new UsageError('--workers requires a Jelly-backed direct-effects check.')
  }
  if (middleware && jelly === undefined) {
    throw new UsageError('--middleware requires a Jelly-backed direct-effects check.')
  }
  if (jelly === undefined && (entry !== undefined || baseDir !== undefined)) {
    throw new UsageError('--entry and --base-dir require --jelly when used with check.')
  }
  if (
    jelly === undefined &&
    (timeoutSeconds !== undefined || memoryLimitMiB !== undefined || opaquePackages !== undefined)
  ) {
    throw new UsageError('Jelly limits and opaque package options require --jelly.')
  }
  if (jelly !== undefined && (!jelly || !effects || !entry || baseDir === '' || !config)) {
    throw new UsageError('Jelly-backed checks require --effects, a TypeScript project and --entry.')
  }
  if (config !== undefined && scoped) {
    throw new UsageError(
      'Use --scoped with a JSON plan. TypeScript projects recognize defineScopedPlan directly.',
    )
  }
  let reports: AnalysisReport[]
  if (config !== undefined) {
    const file = resolve(cwd, config)
    reports = [
      jelly !== undefined && entry !== undefined
        ? await analyzeJellyEffectsProject(file, {
            engineDir: resolve(cwd, jelly),
            baseDir: resolve(cwd, baseDir ?? dirname(file)),
            entry,
            timeoutSeconds,
            memoryLimitMiB,
            opaquePackages,
            publications,
            reactions,
            startups,
            timers,
            middleware,
            multicast,
            workers,
          })
        : analyzeProject(file, { mode: effects ? 'effects' : native ? 'native' : 'plan' }),
    ]
  } else {
    if (effects) throw new UsageError('--effects requires a TypeScript project.')
    if (native) throw new UsageError('--native requires a TypeScript project.')
    const files = paths.length ? paths : existsSync(resolve(cwd, defaultPlan)) ? [defaultPlan] : []
    if (!files.length)
      throw new UsageError(
        'Pass a JSON plan path or --project <tsconfig>. You can create a plan with cordis-lint init.',
      )
    reports = files.map((path) => parsePlan(resolve(cwd, path), scoped).report)
  }
  const report = makeReport(reports, strict, cwd)
  printReport(report, format, version, io)
  return exitStatus(report)
}

interface CompileArguments {
  readonly project?: string
  readonly entry?: string
  readonly export?: string
  readonly config?: string
  readonly output?: string
}

function writeArtifact(target: string, contents: string): void {
  const staging = mkdtempSync(join(dirname(target), '.cordis-compile-'))
  try {
    const file = join(staging, 'plan.json')
    writeFileSync(file, contents, { flag: 'wx', encoding: 'utf8' })
    renameSync(file, target)
  } finally {
    rmSync(staging, { recursive: true, force: true })
  }
}

function compile(args: CompileArguments, format: Format, io: Io, cwd: string): number {
  if (!args.project || !args.entry) throw new UsageError('Compile requires --project and --entry.')
  if (args.export === '' || args.output === '' || args.config === '') {
    throw new UsageError('--export, --config and --output require nonempty arguments.')
  }
  const project = resolve(cwd, args.project)
  const entry = resolve(cwd, args.entry)
  const output = args.output === undefined ? undefined : resolve(cwd, args.output)
  const config = args.config === undefined ? undefined : resolve(cwd, args.config)
  const result = compileProject(project, { entry, exportName: args.export, config, output })
  if (result.verdict === 'admitted' && output !== undefined) {
    writeArtifact(output, JSON.stringify(result.plan, null, 2) + '\n')
  }
  if (format === 'json') {
    printJson(io, {
      ...result,
      diagnostics: result.diagnostics.map(({ file, code, stableCode, ...issue }) => ({
        ...issue,
        code: stableCode,
        rule: code,
        file: file === undefined ? undefined : relative(cwd, file),
      })),
    })
  } else if (result.verdict === 'admitted') {
    io.out(
      output === undefined
        ? 'Component elaboration admitted.\n'
        : `Wrote admitted lifecycle IR to ${relative(cwd, output)}.\n`,
    )
  } else {
    for (const issue of result.diagnostics) {
      const file = issue.file === undefined ? args.entry : relative(cwd, issue.file)
      const location = issue.line === undefined ? file : `${file}:${issue.line}:${issue.column ?? 1}`
      io.err(`${location} ${issue.stableCode} ${issue.message}\n`)
    }
    io.out(`Component elaboration ${result.verdict}.\n`)
  }
  return result.verdict === 'admitted' ? 0 : 1
}

function explain(code: string | undefined, format: Format, io: Io): number {
  const id = code?.toUpperCase()
  if (id !== undefined && !rules.has(id))
    throw new UsageError(`Unknown Cordis diagnostic code ${code}.`)
  const entries = [...rules.entries()]
    .filter(([name]) => id === undefined || name === id)
    .sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))
  if (format === 'json') {
    printJson(
      io,
      entries.map(([code, entry]) => ({ code, ...entry })),
    )
  } else {
    for (const [code, entry] of entries) io.out(`${code} ${entry.title}\n  ${entry.description}\n`)
  }
  return 0
}

function inspectEffectSource(
  project: string,
  entry: string,
  exportName: string | undefined,
  lexical: boolean,
  format: Format,
  io: Io,
  cwd: string,
): number {
  const assembly = inspectEffectsAssembly(resolve(cwd, project), { entry, exportName, lexical })
  const candidate = lexical ? assembly.lexical! : assembly
  if (format === 'json') {
    printJson(
      io,
      lexical
        ? {
            ...candidate,
            kind: 'conditional-lexical-source-assembly',
            schemaVersion: assembly.schemaVersion,
            entry: assembly.entry,
            exportName: assembly.exportName,
            realms: assembly.realms,
            programBound: assembly.programBound,
            reactionCatalog: assembly.reactionCatalog,
            rawStatus: assembly.status,
          }
        : assembly,
    )
  } else {
    const title = lexical ? 'conditional lexical source assembly' : 'conditional source assembly'
    io.out(`Cordis ${title} ${candidate.status} for ${assembly.entry} export ${assembly.exportName}.\n`)
    if (lexical) {
      if (assembly.lexical?.contexts)
        io.out(`  Ancestry contexts ${assembly.lexical.contexts.length}\n`)
    } else {
      for (const [check, verdict] of Object.entries(assembly.checks)) io.out(`  ${check} ${verdict}\n`)
    }
    if (assembly.reactionCatalog)
      io.out('  Reaction declaration catalog ' + assembly.reactionCatalog.status + '\n')
    if (assembly.programBound !== undefined)
      io.out(`Structural program bound ${assembly.programBound}\n`)
    for (const issue of candidate.issues) {
      const at = issue.at ? `${issue.at.file}:${issue.at.line}:${issue.at.column} ` : ''
      io.err(at + issue.message + '\n')
    }
  }
  return candidate.status === 'candidate' ? 0 : 1
}

function inspect(path: string, scoped: boolean, format: Format, io: Io, cwd: string): number {
  const file = resolve(cwd, path)
  const { input, report } = parsePlan(file, scoped)
  if (report.verdict !== 'admitted') {
    const result = makeReport([report], true, cwd)
    printReport(result, format, version, io)
    return exitStatus(result)
  }
  const description = scoped
    ? describeScopedPlan(defineScopedPlan(input as ScopedPlanDeclaration))
    : describePlan(definePlan(input as PlanDeclaration))
  if (format === 'json') {
    const { programBound, rankBound, ...metadata } = description
    printJson(io, {
      formatVersion: 1,
      file: relative(cwd, file),
      bounds: { program: programBound, rank: rankBound },
      ...(scoped ? { mode: 'scoped' } : {}),
      ...metadata,
    })
  } else {
    io.out(
      `${relative(cwd, file)}\nProgram bound ${description.programBound}\nRank bound ${description.rankBound}\n`,
    )
    if ('roots' in description) {
      for (const root of description.roots) io.out(`Root ${root}\n`)
      const { liveness } = description
      if (liveness.eligible) {
        io.out(`Upstream liveness rank bound ${liveness.rankBound}\n`)
      } else {
        io.out('Upstream liveness rank premise is unmet.\n')
        for (const { path, message } of liveness.diagnostics) {
          io.out(`  ${JSON.stringify(path)} ${message}\n`)
        }
      }
      const { controlConfluence } = description
      io.out(
        `Upstream control confluence ${controlConfluence.eligible ? 'eligible' : 'premises unmet'}\n`,
      )
      for (const { target, path } of controlConfluence.startupSpawnBlockers) {
        io.out(`  Startup spawn ${JSON.stringify(target)} at ${JSON.stringify(path)}\n`)
      }
      const { spawnConfluence } = description
      io.out(
        `Upstream spawn confluence declaration ${spawnConfluence.declarationEligible ? 'eligible' : 'premises unmet'}\n`,
      )
      for (const { component, rank } of description.ranks) io.out(`${component} rank ${rank}\n`)
      return 0
    }
    io.out(`No optional children ${description.noOptionalChildren ? 'yes' : 'no'}\n`)
    io.out(`No providing children ${description.noProvidingChildren ? 'yes' : 'no'}\n`)

    const failure = description.trackedFailure
    io.out(`Confluent startup with failures ${failure.eligible ? 'eligible' : 'outside the profile'}\n`)
    for (const { kind, path } of failure.blockers) {
      io.out(`  ${kind} at ${JSON.stringify(path)}\n`)
    }
    for (const { request, outcome, path } of description.preparedReads) {
      io.out(`Prepared read ${JSON.stringify(request)} ${outcome} at ${JSON.stringify(path)}\n`)
    }
    for (const { driver, path } of description.resourceAcquisitions) {
      io.out(`Host driver ${JSON.stringify(driver)} required at ${JSON.stringify(path)}\n`)
    }
    for (const { component, rank } of description.ranks) io.out(`${component} rank ${rank}\n`)
  }
  return 0
}

function init(path: string, io: Io, cwd: string): number {
  const target = resolve(cwd, path)
  try {
    writeFileSync(target, JSON.stringify(starter, null, 2) + '\n', { flag: 'wx', encoding: 'utf8' })
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'EEXIST') {
      throw new UsageError(`${relative(cwd, target)} already exists.`)
    }
    throw error
  }
  io.out(`Created ${relative(cwd, target)}.\n`)
  return 0
}

export async function main(
  argv: readonly string[],
  io: Io = standardIo,
  cwd: string = process.cwd(),
): Promise<number> {
  try {
    const { positionals, values } = parseArgs({
      args: [...argv],
      allowPositionals: true,
      options: {
        project: { type: 'string' },
        jelly: { type: 'string' },
        'jelly-timeout': { type: 'string' },
        'jelly-memory': { type: 'string' },
        'jelly-opaque-package': { type: 'string', multiple: true },
        'base-dir': { type: 'string' },
        publications: { type: 'boolean' },
        reactions: { type: 'boolean' },
        startups: { type: 'boolean' },
        timers: { type: 'boolean' },
        middleware: { type: 'boolean' },
        multicast: { type: 'boolean' },
        workers: { type: 'boolean' },
        config: { type: 'string' },
        entry: { type: 'string' },
        export: { type: 'string' },
        output: { type: 'string' },
        strict: { type: 'boolean' },
        native: { type: 'boolean' },
        effects: { type: 'boolean' },
        lexical: { type: 'boolean' },
        scoped: { type: 'boolean' },
        format: { type: 'string' },
        help: { type: 'boolean', short: 'h' },
        version: { type: 'boolean' },
      },
    })
    if (argv.length === 0 || values.help) {
      io.out(help)
      return 0
    }
    if (values.version && argv.length === 1) {
      io.out(version + '\n')
      return 0
    }
    const [command, ...inputs] = positionals
    if (!isCommand(command))
      throw new UsageError(command ? `Unknown command ${command}.` : 'Expected a command.')
    const available = new Set<string>(supportedFlags[command])
    for (const flag of Object.keys(values)) {
      if (!available.has(flag)) throw new UsageError(`--${flag} is unavailable for ${command}.`)
    }
    if (command !== 'check' && inputs.length > 1)
      throw new UsageError(`${command} accepts one argument.`)
    if (command === 'compile' && inputs.length) throw new UsageError('Compile accepts named options.')
    const format = formatOf(values.format ?? (command === 'compile' ? 'json' : undefined), command)
    const timeoutSeconds = jellyLimit(values['jelly-timeout'], 'jelly-timeout')
    const memoryLimitMiB = jellyLimit(values['jelly-memory'], 'jelly-memory')
    switch (command) {
      case 'check':
        return await check(
          inputs,
          {
            project: values.project,
            jelly: values.jelly,
            entry: values.entry,
            baseDir: values['base-dir'],
            timeoutSeconds,
            memoryLimitMiB,
            opaquePackages: values['jelly-opaque-package'],
            publications: values.publications,
            reactions: values.reactions,
            startups: values.startups,
            timers: values.timers,
            middleware: values.middleware,
            multicast: values.multicast,
            workers: values.workers,
            strict: values.strict ?? false,
            native: values.native ?? false,
            effects: values.effects ?? false,
            scoped: values.scoped ?? false,
            format,
          },
          io,
          cwd,
        )
      case 'compile':
        return compile(values, format, io, cwd)
      case 'candidates': {
        if (inputs.length || !values.jelly || !values.project || !values.entry) {
          throw new UsageError('Candidate inspection requires --jelly, --project and --entry.')
        }
        const baseDir = resolve(cwd, values['base-dir'] ?? dirname(values.project))
        const report = await inspectJellyProject(resolve(cwd, values.project), {
          engineDir: resolve(cwd, values.jelly),
          baseDir,
          entry: values.entry,
          timeoutSeconds,
          memoryLimitMiB,
          opaquePackages: values['jelly-opaque-package'],
          publications: values.publications,
          reactions: values.reactions,
          startups: values.startups,
          timers: values.timers,
          middleware: values.middleware,
          multicast: values.multicast,
          workers: values.workers,
        })
        if (format === 'json') printJson(io, report)
        else {
          io.out('Framework candidates from Jelly ' + report.engine.engine.version + '.\n')
          if (report.engine.diagnostics.incomplete) {
            const issue =
              report.engine.diagnostics.issues[0]?.message ?? 'Jelly analysis did not complete.'
            io.out('CL6023 ' + issue + '\n')
          }
          io.out('Predicted framework calls: ' + report.engine.modeledCalls.length + '.\n')
          if (report.workerPayloads?.length) {
            const verified = report.workerPayloads.filter(
              ({ verdict }) => verdict === 'verified',
            ).length
            io.out(
              'Read-only Worker entry evidence: ' +
                verified +
                '/' +
                report.workerPayloads.length +
                '.\n',
            )
          }

          io.out('Candidate entries with source refinement: ' + report.refinements.length + '.\n')
          if (report.nativeCancellation) {
            const exact = report.nativeCancellation.filter(
              ({ helperCandidate }) => helperCandidate === 'exact',
            ).length
            io.out(
              'Native cancellation paths with an exact helper candidate: ' +
                exact +
                '/' +
                report.nativeCancellation.length +
                '. Lifecycle obligations remain open.\n',
            )
          }
          io.out(
            'Unresolved sites: ' +
              (report.model.unresolved.length + report.engine.unresolved.length) +
              '.\n',
          )
          const covered = report.coverage.slots.filter(({ status }) => status === 'covered').length
          io.out(
            'Source call coverage is ' +
              report.coverage.status +
              ' (' +
              covered +
              '/' +
              report.coverage.slots.length +
              ').\n',
          )
        }
        return values.strict &&
          (report.coverage.status === 'unknown' ||
            report.workerPayloads?.some(({ verdict }) => verdict === 'unknown'))
          ? 1
          : 0
      }
      case 'explain':
        return explain(inputs[0], format, io)
      case 'inspect':
        if (values.effects) {
          if (inputs.length || values.scoped || !values.project || !values.entry) {
            throw new UsageError(
              'Effect assembly inspection requires --project and --entry without a plan or --scoped.',
            )
          }
          return inspectEffectSource(
            values.project,
            values.entry,
            values.export,
            values.lexical ?? false,
            format,
            io,
            cwd,
          )
        }
        if (values.lexical) throw new UsageError('--lexical is available with inspect --effects.')
        if (values.project || values.entry || values.export) {
          throw new UsageError(
            'Project, entry and export options are available with inspect --effects.',
          )
        }
        return inspect(inputs[0] ?? defaultPlan, values.scoped ?? false, format, io, cwd)
      case 'init':
        return init(inputs[0] ?? defaultPlan, io, cwd)
    }
  } catch (error) {
    io.err(`cordis-lint: ${error instanceof Error ? error.message : String(error)}\n`)
    return 2
  }
}
