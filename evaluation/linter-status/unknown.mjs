import assert from 'node:assert/strict'
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { isAbsolute, join, relative, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { analyzeProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import { corpus as studyCorpus, resolvedCase } from './corpus.mjs'

const root = fileURLToPath(new URL('../../', import.meta.url))
const lib = join(root, 'packages/eslint-plugin-cordis/lib/analyzer')
const hook = Symbol.for('cordis-linter-status-unknown')
const marker = "const verdict = issues.has(obligation) ? 'refuted' : verified ? 'verified' : 'unknown';"
const sources = process.argv.slice(2)
const projects = studyCorpus.filter(({ mode }) => mode === 'effects').map(resolvedCase)
const defaults = projects.filter(({ omitted }) => !omitted).map(({ project }) => project)
const scratch = mkdtempSync(join(root, '.cordis-test-linter-unknown-'))

function site({ file, line, column, endLine, endColumn, phase, check }) {
  return JSON.stringify([file, line, column, endLine, endColumn, phase, check])
}

function categorize(reason) {
  if (/has no context/i.test(reason)) return 'missing positive callback context'
  if (/cataloged registration/i.test(reason)) return 'catalog metadata and execution'
  if (/different scope|callback or helper|interprocedural|acyclic/i.test(reason))
    return 'call target, summary or callback provenance'
  if (/requires separate resource|startup|acquir|release|derivation|provider scope/i.test(reason))
    return 'resource, startup or derivation contract'
  if (/ordered|one-shot/i.test(reason)) return 'ordered invocation or continuation'
  if (/local scope|publication scope|detached/i.test(reason)) return 'scoped asynchronous work'
  if (/genuine scope facade|property|own data|objects/i.test(reason))
    return 'property, object or service value abstraction'
  if (/constant|mutable|external|configuration/i.test(reason))
    return 'constant, mutable state or configuration'
  if (/opaque service|unresolved|lacks a proven|identity/i.test(reason))
    return 'receiver or service identity'
  if (/synchronous|return convention|statement|operator|limit|bound|rest|default/i.test(reason))
    return 'control flow, return convention or bound'
  return 'additional or unexposed proof boundary'
}

function local(location) {
  const { file } = location
  return { ...location, file: isAbsolute(file) ? relative(root, file) : file }
}

// Observe internal proof selection in a private copy of the built analyzer.
// Every measured project must have exactly the same public result in both runs.
const observer = `
if (verdict === 'unknown') {
  const obstruction = phase === 'activation' ? proof.obstruction :
    callback && callbacks.get(callback)?.obstruction;
  let reason, witness = target;
  if (phase === 'activation' && obligation === 'synchronous-activation') {
    reason = activation ? 'Synchronous return convention is not established.' : 'Unresolved activation callback.';
  } else if (phase === 'activation' && !proof.complete) {
    reason = obstruction?.reason ?? 'Unresolved or unsupported activation fragment.';
    witness = obstruction?.node ?? target;
  } else if (phase === 'activation' && obligation === 'scope-lifetime' && proof.orderedHandlers.size) {
    reason = 'Deferred ordered handler scope lifetime lacks whole-body evidence.';
  } else if (phase === 'activation' && proof.startup.length && obligation !== 'bounded-effects') {
    reason = 'Managed startup driver termination and host effects require independent evidence.';
    witness = proof.startup[0].node;
  } else if (phase === 'activation' && obligation === 'scope-lifetime') {
    const deferred = [...proof.handlers.values(), ...proof.providers.values()].find(item => !item.complete);
    reason = deferred?.obstruction?.reason ?? 'Deferred callback lifetime lacks positive evidence.';
    witness = deferred?.obstruction?.node ?? target;
  } else if (phase === 'activation' && obligation === 'bounded-effects') {
    reason = 'Declared effect limit or sufficient static bound is not available.';
  } else if (phase === 'local-scope' || phase === 'publication-scope') {
    reason = phase === 'local-scope' ? 'Local scope detached work has no proof fragment.' :
      'Publication scope detached work has no proof fragment.';
  } else if (phase === 'startup-scope' || phase === 'derivation-scope') {
    reason = phase + ' termination, resource contracts and detached work require separate evidence.';
  } else if (deferredScope) {
    reason = phase === 'handler' ? 'Ordered handler body has no closed proof fragment.' :
      'Provider scope body has no closed proof fragment.';
  } else if (obstruction) {
    reason = obstruction.reason;
    witness = obstruction.node;
  } else {
    reason = 'Callback has no context in the positive proof fragment.';
  }
  globalThis[Symbol.for('cordis-linter-status-unknown')]({
    obligation: { ...range(target), check: obligation, phase },
    root: range(witness),
    reason,
  });
}`

try {
  cpSync(lib, scratch, { recursive: true })
  const file = join(scratch, 'effects-source.js')
  const content = readFileSync(file, 'utf8')
  assert.equal(
    content.split(marker).length,
    2,
    'Expected one anchored verdict site in the study baseline',
  )
  writeFileSync(file, content.replace(marker, marker + observer))
  const { analyzeProject: observe } = await import(pathToFileURL(join(scratch, 'index.js')).href)
  const corpus = []
  for (const input of sources.length ? sources : defaults) {
    const config = resolve(input)
    const notes = new Map()
    globalThis[hook] = ({ obligation, root, reason }) => {
      const key = site(obligation)
      const frames = notes.get(key) ?? []
      const frame = { root: local(root), reason }
      if (!frames.some((entry) => JSON.stringify(entry) === JSON.stringify(frame))) frames.push(frame)
      notes.set(key, frames)
    }
    const stock = analyzeProject(config, { mode: 'effects' })
    const observed = observe(config, { mode: 'effects' })
    assert.deepEqual(observed, stock, 'Study instrumentation changed the public report')
    const rows = stock.obligations
      .filter(({ verdict }) => verdict === 'unknown')
      .map((obligation) => {
        let frames = notes.get(site(obligation))
        if (!frames) {
          const { check } = obligation
          const reason =
            check === 'ordered-continuation'
              ? 'One-shot continuation proof declined; the predicate does not return a failed witness.'
              : check === 'startup-read-authority' || check === 'derivation-authority'
                ? 'Exact service, scope or observation grant was not established.'
                : 'No per-obligation obstruction was exposed at this entry point.'
          frames = [{ root: local(obligation), reason }]
        }
        return {
          obligation: local(obligation),
          frames: frames.map((frame) => ({
            ...frame,
            category: categorize(frame.reason),
          })),
        }
      })
    assert.equal(rows.length, stock.coverage.unknown)
    const counts = new Map()
    const roots = new Map()
    for (const { frames } of rows) {
      const category = frames.length === 1 ? frames[0].category : 'multiple proof contexts'
      counts.set(category, (counts.get(category) ?? 0) + 1)
      for (const frame of frames) {
        const key = JSON.stringify(frame)
        roots.set(key, (roots.get(key) ?? 0) + 1)
      }
    }
    corpus.push({
      project: relative(root, config),
      coverage: stock.coverage,
      categories: Object.fromEntries(counts),
      rootSites: [...roots].map(([frame, count]) => ({ ...JSON.parse(frame), count })),
      rows,
    })
  }
  console.log(
    JSON.stringify(
      {
        observer: 'private analyzer copy compared to stock',
        omitted: sources.length ? [] : projects.filter(({ omitted }) => omitted),
        corpus,
      },
      null,
      2,
    ),
  )
} finally {
  delete globalThis[hook]
  rmSync(scratch, { force: true, recursive: true })
}
