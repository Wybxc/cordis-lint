import assert from 'node:assert/strict'

export function occurrence(source, file, anchor, token = anchor) {
  const before = source.indexOf(anchor)
  assert.ok(before >= 0 && before === source.lastIndexOf(anchor), anchor)
  const within = anchor.indexOf(token)
  assert.ok(within >= 0, token)
  const offset = before + within
  const prefix = source.slice(0, offset).split('\n')
  return { file, offset, line: prefix.length, column: prefix.at(-1).length + 1 }
}

export const fileWork = Object.freeze({
  wrapper: 'withWorkspaceOutcome(async () => {',
  acquire: 'scope.acquire',
})

export const reactionSite = 'const handle = runtime.react(plugin.handle, Restriction, subject.handle, {'

export const reactionCalls = Object.freeze([
  'attach(first, alpha)',
  'attach(first, beta)',
  'attach(second, replacement)',
])
