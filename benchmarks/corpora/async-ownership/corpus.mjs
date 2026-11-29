import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'

const fixtures = {
  primary: [
    '4be07d972aa7f216cc626a43b2b03edc7786e1b54d29f71b4f10cad5f27ef5d5',
    '10dbd7ee12f0f5ea860c92d1e8694e38809f0d65d22b0392c53ccb9db8ad4f85',
  ],
  helper: [
    '32fb9a67be081413bd3557ac677f22ad07cf879a1973b7daa2493d5d2b220968',
    '645dda62e5583871396b8f025375de16048de74336034b7a3207aa5a146f17c4',
  ],
  'leading-borrow': [
    'adae10906c4a9e82e2639ac8863e8f3aec08970cfa2f48d5cb7815b9464cc52b',
    '630bc58ee24978c82d4cdd58c072cf5a4493ed18a4d4c9471aaf3881c7571917',
  ],
  eligible: [
    'c0b77d02ff53cfe2fa8432e5f93b1c4ecc2dc823b622790e5017586efc495545',
    '7f4f2d2ea9f85561e3706b2dc158f4052d3a73ab43fe8255607b0b69b3241686',
  ],
}
const sha = (bytes) => createHash('sha256').update(bytes).digest('hex')
const path = (name) => new URL('fixtures/' + name, import.meta.url)

export function readCorpus() {
  return Object.entries(fixtures).map(([suite, [manifestDigest, sourceDigest]]) => {
    const manifest = readFileSync(path(suite + '.json'))
    const script = path(suite + '.ts')
    const source = readFileSync(script)
    assert.equal(sha(manifest), manifestDigest, suite)
    assert.equal(sha(source), sourceDigest, suite)
    const { schema, cases } = JSON.parse(manifest)
    assert.equal(schema, 1)
    assert.equal(new Set(cases.map(({ name }) => name)).size, cases.length)
    return { suite, manifestDigest, sourceDigest, script, file: fileURLToPath(script), cases }
  })
}
