import { readFileSync } from 'node:fs'

const packages = ['model', 'runtime', 'analyzer', 'eslint-plugin', 'cli']
const manifests = packages.map((name) =>
  JSON.parse(readFileSync(new URL(`../packages/${name}/package.json`, import.meta.url), 'utf8')),
)

const input = process.argv[2]
const tag = input === '--publish' ? process.env.GITHUB_REF_NAME : input
if (!tag?.startsWith('v') || manifests.some((manifest) => `v${manifest.version}` !== tag)) {
  throw new Error('The release tag must match all five package versions.')
}

if (input === '--publish') {
  if (process.env.GITHUB_REF_TYPE !== 'tag')
    throw new Error('Start registry publishing from a release tag.')
  if (manifests.some((manifest) => !manifest.license || manifest.license === 'UNLICENSED')) {
    throw new Error('Choose a license for each package before public registry publishing.')
  }
}
