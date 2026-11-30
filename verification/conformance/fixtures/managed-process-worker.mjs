import { createInterface } from 'node:readline'

const label = process.argv[2]
const lines = createInterface({ input: process.stdin, crlfDelay: Infinity })
const expires = setTimeout(() => process.exit(91), 15_000)
expires.unref()

function say(phase, value) {
  process.stdout.write(JSON.stringify({ phase, label, pid: process.pid, value }) + '\n')
}

say('ready')
for await (const line of lines) {
  if (line === 'block') say('blocked')
  else say('echo', line)
}
clearTimeout(expires)
