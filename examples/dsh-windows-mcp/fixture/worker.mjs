import { createInterface } from 'node:readline'

const label = process.argv[2]
const lines = createInterface({ input: process.stdin, crlfDelay: Infinity })
const expires = setTimeout(() => process.exit(91), 15_000)
expires.unref()

function send(phase) {
  process.stdout.write(JSON.stringify({ phase, label, pid: process.pid }) + '\n')
}

process.on('SIGTERM', () => send('term'))
send('ready')
for await (const line of lines) {
  if (line === 'finish-fatal') process.stderr.write('No interpreter found\n')
  if (line === 'succeed' || line === 'finish' || line === 'finish-fatal') {
    send('finish')
    process.exitCode = line === 'succeed' ? 0 : 7
    break
  }
}
clearTimeout(expires)
