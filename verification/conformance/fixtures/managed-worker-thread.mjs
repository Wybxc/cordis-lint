import { createServer } from 'node:http'
import { parentPort, threadId, workerData } from 'node:worker_threads'

if (workerData?.mode === 'fail') throw new Error('Fixture Worker failed during module execution.')
if (workerData?.mode === 'exit') {
  parentPort.postMessage(undefined)
  parentPort.postMessage(null)
  parentPort.close()
} else {
  const server =
    workerData?.mode === 'server' &&
    createServer((_request, response) => {
      response.end(String(threadId))
    })
  if (server) await new Promise((resolve) => server.listen({ port: 0, host: '127.0.0.1' }, resolve))
  parentPort.on('message', (value) => parentPort.postMessage(value))
  parentPort.postMessage({
    thread: threadId,
    data: workerData,
    ...(server && { port: server.address().port }),
  })
}
