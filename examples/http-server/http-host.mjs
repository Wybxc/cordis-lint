import { createServer } from 'node:http'

/** Project the managed route table into ordinary HTTP responses. */
export function createRouteServer(readRoute) {
  return createServer((request, response) => {
    response.setHeader('Content-Type', 'application/json; charset=utf-8')
    if (request.method !== 'GET') {
      response.setHeader('Allow', 'GET')
      response.writeHead(405).end(JSON.stringify({ error: 'method-not-allowed' }))
      return
    }
    const result = readRoute(request.url?.split('?')[0] ?? '/')
    switch (result.kind) {
      case 'absent':
        response.writeHead(404).end(JSON.stringify({ error: 'route-unavailable' }))
        return
      case 'conflict':
        response.writeHead(409).end(JSON.stringify({ error: 'route-conflict' }))
        return
      case 'value':
        response.writeHead(200).end(JSON.stringify(result.value))
    }
  })
}
