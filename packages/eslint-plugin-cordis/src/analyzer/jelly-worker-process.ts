import { observeJelly, type JellyEngineReply, type JellyEngineRequest } from './jelly-engine.js'

const send = process.send
if (!send) throw new Error('Jelly worker requires an IPC channel.')

process.once('message', (request: JellyEngineRequest) => {
  function reply(result: JellyEngineReply): void {
    // Exit only after IPC has delivered the complete observation or explicit setup error.
    send!.call(process, result, (error) => process.exit(error ? 1 : 0))
  }

  void observeJelly(request).then(
    (result) => reply({ ok: true, result }),
    (cause) => reply({ ok: false, error: cause instanceof Error ? cause : new Error(String(cause)) }),
  )
})
