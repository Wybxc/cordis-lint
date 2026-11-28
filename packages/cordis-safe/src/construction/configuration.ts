import type { JsonValue } from '../model/program.js'

/** Read the typed JSON input supplied to the bounded source compiler. */
export function configurationInput<Config = JsonValue>(): Config {
  throw new TypeError('configurationInput requires cordis-lint compile with a JSON configuration.')
}
