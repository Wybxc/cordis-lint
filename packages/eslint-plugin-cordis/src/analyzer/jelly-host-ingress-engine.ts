import type {
  EngineFunctionToken,
  EngineToken,
  JellyCallObservation,
  JellySourceSpan,
} from './jelly-engine.js'
import {
  bindOwnedEntry,
  plainArguments,
  type OwnedEntryEngine,
  type OwnedEntrySource,
} from './jelly-owned-entry.js'

type HelperCall = { readonly site: JellySourceSpan; readonly entry: JellySourceSpan }

export interface JellyHostIngressFlow {
  readonly site: JellySourceSpan
  readonly capture: HelperCall
  readonly adapter: HelperCall
  readonly registration: OwnedEntrySource & {
    readonly handlerIndex: number
    readonly scopeIndex?: 1
  }
}

interface HostIngressEngine extends OwnedEntryEngine {
  readonly rawCalls: ReadonlyMap<string, JellyCallObservation>
  readonly scope: (key: string) => EngineToken
  readonly modeled: (
    site: JellySourceSpan,
    entry: JellySourceSpan,
    registration: JellySourceSpan,
  ) => void
}

/** Propagate a possible host delivery using the observed registration operand. */
export function prepareJellyHostIngress(
  engine: HostIngressEngine,
  flows: readonly JellyHostIngressFlow[],
) {
  const { key, rawCalls, paths, functions, solver } = engine
  const { globalState: global } = solver
  const unresolved: { site: JellySourceSpan; reason: string }[] = []
  const exactHelper = ({ site, entry }: HelperCall) => {
    const raw = rawCalls.get(key(site))
    return (
      raw?.status === 'mapped' &&
      !raw.native &&
      !raw.external &&
      raw.targets.length === 1 &&
      key(raw.targets[0]) === key(entry)
    )
  }
  const registrations = new Map<string, Map<string, JellyHostIngressFlow>>()
  for (const flow of flows) {
    const { site, capture, adapter, registration } = flow
    const dispatch = paths.get(key(site))
    if (
      !dispatch ||
      plainArguments(dispatch)?.length !== 2 ||
      !exactHelper(capture) ||
      !exactHelper(adapter)
    ) {
      unresolved.push({ site, reason: 'The host capture or adapter call could not be bound exactly.' })
      continue
    }
    const identity = JSON.stringify([
      key(registration.site),
      key(registration.component),
      key(registration.activation),
      key(registration.entry),
      registration.handlerIndex,
      registration.scopeIndex,
    ])
    let uses = registrations.get(identity)
    if (!uses) registrations.set(identity, (uses = new Map()))
    uses.set(key(site), flow)
  }

  const candidates = [...registrations.values()].map((uses) => {
    const { registration } = uses.values().next().value!
    const { entry } = registration
    const deliver = (selected: EngineFunctionToken) => {
      for (const { site } of uses.values()) {
        const { path, operation } = paths.get(key(site))!
        const [input] = path.node.arguments!
        const args = [operation.expVar(input, path)]
        // Pass the business input and model the CallScope supplied by the runtime.
        const scope =
          registration.scopeIndex === 1 && engine.scope('host-ingress:' + key(site) + ':' + key(entry))
        operation.callFunctionTokenBound(
          selected,
          undefined,
          global.getEnclosingFunctionOrModule(path),
          scope ? [...args, scope] : args,
          undefined,
          false,
          path,
          { native: true },
        )
        engine.modeled(site, entry, registration.site)
      }
    }
    const candidate = bindOwnedEntry(
      engine,
      registration,
      undefined,
      [65487, 65486],
      (_call, args, handler) => {
        const size = handler.params?.length ?? 0
        if (
          size > 2 ||
          (registration.scopeIndex !== undefined
            ? registration.scopeIndex !== 1 || size !== 2
            : size > 1) ||
          !Number.isSafeInteger(registration.handlerIndex) ||
          registration.handlerIndex < 0
        )
          return
        return args[registration.handlerIndex]
      },
      () => deliver(engine.callable(functions.get(key(entry))!)),
    )
    return { candidate, uses }
  })
  return {
    hasConstraints: candidates.length > 0,
    unresolved() {
      for (const { candidate, uses } of candidates) {
        if (!candidate.entered)
          for (const { site } of uses.values()) {
            unresolved.push({
              site,
              reason: candidate.reason ?? 'Jelly did not retain the authored registry callback.',
            })
          }
      }
      return unresolved
    },
  }
}
