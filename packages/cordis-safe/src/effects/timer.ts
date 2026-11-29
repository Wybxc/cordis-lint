import { clearTimeout, setTimeout } from 'node:timers'
import { types } from 'node:util'
import { Admission } from '../model/admission/validate.js'
import type { CallScope } from './definitions.js'
import type { LifecycleTraceTimer } from './lifecycle-trace.js'

export type TimerBody = (this: void, scope: CallScope) => void | PromiseLike<void>

export interface ManagedTimerOptions {
  /** A referenced timer keeps the Node process alive. Defaults to true. */
  readonly ref?: boolean
}

const maximumDelay = 2_147_483_647

function timerReference(options: ManagedTimerOptions | undefined): boolean {
  if (options === undefined) return true
  const admission = new Admission()
  const fields = admission.record(options, [], ['ref'])
  if (
    !fields ||
    admission.diagnostics.length ||
    (fields.ref !== undefined && typeof fields.ref !== 'boolean')
  ) {
    throw new TypeError('Expected plain managed timer options with an optional boolean ref.')
  }
  return fields.ref !== false
}

export function managedTimer(
  mode: LifecycleTraceTimer['mode'],
  delay: number,
  body: TimerBody,
  options: ManagedTimerOptions | undefined,
  active: () => boolean,
  run: (body: TimerBody) => Promise<void>,
): { arm: () => void; release: () => void } {
  if (
    !Number.isInteger(delay) ||
    delay < 0 ||
    delay > maximumDelay ||
    (mode === 'interval' && delay === 0)
  ) {
    throw new RangeError(
      `Invalid managed ${mode} delay: expected an integer from ${mode === 'interval' ? 1 : 0} to ${maximumDelay} milliseconds.`,
    )
  }
  if (typeof body !== 'function' || types.isProxy(body) || types.isGeneratorFunction(body)) {
    throw new TypeError('Expected a callable managed timer body.')
  }

  const reference = timerReference(options)
  let live = true
  let handle: NodeJS.Timeout | undefined
  const deliverable = () => live && active()
  const arm = () => {
    if (!deliverable()) return
    const scheduled = setTimeout(() => {
      handle = undefined
      if (!deliverable()) return
      const delivery = run(body)
      if (mode === 'interval') void delivery.then(arm)
    }, delay)
    // A host async hook can retire the generation during native scheduling.
    if (deliverable()) {
      handle = scheduled
      if (!reference) handle.unref()
    } else {
      clearTimeout(scheduled)
    }
  }
  const release = () => {
    live = false
    if (handle) clearTimeout(handle)
    handle = undefined
  }

  return { arm, release }
}
