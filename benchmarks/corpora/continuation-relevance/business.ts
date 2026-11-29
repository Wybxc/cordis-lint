import { createHash } from 'node:crypto'

export type Job = Readonly<{ shipment: string; lane: 'air' | 'ground' | 'invalid' }>

export function checkTariff(job: Job): boolean {
  if (job.lane === 'invalid') throw new RangeError('unsupported shipping lane')
  const digest = createHash('sha256').update(job.shipment).digest('hex')
  return (parseInt(digest.slice(0, 4), 16) & 1) !== (job.lane === 'air' ? 1 : 0)
}

export function pass<T, R>(subject: T, use: (subject: T) => R): R {
  return use(subject)
}

export async function passAfterCheck<T, R>(subject: T, use: (subject: T) => R): Promise<Awaited<R>> {
  await Promise.resolve()
  return await use(subject)
}

export function checkTwoLegs<R>(job: Job, advance: () => R): R {
  if (job.lane === 'air') void advance()
  return advance()
}
