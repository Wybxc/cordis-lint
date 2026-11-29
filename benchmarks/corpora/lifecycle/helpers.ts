export function crossModule<A, R>(step: (argument: A) => R, argument: A): R {
  return step(argument)
}

export async function crossAsync<A, R>(step: (argument: A) => Promise<R>, argument: A): Promise<R> {
  await Promise.resolve()
  return step(argument)
}
