import { types } from 'node:util'

/** Capture an own or inherited data method without invoking accessors or proxy traps. */
export function driverMethod<Driver extends object, Name extends keyof Driver>(
  driver: Driver,
  name: Name,
): Driver[Name] | undefined {
  if (!driver || (typeof driver !== 'object' && typeof driver !== 'function')) return
  for (let owner: object | null = driver; owner; owner = Object.getPrototypeOf(owner)) {
    if (types.isProxy(owner)) return
    const property = Object.getOwnPropertyDescriptor(owner, name)
    if (!property) continue
    if (Object.hasOwn(property, 'value') && typeof property.value === 'function') {
      return property.value as Driver[Name]
    }
    return
  }
}
