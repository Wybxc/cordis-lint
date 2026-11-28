import { types } from 'node:util'
import { Admission } from '../model/admission/validate.js'
import { PlanRejected } from '../model/plan.js'
import type { JsonValue } from '../model/program.js'

export interface RenderContribution {
  readonly slot: string
  readonly value: JsonValue
  readonly priority?: number
}

/** Operation mappers run only during explicitly trusted component elaboration. */
export type ServiceOperations = Readonly<Record<string, (...args: never[]) => RenderContribution>>

declare const serviceBrand: unique symbol

export interface Service<
  Name extends string = string,
  Operations extends ServiceOperations = ServiceOperations,
> {
  readonly [serviceBrand]: { readonly name: Name; readonly operations: Operations }
}

export type ServiceMenu = Readonly<Record<string, Service>>
export type ServiceName<Menu extends ServiceMenu> = Extract<keyof Menu, string>

export type ServiceCapability<S extends Service> =
  S extends Service<string, infer Operations>
    ? { readonly [Key in keyof Operations]: (...args: Parameters<Operations[Key]>) => undefined }
    : never

interface ServiceDefinition {
  readonly name: string
  readonly operations: ServiceOperations
}

const services = new WeakMap<Service, ServiceDefinition>()

export function defineRenderService<
  const Name extends string,
  const Operations extends ServiceOperations,
>(name: Name, operations: Operations): Service<Name, Operations> {
  const admission = new Admission()
  admission.name(name, ['service'])
  const raw = admission.record(operations, ['operations'])
  const mappers: Record<string, ServiceOperations[string]> = Object.create(null)
  for (const [method, mapper] of Object.entries(raw ?? {})) {
    const path = ['operations', method]
    admission.name(method, path)
    if (
      typeof mapper !== 'function' ||
      types.isProxy(mapper) ||
      types.isAsyncFunction(mapper) ||
      types.isGeneratorFunction(mapper)
    ) {
      admission.report('shape', path, 'Expected a synchronous service operation mapper.')
    } else {
      mappers[method] = mapper as ServiceOperations[string]
    }
  }
  if (admission.diagnostics.length) throw new PlanRejected(admission.diagnostics)

  const service = Object.freeze(Object.create(null)) as Service<Name, Operations>
  services.set(service, { name, operations: Object.freeze(mappers) })
  return service
}

export function serviceDefinition(service: unknown): ServiceDefinition | undefined {
  return services.get(service as Service)
}
