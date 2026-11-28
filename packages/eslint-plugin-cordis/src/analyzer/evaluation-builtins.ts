import type ts from 'typescript'
import {
  Callable,
  EvaluationUnknown,
  integer,
  isRecord,
  keyOf,
  makeRecord,
  own,
  scalar,
  type Value,
  type ValueRecord,
} from './evaluation-values.js'

interface Meter {
  tick(node: ts.Node, cost?: number): void
  size(length: number, node: ts.Node): void
  string(value: string, node: ts.Node): string
  stringLength(length: number, node: ts.Node): void
  invoke(value: Value, args: readonly Value[], node: ts.Node, receiver?: Value): Value
  create<T extends Value[] | ValueRecord>(value: T): T
  mutate(value: Value[] | ValueRecord, node: ts.Node): void
}

const higherOrder = new Set([
  'map',
  'filter',
  'flatMap',
  'forEach',
  'some',
  'every',
  'find',
  'findIndex',
  'reduce',
  'reduceRight',
])
const arrayMethods = new Set([
  ...higherOrder,
  'at',
  'concat',
  'includes',
  'indexOf',
  'join',
  'pop',
  'push',
  'reverse',
  'shift',
  'slice',
  'splice',
  'unshift',
])
const stringMethods = new Set([
  'at',
  'charAt',
  'endsWith',
  'includes',
  'indexOf',
  'replaceAll',
  'slice',
  'split',
  'startsWith',
  'substring',
  'toLowerCase',
  'toUpperCase',
  'trim',
])

export class EvaluationBuiltins {
  readonly globals: ReadonlyMap<string, Value>
  readonly #meter: Meter
  readonly #arrayMethods = new Map<string, Callable>()
  readonly #stringMethods = new Map<string, Callable>()

  constructor(meter: Meter) {
    this.#meter = meter
    this.globals = new Map<string, Value>([
      ['undefined', undefined],
      ['NaN', NaN],
      ['Infinity', Infinity],
      ['Boolean', new Callable(([value]) => Boolean(value))],
      ['Number', new Callable((args, node) => (args.length ? Number(scalar(args[0], node)) : 0))],
      [
        'String',
        new Callable((args, node) => meter.string(args.length ? keyOf(args[0], node) : '', node)),
      ],
      ['Object', this.#object()],
      [
        'Array',
        Object.freeze(
          Object.assign(makeRecord(), {
            isArray: new Callable(([value]) => Array.isArray(value)),
          }),
        ),
      ],
      ['Math', this.#math()],
    ])
  }

  arrayMethod(name: string): Callable | undefined {
    if (!arrayMethods.has(name)) return
    const existing = this.#arrayMethods.get(name)
    if (existing) return existing
    const callable = new Callable((args, node, receiver) => {
      if (!Array.isArray(receiver))
        throw new EvaluationUnknown(node, 'An array method requires an array receiver.')
      this.#meter.size(receiver.length, node)
      this.#meter.tick(node, receiver.length)
      return higherOrder.has(name)
        ? this.#iterate(name, receiver, args, node)
        : this.#array(name, receiver, args, node)
    })
    this.#arrayMethods.set(name, callable)
    return callable
  }

  stringMethod(name: string): Callable | undefined {
    if (!stringMethods.has(name)) return
    const existing = this.#stringMethods.get(name)
    if (existing) return existing
    const callable = new Callable((args, node, receiver) => {
      if (typeof receiver !== 'string')
        throw new EvaluationUnknown(node, 'A string method requires a string receiver.')
      this.#meter.tick(node, Math.ceil(receiver.length / 16))
      const input = (index: number) => keyOf(args[index], node)
      const start = integer(args[0], node)
      const from = integer(args[1], node)
      const end = args[1] === undefined ? undefined : from
      let result: Value
      switch (name) {
        case 'at':
          return receiver.at(start)
        case 'charAt':
          return receiver.charAt(start)
        case 'endsWith':
          return receiver.endsWith(input(0), end)
        case 'includes':
          return receiver.includes(input(0), from)
        case 'indexOf':
          return receiver.indexOf(input(0), from)
        case 'startsWith':
          return receiver.startsWith(input(0), from)
        case 'slice':
          result = receiver.slice(start, end)
          break
        case 'substring':
          result = receiver.substring(start, end)
          break
        case 'toLowerCase':
          result = receiver.toLowerCase()
          break
        case 'toUpperCase':
          result = receiver.toUpperCase()
          break
        case 'trim':
          result = receiver.trim()
          break
        case 'split': {
          const limit = args[1] === undefined ? 0xffffffff : from >>> 0
          const values =
            args[0] === undefined ? (limit === 0 ? [] : [receiver]) : receiver.split(input(0), limit)
          this.#meter.size(values.length, node)
          return this.#meter.create(values)
        }
        case 'replaceAll': {
          const pattern = input(0)
          const replacement = input(1)
          // Replacement patterns can duplicate the whole receiver at each match.
          if (replacement.includes('$')) {
            throw new EvaluationUnknown(node, 'Replacement metacharacters are outside evaluation.')
          }
          const upperBound = receiver.length + (receiver.length + 1) * replacement.length
          if (upperBound > 0xffff_ffff)
            throw new EvaluationUnknown(node, 'String replacement exceeds the evaluation budget.')
          const matches = pattern === '' ? receiver.length + 1 : receiver.split(pattern).length - 1
          this.#meter.size(matches, node)
          this.#meter.stringLength(
            receiver.length + matches * (replacement.length - pattern.length),
            node,
          )
          result = receiver.replaceAll(pattern, replacement)
          break
        }
      }
      return this.#meter.string(result as string, node)
    })
    this.#stringMethods.set(name, callable)
    return callable
  }

  #object(): ValueRecord {
    const record = makeRecord()
    const enumerate = (kind: 'keys' | 'values' | 'entries') =>
      new Callable(([value], node) => {
        if (!isRecord(value) && !Array.isArray(value)) {
          throw new EvaluationUnknown(node, `Object.${kind} requires evaluated data.`)
        }
        const names = Object.keys(value)
        this.#meter.size(names.length, node)
        this.#meter.tick(node, names.length)
        if (kind === 'keys') return this.#meter.create(names)
        if (kind === 'values') return this.#meter.create(names.map((name) => own(value, name, node)))
        return this.#meter.create(
          names.map((name) => this.#meter.create([name, own(value, name, node)])),
        )
      })
    record.keys = enumerate('keys')
    record.values = enumerate('values')
    record.entries = enumerate('entries')
    record.hasOwn = new Callable(([value, key], node) => {
      if (isRecord(value) || Array.isArray(value)) return Object.hasOwn(value, keyOf(key, node))
      throw new EvaluationUnknown(node, 'Object.hasOwn requires evaluated data.')
    })
    record.fromEntries = new Callable(([value], node) => {
      if (!Array.isArray(value))
        throw new EvaluationUnknown(node, 'Object.fromEntries requires an array of entries.')
      this.#meter.size(value.length, node)
      const output = makeRecord()
      for (const entry of value) {
        this.#meter.tick(node)
        if (!Array.isArray(entry))
          throw new EvaluationUnknown(node, 'An object entry must be an array.')
        output[keyOf(entry[0], node)] = entry[1]
      }
      return this.#meter.create(output)
    })
    return Object.freeze(record)
  }

  #math(): ValueRecord {
    const record = makeRecord()
    record.PI = Math.PI
    for (const name of [
      'abs',
      'ceil',
      'floor',
      'round',
      'trunc',
      'min',
      'max',
      'pow',
      'sqrt',
      'sign',
    ] as const) {
      record[name] = new Callable((args, node) => {
        const number = (index: number) => Number(scalar(args[index], node))
        if (name === 'pow') return Math.pow(number(0), number(1))
        if (name === 'min' || name === 'max') {
          let result = name === 'min' ? Infinity : -Infinity
          for (let index = 0; index < args.length; index++) result = Math[name](result, number(index))
          return result
        }
        return Math[name](number(0))
      })
    }
    return Object.freeze(record)
  }

  #iterate(name: string, list: Value[], args: readonly Value[], node: ts.Node): Value {
    const callback = args[0]
    if (!(callback instanceof Callable))
      throw new EvaluationUnknown(node, 'Expected an evaluated array callback.')
    const bound = list.length
    if (name === 'reduce' || name === 'reduceRight') {
      const backwards = name === 'reduceRight'
      if (!bound && args.length < 2)
        throw new EvaluationUnknown(node, 'An empty array fold needs an initial value.')
      let result = args.length >= 2 ? args[1] : list[backwards ? bound - 1 : 0]
      for (let offset = args.length >= 2 ? 0 : 1; offset < bound; offset++) {
        const index = backwards ? bound - offset - 1 : offset
        if (index < list.length)
          result = this.#meter.invoke(callback, [result, list[index], index, list], node)
      }
      return result
    }
    const output: Value[] = []
    for (let index = 0; index < bound; index++) {
      if (index >= list.length && name !== 'find' && name !== 'findIndex') continue
      const entry = list[index]
      // Array callbacks may receive an explicit thisArg through the evaluator's receiver.
      const result = this.#meter.invoke(callback, [entry, index, list], node, args[1])
      switch (name) {
        case 'map':
          output.push(result)
          break
        case 'filter':
          if (result) output.push(entry)
          break
        case 'flatMap':
          if (Array.isArray(result)) {
            this.#meter.size(output.length + result.length, node)
            this.#meter.tick(node, result.length)
            for (const entry of result) output.push(entry)
          } else output.push(result)
          break
        case 'some':
          if (result) return true
          break
        case 'every':
          if (!result) return false
          break
        case 'find':
          if (result) return entry
          break
        case 'findIndex':
          if (result) return index
          break
      }
      this.#meter.size(output.length, node)
    }
    switch (name) {
      case 'map':
        if (output.length !== bound)
          throw new EvaluationUnknown(node, 'Array map produced sparse output.')
        return this.#meter.create(output)
      case 'filter':
      case 'flatMap':
        return this.#meter.create(output)
      case 'some':
        return false
      case 'every':
        return true
      case 'findIndex':
        return -1
      default:
        return undefined
    }
  }

  #array(name: string, list: Value[], args: readonly Value[], node: ts.Node): Value {
    const position = () => integer(args[0], node)
    const mutate = () => this.#meter.mutate(list, node)
    switch (name) {
      case 'at':
        return list.at(position())
      case 'includes':
        return list.includes(args[0], args[1] === undefined ? 0 : integer(args[1], node))
      case 'indexOf':
        return list.indexOf(args[0], args[1] === undefined ? 0 : integer(args[1], node))
      case 'slice':
        return this.#meter.create(
          list.slice(position(), args[1] === undefined ? undefined : integer(args[1], node)),
        )
      case 'concat': {
        const output = list.slice()
        for (const part of args) {
          if (Array.isArray(part)) {
            this.#meter.size(output.length + part.length, node)
            this.#meter.tick(node, part.length)
            for (const entry of part) output.push(entry)
          } else output.push(part)
          this.#meter.size(output.length, node)
        }
        return this.#meter.create(output)
      }
      case 'join': {
        const separator = args[0] === undefined ? ',' : keyOf(args[0], node)
        let result = ''
        for (const [index, entry] of list.entries()) {
          if (index > 0) result = this.#meter.string(result + separator, node)
          if (entry !== null && entry !== undefined) {
            result = this.#meter.string(result + keyOf(entry, node), node)
          }
        }
        return result
      }
      case 'push':
      case 'unshift':
        mutate()
        this.#meter.size(list.length + args.length, node)
        if (name === 'push') {
          for (const value of args) list.push(value)
        } else {
          for (let index = list.length - 1; index >= 0; index--) list[index + args.length] = list[index]
          for (let index = 0; index < args.length; index++) list[index] = args[index]
        }
        return list.length
      case 'pop':
        mutate()
        return list.pop()
      case 'shift':
        mutate()
        return list.shift()
      case 'reverse':
        mutate()
        return list.reverse()
      case 'splice': {
        mutate()
        if (!args.length) return this.#meter.create([])
        const start = position()
        const index = start < 0 ? Math.max(0, list.length + start) : Math.min(start, list.length)
        const remove =
          args.length === 1
            ? list.length - index
            : Math.max(0, Math.min(list.length - index, integer(args[1], node)))
        const inserted = Math.max(0, args.length - 2)
        this.#meter.size(list.length - remove + inserted, node)
        const withdrawn = this.#meter.create(list.slice(index, index + remove))
        const tail = list.slice(index + remove)
        list.length = index
        for (let item = 2; item < args.length; item++) list.push(args[item])
        for (const item of tail) list.push(item)
        return withdrawn
      }
      default:
        throw new EvaluationUnknown(node, `Unsupported array method ${name}.`)
    }
  }
}
