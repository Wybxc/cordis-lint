import { readFileSync, realpathSync } from 'node:fs'
import { createRequire } from 'node:module'
import { dirname, isAbsolute, relative, resolve, sep } from 'node:path'
import { checkPlan } from '@cordis-lint/model'
import { modelIssue, planObligation, report, sourceIssue, type AnalysisReport } from './report.ts'
import ts from 'typescript'

const PLAN_PACKAGE = '@cordis-lint/model'
const CONSTRUCTOR = 'definePlan'

type Path = readonly (string | number)[]
type PlanDiagnostic = ReturnType<typeof checkPlan>[number]

interface SourceDiagnostic extends PlanDiagnostic {
  readonly node: ts.Node
  readonly origin: 'source' | 'model'
}

interface PlanSite {
  readonly node: ts.Node
  readonly checked: boolean
  readonly refused: boolean
}

interface SourceCheck {
  readonly sites: readonly PlanSite[]
  readonly diagnostics: readonly SourceDiagnostic[]
}

let installedRoot: string | undefined

function installedPackageRoot(): string {
  if (installedRoot) return installedRoot
  let directory = dirname(realpathSync(createRequire(import.meta.url).resolve(PLAN_PACKAGE)))
  for (;;) {
    try {
      const manifest = JSON.parse(readFileSync(resolve(directory, 'package.json'), 'utf8')) as {
        name?: unknown
      }
      if (manifest.name === PLAN_PACKAGE) {
        installedRoot = directory
        return directory
      }
    } catch (error) {
      if ((error as NodeJS.ErrnoException).code !== 'ENOENT') throw error
    }
    const parent = dirname(directory)
    if (parent === directory) throw new Error('cannot locate the installed ' + PLAN_PACKAGE)
    directory = parent
  }
}

function inInstalledPackage(file: ts.SourceFile): boolean {
  const path = relative(installedPackageRoot(), realpathSync(file.fileName))
  return path !== '..' && !path.startsWith('..' + sep) && !isAbsolute(path)
}

function isInstalledConstructor(symbol: ts.Symbol | undefined): boolean {
  return (
    symbol?.name === CONSTRUCTOR &&
    !!symbol.declarations?.some((decl) => {
      try {
        return inInstalledPackage(decl.getSourceFile())
      } catch {
        return false
      }
    })
  )
}

function diagnostic(node: ts.Node, code: string, message: string, path: Path = []): SourceDiagnostic {
  return { node, code, message, path, origin: 'source' }
}

class LiteralError extends Error {
  constructor(readonly problem: SourceDiagnostic) {
    super(problem.message)
  }
}

function readLiteral(root: ts.Expression, locations: Map<string, ts.Node>): unknown {
  function read(node: ts.Expression, path: Path): unknown {
    locations.set(JSON.stringify(path), node)
    if (ts.isParenthesizedExpression(node) || ts.isSatisfiesExpression(node))
      return read(node.expression, path)
    if (
      ts.isAsExpression(node) &&
      ts.isTypeReferenceNode(node.type) &&
      ts.isIdentifier(node.type.typeName) &&
      node.type.typeName.text === 'const' &&
      !node.type.typeArguments
    ) {
      return read(node.expression, path)
    }
    if (ts.isStringLiteralLike(node)) return node.text
    if (node.kind === ts.SyntaxKind.TrueKeyword) return true
    if (node.kind === ts.SyntaxKind.FalseKeyword) return false
    if (node.kind === ts.SyntaxKind.NullKeyword) return null

    const number = ts.isNumericLiteral(node)
      ? Number(node.text)
      : ts.isPrefixUnaryExpression(node) &&
          node.operator === ts.SyntaxKind.MinusToken &&
          ts.isNumericLiteral(node.operand)
        ? -Number(node.operand.text)
        : NaN
    if (Number.isFinite(number)) return number

    if (ts.isArrayLiteralExpression(node))
      return node.elements.map((element, index) => read(element, [...path, index]))
    if (ts.isObjectLiteralExpression(node)) {
      const object: Record<string, unknown> = {}
      const keys = new Set<string>()
      for (const property of node.properties) {
        if (!ts.isPropertyAssignment(property) || ts.isComputedPropertyName(property.name)) {
          fail(property, path, 'Use explicit, non-computed properties in Rocq plans.')
        }
        const name = property.name
        if (!ts.isIdentifier(name) && !ts.isStringLiteralLike(name) && !ts.isNumericLiteral(name)) {
          fail(name, path, 'Use an identifier, string, or number as the property name.')
        }
        const key = ts.isNumericLiteral(name) ? String(Number(name.text)) : name.text
        const propertyPath = [...path, key]
        if (key === '__proto__')
          fail(name, propertyPath, 'A JavaScript __proto__ literal changes its prototype.')
        if (keys.has(key))
          fail(name, propertyPath, 'Delete the duplicate property ' + JSON.stringify(key) + '.')
        keys.add(key)
        Object.defineProperty(object, key, {
          value: read(property.initializer, propertyPath),
          enumerable: true,
        })
      }
      return object
    }
    return fail(
      node,
      path,
      'Use inline JSON data. References, calls, spreads, array holes, and type casts are outside the declaration grammar.',
    )
  }

  function fail(node: ts.Node, path: Path, message: string): never {
    throw new LiteralError(diagnostic(node, 'ROCQ_LITERAL', message, path))
  }

  return read(root, [])
}

function siteFor(path: Path, locations: ReadonlyMap<string, ts.Node>, fallback: ts.Node): ts.Node {
  for (let length = path.length; length >= 0; length -= 1) {
    const node = locations.get(JSON.stringify(path.slice(0, length)))
    if (node) return node
  }
  return fallback
}

function isTopLevelConstInitializer(call: ts.CallExpression, source: ts.SourceFile): boolean {
  const declaration = call.parent
  if (
    !ts.isVariableDeclaration(declaration) ||
    declaration.initializer !== call ||
    !ts.isIdentifier(declaration.name)
  )
    return false
  const declarations = declaration.parent
  return (
    ts.isVariableDeclarationList(declarations) &&
    (declarations.flags & ts.NodeFlags.Const) !== 0 &&
    ts.isVariableStatement(declarations.parent) &&
    declarations.parent.parent === source
  )
}

function importTarget(checker: ts.TypeChecker, symbol: ts.Symbol | undefined): ts.Symbol | undefined {
  return symbol && (symbol.flags & ts.SymbolFlags.Alias) !== 0
    ? checker.getAliasedSymbol(symbol)
    : undefined
}

function referencedSymbol(checker: ts.TypeChecker, node: ts.Identifier): ts.Symbol | undefined {
  if (ts.isShorthandPropertyAssignment(node.parent))
    return checker.getShorthandAssignmentValueSymbol(node.parent)
  if (ts.isTypeQueryNode(node.parent)) return undefined
  if (ts.isExportSpecifier(node.parent)) {
    const declaration = node.parent.parent.parent
    if (node.parent.isTypeOnly || (ts.isExportDeclaration(declaration) && declaration.isTypeOnly))
      return undefined
    return checker.getExportSpecifierLocalTargetSymbol(node.parent)
  }
  return checker.getSymbolAtLocation(node)
}

function packageSpecifier(specifier: ts.Node | undefined): boolean {
  return !!specifier && ts.isStringLiteralLike(specifier) && specifier.text === PLAN_PACKAGE
}

function checkPlanSource(source: ts.SourceFile, checker: ts.TypeChecker): SourceCheck {
  const diagnostics: SourceDiagnostic[] = []
  const constructors = new Set<ts.Symbol>()
  const sites: PlanSite[] = []

  function involvesConstructor(specifier: ts.Node | undefined): boolean {
    if (packageSpecifier(specifier)) return true
    const symbol = specifier && checker.getSymbolAtLocation(specifier)
    return !!symbol && checker.getExportsOfModule(symbol).some(installedImport)
  }

  function installedImport(symbol: ts.Symbol): boolean {
    return isInstalledConstructor(importTarget(checker, symbol) ?? symbol)
  }

  for (const statement of source.statements) {
    if (
      ts.isImportEqualsDeclaration(statement) &&
      ts.isExternalModuleReference(statement.moduleReference) &&
      involvesConstructor(statement.moduleReference.expression)
    ) {
      diagnostics.push(
        diagnostic(statement, 'ROCQ_IMPORT', 'Import definePlan as a named ES module import.'),
      )
    }
    if (
      ts.isExportDeclaration(statement) &&
      !statement.isTypeOnly &&
      involvesConstructor(statement.moduleSpecifier)
    ) {
      const exports = statement.exportClause
      if (
        !exports ||
        !ts.isNamedExports(exports) ||
        exports.elements.some((element) => {
          const symbol = checker.getSymbolAtLocation(element.name)
          return (
            !element.isTypeOnly &&
            ((element.propertyName ?? element.name).text === CONSTRUCTOR ||
              (!!symbol && installedImport(symbol)))
          )
        })
      ) {
        diagnostics.push(
          diagnostic(statement, 'ROCQ_IMPORT', 'Import definePlan directly in the declaring file.'),
        )
      }
    }
    if (!ts.isImportDeclaration(statement)) continue
    const bindings = statement.importClause?.namedBindings
    const canonical = packageSpecifier(statement.moduleSpecifier)
    if (!bindings || ts.isNamespaceImport(bindings)) {
      if (statement.importClause && involvesConstructor(statement.moduleSpecifier)) {
        diagnostics.push(
          diagnostic(statement, 'ROCQ_IMPORT', 'Import the Rocq API through named ES module imports.'),
        )
      }
      continue
    }
    if (canonical && statement.importClause?.name) {
      diagnostics.push(
        diagnostic(
          statement.importClause.name,
          'ROCQ_IMPORT',
          'Import the Rocq API through named ES module imports.',
        ),
      )
    }
    for (const binding of bindings.elements) {
      const symbol = checker.getSymbolAtLocation(binding.name)
      const installed = isInstalledConstructor(importTarget(checker, symbol))
      const namesConstructor = (binding.propertyName ?? binding.name).text === CONSTRUCTOR
      if (!(canonical && namesConstructor) && !installed) continue
      if (
        !canonical ||
        !installed ||
        binding.isTypeOnly ||
        statement.importClause?.isTypeOnly ||
        statement.attributes ||
        !symbol
      ) {
        diagnostics.push(
          diagnostic(
            binding,
            'ROCQ_IMPORT',
            'Resolve definePlan as a direct value import from the installed ' + PLAN_PACKAGE + '.',
          ),
        )
        continue
      }
      constructors.add(symbol)
    }
  }

  function visit(node: ts.Node): void {
    if (ts.isImportDeclaration(node) || ts.isImportEqualsDeclaration(node)) return
    if (ts.isCallExpression(node)) {
      const callee = node.expression
      if (
        (callee.kind === ts.SyntaxKind.ImportKeyword ||
          (ts.isIdentifier(callee) && callee.text === 'require')) &&
        involvesConstructor(node.arguments[0])
      ) {
        diagnostics.push(
          diagnostic(node, 'ROCQ_IMPORT', 'Import definePlan as a named ES module import.'),
        )
      }
    }
    if (ts.isIdentifier(node)) {
      const symbol = referencedSymbol(checker, node)
      if (symbol && constructors.has(symbol)) {
        const call = node.parent
        if (!ts.isCallExpression(call) || call.expression !== node) {
          diagnostics.push(
            diagnostic(node, 'ROCQ_DECLARATION', 'Call definePlan directly with inline plan data.'),
          )
        } else {
          sites.push(checkCall(call))
        }
      }
    }
    ts.forEachChild(node, visit)
  }

  function checkCall(call: ts.CallExpression): PlanSite {
    const arg = call.arguments[0]
    if (
      !arg ||
      call.arguments.length !== 1 ||
      call.questionDotToken ||
      !isTopLevelConstInitializer(call, source)
    ) {
      diagnostics.push(
        diagnostic(
          call,
          'ROCQ_DECLARATION',
          'Declare the plan as a top-level const initialized by definePlan with one inline argument.',
        ),
      )
      return { node: call, checked: false, refused: true }
    }
    const locations = new Map<string, ts.Node>()
    try {
      const input = readLiteral(arg, locations)
      const results = checkPlan(input)
      for (const result of results) {
        diagnostics.push({ ...result, node: siteFor(result.path, locations, arg), origin: 'model' })
      }
      return { node: call, checked: true, refused: results.length > 0 }
    } catch (error) {
      if (!(error instanceof LiteralError)) throw error
      diagnostics.push(error.problem)
      return { node: call, checked: false, refused: true }
    }
  }

  visit(source)
  return { sites, diagnostics }
}

const cache = new WeakMap<ts.Program, WeakMap<ts.SourceFile, AnalysisReport>>()

export function analyzeSource(program: ts.Program, source: ts.SourceFile): AnalysisReport {
  const file = source.fileName
  if (program.getSourceFile(file) !== source) {
    return report(
      0,
      [
        sourceIssue(
          {
            code: 'NO_ANALYSIS_SOURCE',
            message: 'Use the SourceFile from the same TypeScript program.',
            path: [],
          },
          'unknown',
          { file },
        ),
      ],
      [planObligation('unknown', { kind: 'unsupported-source' }, { file })],
      0,
    )
  }

  let files = cache.get(program)
  if (!files) {
    files = new WeakMap()
    cache.set(program, files)
  }
  const cached = files.get(source)
  if (cached) return cached

  const inspected = checkPlanSource(source, program.getTypeChecker())
  const at = (node: ts.Node) => {
    const point = source.getLineAndCharacterOfPosition(node.getStart(source))
    return { file, line: point.line + 1, column: point.character + 1 }
  }
  const diagnostics = inspected.diagnostics.map(({ node, origin, ...raw }) =>
    origin === 'model' ? modelIssue(raw, at(node)) : sourceIssue(raw, 'refusal', at(node)),
  )
  const obligations = inspected.sites.map(({ node, checked, refused }) =>
    planObligation(
      refused ? 'refuted' : 'verified',
      checked ? { kind: 'model-checker', checker: 'checkPlan' } : { kind: 'front-end-refusal' },
      at(node),
    ),
  )
  if (!inspected.sites.length && !diagnostics.length) {
    const location = { file, line: 1, column: 1 }
    diagnostics.push(
      sourceIssue(
        {
          code: 'ROCQ_NO_PLAN',
          message: 'This source contains no closed definePlan declaration.',
          path: [],
        },
        'unknown',
        location,
      ),
    )
    obligations.push(planObligation('unknown', { kind: 'unsupported-source' }, location))
  }
  for (const issue of inspected.diagnostics) {
    if (
      issue.origin === 'source' &&
      (issue.code === 'ROCQ_IMPORT' ||
        (issue.code === 'ROCQ_DECLARATION' && ts.isIdentifier(issue.node)))
    ) {
      obligations.push(planObligation('refuted', { kind: 'front-end-refusal' }, at(issue.node)))
    }
  }

  const result = report(inspected.sites.length, diagnostics, obligations, 1)
  files.set(source, result)
  return result
}
