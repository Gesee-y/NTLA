## Phase 1: index module declarations and keep only raw proof inputs. Cursor
## references remain attached to the module NIF; no translation happens here.
import std/[strutils, tables]
import plugins
import nifcore
import ./[global, proofmodel, types]

const NtlaPragmas = ["tlaAction", "tlaInit", "tlaSpec", "tlaInv", "tlaCheck", "tlaAssume", "tlaStrictVerify"]

proc childrenSeq*(n: NifCursor): seq[NifCursor] =
  result = @[]
  for child in n.children: result.add child

proc shortName*(n: NifCursor): string =
  if n.kind in {Symbol, SymbolDef}: n.symText.split('.')[0]
  elif n.kind == Ident: n.identText
  else: ""

proc isNtlaPragma*(n: NifCursor): bool =
  if n.kind in {Symbol, SymbolDef, Ident}:
    return shortName(n) in NtlaPragmas
  if n.kind != TagLit: return false
  if n.tagText == "pragma":
    let name = firstChild(n)
    return name.kind in {Symbol, SymbolDef, Ident} and shortName(name) in NtlaPragmas
  if n.otherKind != KvU: return false
  let name = firstChild(n)
  name.kind in {Symbol, SymbolDef, Ident} and shortName(name) in NtlaPragmas

proc findPragma*(root: NifCursor; wanted: string): NifCursor =
  result = default(NifCursor)
  if root.kind != TagLit: return
  if root.tagText == "pragma":
    let name = firstChild(root)
    if name.kind in {Symbol, SymbolDef, Ident} and shortName(name) == wanted:
      return root
    return
  if root.otherKind == PragmasU:
    for child in root.children:
      if child.isNtlaPragma and child.otherKind != KvU and shortName(child) == wanted:
        return child
      result = findPragma(child, wanted)
      if result.hasMore: return
  elif root.otherKind == KvU:
    let parts = childrenSeq(root)
    if parts.len > 0 and shortName(parts[0]) == wanted:
      return root
    for index in 1 ..< parts.len:
      result = findPragma(parts[index], wanted)
      if result.hasMore: return
  else:
    for child in root.children:
      result = findPragma(child, wanted)
      if result.hasMore: return

proc annotationExpr*(pragma: NifCursor): NifCursor =
  result = default(NifCursor)
  if pragma.kind != TagLit: return
  if pragma.tagText == "pragma":
    let parts = childrenSeq(pragma)
    if parts.len > 1: result = parts[1]
    return
  if pragma.otherKind != KvU: return
  let parts = childrenSeq(pragma)
  if parts.len > 1: result = parts[1]

proc collectAssumptions(root: NifCursor; assumptions: var seq[TlaAssumption]) =
  ## Proof-local expression rewrites are collected as raw NIF pairs. Resolution
  ## is deferred until a reachable action or helper actually needs the rewrite.
  if root.kind == TagLit and root.stmtKind == PragmasS:
    let mark = findPragma(root, "tlaAssume")
    if mark.hasMore:
      let mapping = annotationExpr(mark)
      let mappingParts = childrenSeq(mapping)
      if mapping.kind == TagLit and mapping.exprKind == InfixX and
          mappingParts.len == 3 and shortName(mappingParts[0]) == "=>":
        assumptions.add TlaAssumption(source: mappingParts[1], replacement: mappingParts[2])
  if root.kind == TagLit:
    for child in root.children: collectAssumptions(child, assumptions)

proc indexDeclarations(module: NifCursor; cache: var TypeCache) =
  cache.collectTypeDecls(module)
  for declaration in module.children:
    if declaration.stmtKind in {ProcS, FuncS}:
      let name = asRoutine(declaration).name
      let id = nifcore.symId(name)
      addSym(name.symText, id)
      addDecl(id, declaration)

proc collectProof(function: NifCursor): RawProof =
  ## A proof starts at tlaCheck. Its state comes only from tlaInit locals, while
  ## the inline action/spec/check expressions are retained as raw cursors for
  ## semantic resolution in phase 2. Action procedures need no annotations.
  let routine = asRoutine(function)
  result = RawProof(
    function: function,
    name: shortName(routine.name),
    shortToSym: initTable[string, SymId](),
    symbolNames: initTable[SymId, string](),
    symbolTypes: initTable[SymId, string](),
    usedActions: @[],
    usedFunctions: @[],
    overloadToSym: initTable[string, SymId](),
    assumptions: @[]
  )
  # This is the proof-local action expression, not a pragma on action routines.
  result.actionMark = findPragma(routine.body, "tlaAction")
  result.specMark = findPragma(routine.body, "tlaSpec")
  result.checkMark = findPragma(routine.body, "tlaCheck")
  collectAssumptions(routine.body, result.assumptions)
  if routine.body.kind == TagLit:
    for statement in routine.body.children:
      if statement.stmtKind == VarS:
        let local = asLocal(statement)
        if findPragma(local.pragmas, "tlaInit").hasMore:
          let id = nifcore.symId(local.name)
          result.states.add StateInfo(name: local.name, id: id,
            typeName: getTypeName(local.typ), initial: local.val)
          result.shortToSym[shortName(local.name)] = id
          result.symbolNames[id] = local.name.symText
          result.symbolTypes[id] = getTypeName(local.typ)

proc collectModule*(module: NifCursor): CollectedModule =
  ## Index every module routine up front so the semantic phase can resolve the
  ## unversioned names found in pragma expressions through TypeCache overloads.
  result = CollectedModule(proofs: @[], cache: newTypeCache())
  result.strictVerify = findPragma(module, "tlaStrictVerify").hasMore
  indexDeclarations(module, result.cache)
  for declaration in module.children:
    if declaration.stmtKind in {ProcS, FuncS}:
      let body = asRoutine(declaration).body
      if findPragma(body, "tlaCheck").hasMore:
        result.proofs.add collectProof(declaration)
