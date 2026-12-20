  # ################################################################################################################################## #
 # ###################################################### GLOBAL SYMBOL TABLE ####################################################### #
# ################################################################################################################################## #

import std/[tables, strutils]
import plugins

{.feature: "assumeSync".}
{.feature: "staticContracts".}

type
  CLiveness* = object
    birth*: LineInfo
    dead*: LineInfo

  SymbolTable = object
    symToTypeId: Table[string, int]
    symTextToSymId: Table[string, SymId]
    symLiveness: Table[string, CLiveness]
    symToDecl: Table[SymId, NifCursor]
    programName: string

var symTable = SymbolTable(programName: "generated")

# This can safely be done as the compiler is single threaded

proc addSym*(name: string, id: SymId) =
  {.cast(assumeSync).}:
    symTable.symTextToSymId[name] = id

proc hasSym*(name: string): bool =
  {.cast(assumeSync).}:
    return name in symTable.symToTypeId

proc symCount*(): int =
  {.cast(assumeSync).}:
    return symTable.symToTypeId.len

proc setSymType*(name: string, id: int) =
  {.cast(assumeSync).}:
    symTable.symToTypeId[name] = id

proc getSymId*(name: string): SymId =
  {.cast(assumeSync).}:
    return symTable.symTextToSymId.getOrDefault(name)

proc getSymType*(name: string): int =
  {.cast(assumeSync).}:
    return symTable.symToTypeId.getOrDefault(name, -1)

proc addDecl*(id: SymId, decl: NifCursor) =
  {.cast(assumeSync).}:
    symTable.symToDecl[id] = decl

proc hasDecl*(id: SymId): bool =
  {.cast(assumeSync).}:
    return id in symTable.symToDecl

proc getDecl*(id: SymId): NifCursor =
  {.cast(assumeSync).}:
    return symTable.symToDecl.getOrDefault(id)

proc setLiveness*(name: string, l: CLiveness) =
  {.cast(assumeSync).}:
    symTable.symLiveness[name] = l

proc hasLiveness*(name: string): bool =
  {.cast(assumeSync).}:
    return name in symTable.symLiveness

proc getLiveness*(name: string): CLiveness =
  {.cast(assumeSync).}:
    return symTable.symLiveness.getOrDefault(name)

proc setSymDeath*(name: string, d: LineInfo) =
  {.cast(assumeSync).}:
    try: 
      symTable.symLiveness[name].dead = d
    except: discard

proc setProgramName*(name: string) =
  {.cast(assumeSync).}:
    symTable.programName = name

proc getProgramName*(): string =
  {.cast(assumeSync).}:
    return symTable.programName

func firstDotPart*(s: string): string =
  let parts = s.split(".")
  if parts.len > 0: parts[0] else: s

func lastDotPart*(s: string): string =
  let parts = s.split(".")
  if parts.len > 0: parts[^1] else: s
