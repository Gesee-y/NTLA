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
    symToDecl: Table[string, NifCursor]
    programName: string

var symTable = SymbolTable(programName: "generated")

# This can safely be done as the compiler is single threaded

proc addSym*(name: string, id: SymId) =
  {.cast(assumeSync).}:
    symTable.symTextToSymId[name] = id

func hasSym*(name: string): bool =
  {.cast(assumeSync).}:
    return name in symTable.symToTypeId

func symCount*(): int =
  {.cast(assumeSync).}:
    return symTable.symToTypeId.len

proc setSymType*(name: string, id: int) =
  {.cast(assumeSync).}:
    symTable.symToTypeId[name] = id

func getSymId*(name: string): SymId =
  {.cast(assumeSync).}:
    return symTable.symTextToSymId.getOrDefault(name)

func getSymType*(name: string): int =
  {.cast(assumeSync).}:
    return symTable.symToTypeId.getOrDefault(name, -1)

proc addDecl*(name: string, decl: NifCursor) =
  {.cast(assumeSync).}:
    symTable.symToDecl[name] = decl

func hasDecl*(name: string): bool =
  {.cast(assumeSync).}:
    return name in symTable.symToDecl

func getDecl*(name: string): NifCursor =
  {.cast(assumeSync).}:
    return symTable.symToDecl.getOrDefault(name)

proc setLiveness*(name: string, l: CLiveness) =
  {.cast(assumeSync).}:
    symTable.symLiveness[name] = l

func hasLiveness*(name: string): bool =
  {.cast(assumeSync).}:
    return name in symTable.symLiveness

func getLiveness*(name: string): CLiveness =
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

func getProgramName*(): string =
  {.cast(assumeSync).}:
    return symTable.programName

func firstDotPart*(s: string): string =
  let parts = s.split(".")
  if parts.len > 0: parts[0] else: s

func lastDotPart*(s: string): string =
  let parts = s.split(".")
  if parts.len > 0: parts[^1] else: s
