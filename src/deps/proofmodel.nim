## Shared records between the collector, semantic lowering, and NIF generator.
## TlaNode is a small value-type sum tree so generation never has to revisit
## unresolved source expressions or carry nullable pointers between phases.
import std/tables
import plugins
import ./types
import ./ir

type
  StateInfo* = object
    name*: CIRNode
    id*: SymId
    typeName*: string
    initial*: CIRNode

  TlaAssumption* = object
    source*: CIRNode
    replacement*: CIRNode

  RawProof* = object
    function*: CIRNode
    name*: string
    states*: seq[StateInfo]
    shortToSym*: Table[string, SymId]
    symbolNames*: Table[SymId, string]
    symbolTypes*: Table[SymId, string]
    actionMark*, specMark*, checkMark*: CIRNode
    declarations*: Table[SymId, CIRNode]
    assumptions*: seq[TlaAssumption]
    checkedRoutine*: SymId
    usedActions*, usedFunctions*: seq[SymId]
    overloadToSym*: Table[string, SymId]

  CollectedModule* = object
    proofs*: seq[RawProof]
    cache*: TypeCache
    strictVerify*: bool
    declarations*: Table[SymId, CIRNode]

  TlaNodeKind* = enum
    tnInvalid
    tnSymbol
    tnInteger
    tnBoolean
    tnOperator
    tnIf
    tnPrime
    tnAnd
    tnOr
    tnStmt
    tnExtends
    tnConstants
    tnVariables
    tnModels
    tnAssign
    tnDef
    tnSpec
    tnCheck
    tnAlwaysStutter
    tnTuple
    tnCall
    tnInfix
    tnEmptySet
    tnEmptySeq

  TlaNode* = object
    children*: seq[TlaNode]
    case kind*: TlaNodeKind
    of tnSymbol:
      symbol*: SymId
      symbolText*: string
    of tnInteger:
      integer*: BiggestInt
    of tnBoolean:
      boolean*: bool
    of tnOperator:
      op*: string
    of tnIf, tnPrime, tnAnd, tnOr, tnInvalid, tnStmt, tnExtends,
        tnConstants, tnVariables, tnModels, tnAssign, tnDef, tnSpec,
        tnCheck, tnAlwaysStutter, tnTuple, tnCall, tnInfix, tnEmptySet,
        tnEmptySeq:
      discard

  TlaDefinition* = object
    name*: string
    id*: SymId
    body*: TlaNode

  LoweredProof* = object
    source*: RawProof
    name*: string
    nextName*: string
    invariantName*: string
    init*, next*, invariant*: TlaNode
    intermediate*: seq[TlaDefinition]

proc node*(kind: TlaNodeKind; children: seq[TlaNode] = @[]): TlaNode =
  case kind
  of tnSymbol:
    result = TlaNode(kind: tnSymbol, symbol: SymId(0), symbolText: "", children: children)
  of tnInteger:
    result = TlaNode(kind: tnInteger, integer: 0, children: children)
  of tnBoolean:
    result = TlaNode(kind: tnBoolean, boolean: false, children: children)
  of tnOperator:
    result = TlaNode(kind: tnOperator, op: "", children: children)
  of tnIf:
    result = TlaNode(kind: tnIf, children: children)
  of tnPrime:
    result = TlaNode(kind: tnPrime, children: children)
  of tnAnd:
    result = TlaNode(kind: tnAnd, children: children)
  of tnOr:
    result = TlaNode(kind: tnOr, children: children)
  of tnInvalid:
    result = TlaNode(kind: tnInvalid, children: children)
  of tnStmt, tnExtends, tnConstants, tnVariables, tnModels, tnAssign,
      tnDef, tnSpec, tnCheck, tnAlwaysStutter, tnTuple, tnCall, tnInfix,
      tnEmptySet, tnEmptySeq:
    result = TlaNode(kind: kind, children: children)

proc symbolNode*(id: SymId): TlaNode =
  TlaNode(kind: tnSymbol, symbol: id, symbolText: "", children: @[])

proc namedSymbolNode*(name: string): TlaNode =
  TlaNode(kind: tnSymbol, symbol: SymId(0), symbolText: name, children: @[])
