module

-- The public meta entrypoint retains the frontend and capture-storage APIs in this phase.
public meta import Lean.Elab.Frontend
public meta import Std.Sync.Mutex
meta import Lean.Data.Json.Printer
meta import Lean.ImportingFlag
meta import Lean.Setup
meta import Lean.Util.Path
meta import Lean.Elab.Declaration
meta import Lean.Compiler.MetaAttr

open Lean

meta section

namespace Verification.SourceCommandObserver

/-!
Authenticate original source commands against checked kernel declarations.

The original frontend owns parsing, header processing and elaboration. This
observer records its command snapshots and actual builtin declaration calls,
then checks complete kernel inventories against the selected private artifact.
-/

/-- Compare complete kernel constant records without alpha-equivalence shortcuts.

Record tags, expression annotations and every datatype or recursor field must
match. The comparison preserves the original records without reduction.
-/
private def sameConstant (a b : ConstantInfo) : Bool :=
  let base := a.name == b.name && a.levelParams == b.levelParams && Expr.equal a.type b.type
  base && match a, b with
  | .axiomInfo x, .axiomInfo y => x.isUnsafe == y.isUnsafe
  | .defnInfo x, .defnInfo y =>
    Expr.equal x.value y.value && x.hints == y.hints && x.safety == y.safety && x.all == y.all
  | .thmInfo x, .thmInfo y => Expr.equal x.value y.value && x.all == y.all
  | .opaqueInfo x, .opaqueInfo y =>
    Expr.equal x.value y.value && x.isUnsafe == y.isUnsafe && x.all == y.all
  | .quotInfo x, .quotInfo y =>
    match x.kind, y.kind with
    | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
    | _, _ => false
  | .inductInfo x, .inductInfo y =>
    x.numParams == y.numParams && x.numIndices == y.numIndices && x.all == y.all &&
    x.ctors == y.ctors && x.numNested == y.numNested && x.isRec == y.isRec &&
    x.isUnsafe == y.isUnsafe && x.isReflexive == y.isReflexive
  | .ctorInfo x, .ctorInfo y =>
    x.induct == y.induct && x.cidx == y.cidx && x.numParams == y.numParams &&
    x.numFields == y.numFields && x.isUnsafe == y.isUnsafe
  | .recInfo x, .recInfo y =>
    x.all == y.all && x.numParams == y.numParams && x.numIndices == y.numIndices &&
    x.numMotives == y.numMotives && x.numMinors == y.numMinors && x.k == y.k &&
    x.isUnsafe == y.isUnsafe && x.rules.length == y.rules.length &&
    (x.rules.zip y.rules).all fun (p, q) =>
      p.ctor == q.ctor && p.nfields == q.nfields && Expr.equal p.rhs q.rhs
  | _, _ => false

/-- The normal declaration context relevant to names and declaration modifiers. -/
private structure ScopeShape where
  header : String
  namespaceName : Name
  isMeta : Bool
  isPublic : Bool
  isNoncomputable : Bool
  deriving BEq

/-- Read a command scope without using declaration ranges or information trees. -/
private def scopeShape (scope : Elab.Command.Scope) : ScopeShape :=
  { header := scope.header, namespaceName := scope.currNamespace,
    isMeta := scope.isMeta, isPublic := scope.isPublic,
    isNoncomputable := scope.isNoncomputable }

/-- One actual call to the original builtin declaration elaborator. -/
private structure DeclarationEvent where
  fileName : String
  commandByte : Nat
  stx : Syntax
  scope : ScopeShape
  before : Environment
  after : Environment

/-- Observe the original handler once without forcing its asynchronous kernel work. -/
private def observeDeclaration (events : Std.Mutex (Array DeclarationEvent))
    (original : Elab.Command.CommandElab) : Elab.Command.CommandElab := fun stx => do
  let context : Elab.Command.Context ← read
  let before : Elab.Command.State ← get
  original stx
  let after : Elab.Command.State ← get
  events.atomically do
    modify (·.push {
      fileName := context.fileName
      commandByte := context.cmdPos.byteIdx
      stx := stx
      scope := scopeShape before.scopes.head!
      before := before.env
      after := after.env })

/-- Advance ordinary scope modifiers using original parsed command syntax.

Only normal namespace, section and end commands may change the retained scope
fields. Other commands must preserve the current declaration context.
-/
private def nextScopes (stx : Syntax) (scopes : List ScopeShape) : IO (List ScopeShape) := do
  let some top := scopes.head? | throw <| IO.userError "missing original command scope"
  match stx with
  | `(namespace $n) =>
    let mut result := scopes
    let mut current := top
    for part in n.getId.components do
      let .str .anonymous component := part
        | throw <| IO.userError "unsupported ordinary namespace component"
      current := { current with
        header := component
        namespaceName := current.namespaceName.str component }
      result := current :: result
    return result
  | `(Parser.Command.section|
      $[@[expose%$_expose]]? $[public%$pub]? $[noncomputable%$nc]? $[meta%$met]?
      section $(label?)?) =>
    let parts := label?.map (fun n => n.getId.components) |>.getD [.mkSimple ""]
    let mut result := scopes
    for part in parts do
      let .str .anonymous component := part
        | throw <| IO.userError "unsupported ordinary section component"
      result := { top with
        header := component
        isMeta := top.isMeta || met.isSome
        isPublic := top.isPublic || pub.isSome
        isNoncomputable := top.isNoncomputable || nc.isSome } :: result
    return result
  | `(end $[$label? $[.%$dot?$_]?]?) =>
    if dot?.join.isSome then
      throw <| IO.userError "partial ordinary scope end is unsupported"
    let count := label?.map (fun n => n.getId.getNumParts) |>.getD 1
    if count >= scopes.length then
      throw <| IO.userError "ordinary scope end does not retain a base context"
    return scopes.drop count
  | _ => return scopes

/-- A direct named builtin declaration must preserve its original modifiers.

The principal must be a unique newly introduced declaration at the original
namespace and name. Compute and safety modifiers and supported declaration
kinds must agree with its complete kernel metadata.
-/
private def checkDeclaration (stx : Syntax) (scope : ScopeShape) (env : Environment)
    (introduced : Array Name) : IO (Name × Json) := do
  unless stx.isOfKind ``Parser.Command.declaration do
    throw <| IO.userError s!"unsupported observed declaration syntax: {stx.getKind}"
  let body := stx[1]
  let kind := body.getKind
  let named := [``Parser.Command.definition, ``Parser.Command.abbrev,
    ``Parser.Command.theorem, ``Parser.Command.opaque, ``Parser.Command.axiom,
    ``Parser.Command.inductive, ``Parser.Command.structure, ``Parser.Command.instance]
  unless named.contains kind do
    throw <| IO.userError s!"unsupported direct declaration attribution: {kind}"
  let id := if kind == ``Parser.Command.instance then body[3][0][0] else body[1][0]
  unless id.isIdent do
    throw <| IO.userError "missing original named declaration identifier"
  let original := id.getId.eraseMacroScopes
  let expected := if (`_root_).isPrefixOf original then
    original.replacePrefix `_root_ .anonymous else scope.namespaceName ++ original
  let matchingNames := introduced.filter fun n =>
    (privateToUserName n).eraseMacroScopes == expected
  unless matchingNames.size == 1 do
    throw <| IO.userError s!"incomplete original declaration ownership: {expected}"
  let name := matchingNames[0]!
  let some info := env.constants.find? name
    | throw <| IO.userError s!"missing original declaration: {name}"
  let mods := stx[0]
  let explicitMeta := mods[4][0].isOfKind ``Parser.Command.meta
  let expectedMeta := explicitMeta || (scope.isMeta && mods[4].getArgs.isEmpty)
  let expectedUnsafe := mods[5][0].isOfKind ``Parser.Command.unsafe
  if mods[6][0].isOfKind ``Parser.Command.partial then
    throw <| IO.userError "partial declaration principal/helper attribution is unsupported"
  unless isMarkedMeta env name == expectedMeta && info.isUnsafe == expectedUnsafe do
    throw <| IO.userError s!"ordinary declaration modifiers disagree: {name}"
  let kindMatches := match info with
    | .defnInfo _ => kind == ``Parser.Command.definition || kind == ``Parser.Command.abbrev ||
        kind == ``Parser.Command.instance
    | .thmInfo _ => kind == ``Parser.Command.theorem || kind == ``Parser.Command.instance
    | .opaqueInfo _ => kind == ``Parser.Command.opaque
    | .axiomInfo _ => kind == ``Parser.Command.axiom
    | .inductInfo _ => kind == ``Parser.Command.inductive || kind == ``Parser.Command.structure
    | _ => false
  unless kindMatches do
    throw <| IO.userError s!"ordinary declaration kind disagrees: {name}"
  return (name, Json.mkObj [
    ("name", toJson name.toString), ("syntax_kind", toJson kind.toString),
    ("is_meta", toJson expectedMeta), ("is_unsafe", toJson expectedUnsafe)])

/-- Require a complete immutable prefix, including its declaration phases.

Every earlier constant retains its complete record and phase. Reading the
checked constant map joins the environment's asynchronous kernel work.
-/
private def checkPrefix (before after : Environment) : IO Unit := do
  for (name, old) in before.constants.toList do
    let some current := after.constants.find? name
      | throw <| IO.userError s!"prior kernel declaration is missing: {name}"
    unless sameConstant old current && isMarkedMeta before name == isMarkedMeta after name do
      throw <| IO.userError s!"prior kernel declaration changed: {name}"

/-- Compare the final observed inventory with the selected private module artifact.

Load the complete selected private module and compare its owned declaration
inventory, records and phases. The caller separately binds the source, setup,
imports and actual native context.
-/
private unsafe def checkCanonical (setup : ModuleSetup) (env : Environment)
    (introduced : Array Name) : IO Unit := do
  -- Header processing restores the initializer flag after its own import.
  enableInitializersExecution
  let canonical ← importModules #[{ module := setup.name, importAll := true }] {}
    (loadExts := true) (level := .private)
  let some owner := canonical.getModuleIdx? setup.name
    | throw <| IO.userError "selected private module owner is missing"
  let names := canonical.constants.toList.filterMap fun (n, _) =>
    if canonical.getModuleIdxFor? n == some owner then some n else none
  unless names.length == introduced.size && names.all introduced.contains do
    throw <| IO.userError "observed and selected private declaration inventories disagree"
  for name in introduced do
    let some actual := env.constants.find? name
      | throw <| IO.userError s!"observed final declaration is missing: {name}"
    let some selected := canonical.constants.find? name
      | throw <| IO.userError s!"selected private declaration is missing: {name}"
    unless sameConstant actual selected && isMarkedMeta env name == isMarkedMeta canonical name do
      throw <| IO.userError s!"observed and selected private declaration disagree: {name}"

/-- Read the original frontend snapshots into an external introduction journal.

The original parser cursor partitions the input. Each command owns its exact
kernel additions and requires observed builtin principal coverage; generated
helpers remain within that complete command group.
-/
private partial def journal (input fileName : String) (events : Array DeclarationEvent)
    (before : Environment)
    (scopes : List ScopeShape) (start : String.Pos.Raw)
    (snap : Language.Lean.CommandParsedSnapshot) (rows : Array Json := #[])
    (allNames : Array Name := #[]) : IO (Array Json × Array Name × Environment) := do
  let result := snap.elabSnap.resultSnap.get
  let after := result.cmdState.env
  let stop := snap.parserState.pos
  if snap.stx.isMissing || stop.byteIdx < start.byteIdx || stop.byteIdx > input.utf8ByteSize then
    throw <| IO.userError "unsupported original command cursor or syntax"
  if !Parser.isTerminalCommand snap.stx && stop.byteIdx == start.byteIdx then
    throw <| IO.userError "original nonterminal command made no parser progress"
  if snap.diagnostics.msgLog.hasErrors || result.diagnostics.msgLog.hasErrors then
    throw <| IO.userError "original command frontend reported errors"
  checkPrefix before after
  let names := after.constants.toList.filterMap fun (name, _) =>
    if before.constants.contains name then none else some name
  let names := names.toArray.qsort Name.quickLt
  let some scope := scopes.head?
    | throw <| IO.userError "missing original command context"
  let commandEvents := events.filter fun event =>
    event.fileName == fileName && event.commandByte == start.byteIdx
  let mut covered : Array Name := #[]
  let mut principals : Array Json := #[]
  let mut principalNames : Array Name := #[]
  for event in commandEvents do
    checkPrefix event.before event.after
    let eventNames := event.after.constants.toList.filterMap fun (name, _) =>
      if event.before.constants.contains name then none else some name
    let eventNames := eventNames.toArray
    unless eventNames.all names.contains do
      throw <| IO.userError "observed declaration extends beyond its original command"
    let (name, principal) ← checkDeclaration event.stx event.scope event.after eventNames
    if principalNames.contains name then
      throw <| IO.userError "observed declaration principal is not unique"
    principalNames := principalNames.push name
    principals := principals.push principal
    covered := covered ++ eventNames
  unless names.all covered.contains do
    throw <| IO.userError s!"unsupported declaration-producing command: {snap.stx.getKind}"
  if snap.stx.isOfKind ``Parser.Command.declaration then
    let (name, _) ← checkDeclaration snap.stx scope after names
    unless principalNames.contains name do
      throw <| IO.userError "original direct declaration has no observed builtin principal"
  let scopes ← nextScopes snap.stx scopes
  unless result.cmdState.scopes.map scopeShape == scopes do
    throw <| IO.userError "ordinary command context is unsupported or inconsistent"
  let row := Json.mkObj [
    ("index", toJson rows.size), ("start_byte", toJson start.byteIdx),
    ("end_byte", toJson stop.byteIdx), ("syntax_kind", toJson snap.stx.getKind.toString),
    ("introduced", toJson <| names.map Name.toString), ("principals", Json.arr principals)]
  let rows := rows.push row
  let allNames := allNames ++ names
  if let some next := snap.nextCmdSnap? then
    journal input fileName events after scopes stop next.get rows allNames
  else
    unless Parser.isTerminalCommand snap.stx && stop.byteIdx == input.utf8ByteSize do
      throw <| IO.userError "original frontend command coverage is incomplete"
    return (rows, allNames, after)

/-- Observe source under its actual original module setup and search path.

Wrap the original declaration handler before fresh header processing and wait
for all asynchronous frontend work before comparing the private artifact.
Restore the original handler table on every exit.
-/
private unsafe def observe (input fileName sourceHash : String) (setup : ModuleSetup) : IO Json := do
  let inputContext := Parser.mkInputContext input fileName
  let context : Language.ProcessingContext := { inputContext with }
  let configure (header : Elab.HeaderSyntax) := do
    liftM <| setup.dynlibs.forM Lean.loadDynlib
    let options := Elab.async.setIfNotSet setup.options.toOptions true
    let options := internal.cmdlineSnapshots.set options false
    return .ok {
      mainModuleName := setup.name, package? := setup.package?,
      isModule := setup.isModule || header.isModule,
      imports := setup.imports?.getD header.imports, opts := options,
      plugins := setup.plugins, importArts := setup.importArts
      : Language.Lean.SetupImportsResult }
  let events ← Std.Mutex.new (#[] : Array DeclarationEvent)
  let handlerAttribute := Elab.Command.commandElabAttribute
  let originalTable ← handlerAttribute.tableRef.get
  let key := ``Parser.Command.declaration
  let originalName := ``Elab.Command.elabDeclaration
  let handlers := originalTable.findD key []
  unless (handlers.filter fun handler => handler.declName == originalName).length == 1 do
    throw <| IO.userError "original public declaration handler is unavailable or ambiguous"
  let observed := handlers.map fun handler =>
    if handler.declName == originalName then
      { handler with value := observeDeclaration events handler.value }
    else handler
  -- Fresh imported environments initialize their builtin table from this ref.
  -- Preserve the original declaration name and incremental-dispatch identity.
  handlerAttribute.tableRef.set (originalTable.insert key observed)
  try
    let initial ← Language.Lean.process configure none context
    let some parsed := initial.result?
      | throw <| IO.userError "original source header did not parse"
    let header := parsed.processedSnap.get
    let some processed := header.result?
      | throw <| IO.userError "original source header did not elaborate"
    let tree := Language.toSnapshotTree initial
    -- getAll waits for every descendant snapshot, including asynchronous work.
    if tree.getAll.any (fun leaf => leaf.diagnostics.msgLog.hasErrors) then
      throw <| IO.userError "original frontend completion reported errors"
    let observations ← events.atomically get
    let (commands, names, env) ← journal input fileName observations processed.cmdState.env
      (processed.cmdState.scopes.map scopeShape) parsed.parserState.pos processed.firstCmdSnap.get
    unless observations.all (fun event => event.fileName == fileName &&
        commands.any (fun command =>
          match command.getObjValAs? Nat "start_byte" with
          | .ok startByte => startByte == event.commandByte
          | .error _ => false)) do
      throw <| IO.userError "observed builtin declaration has no original command owner"
    checkCanonical setup env names
    return Json.mkObj [
      ("schema", toJson (1 : Nat)), ("module", toJson setup.name.toString),
      ("source_path", toJson fileName), ("source_sha256", toJson sourceHash),
      ("source_bytes", toJson input.utf8ByteSize),
      ("header_end_byte", toJson parsed.parserState.pos.byteIdx),
      ("complete", toJson true), ("monotone", toJson true),
      ("canonical_private_match", toJson true),
      ("final_introduced", toJson <| names.map Name.toString),
      ("commands", Json.arr commands)]
  finally
    handlerAttribute.tableRef.set originalTable

end Verification.SourceCommandObserver

/-- Emit one complete journal after normal frontend and private-owner checks finish.

The caller supplies source through stdin with its original filename, setup and
bound source hash. Write the complete journal only after all checks succeed.
-/
public unsafe def main (args : List String) : IO UInt32 := do
  let [sourcePath, setupPath, outputPath, sourceHash] := args
    | throw <| IO.userError "expected original-source setup output source-sha256"
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let input ← (← IO.getStdin).readToEnd
  let setup ← ModuleSetup.load setupPath
  let result ← Verification.SourceCommandObserver.observe input sourcePath sourceHash setup
  IO.FS.writeFile outputPath (result.compress ++ "\n")
  return 0

-- This module is a frontend inspection tool. Lean does not propagate `meta section`
-- to every generated recursor, projection or match helper. Apply the tool
-- execution phase to declarations introduced in this module.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.map₂.toList do
    modifyEnv fun current => markMeta (setDeclMeta current name) name
