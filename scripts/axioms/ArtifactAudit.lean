module

import Lean.Compiler.CSimpAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.MetaAttr
import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer
import Lean.DeclarationRange
import Lean.Util.FoldConsts
import Lean.Util.ForEachExpr
import Lean.Util.Path

open Lean

namespace Verification.ArtifactAudit

/-- A check of selected project and canonical owners against a complete private import. -/
private structure Request where
  assigned : Array String
  canonical : Array String
  support : Array String
  result : System.FilePath
  report : Bool := false
  sources : Option System.FilePath := none
  completedPrefixes : Option (Array String) := none
  deriving FromJson

/-- Decode a unique module inventory without losing name components to string splitting. -/
private def moduleNames (label : String) (modules : Array String) : IO (Array Name) := do
  let mut seen : NameHashSet := {}
  let mut names := #[]
  for text in modules do
    let some name := Syntax.decodeNameLit ("`" ++ text)
      | throw <| IO.userError s!"invalid {label} module: {text}"
    if name.isAnonymous || seen.contains name then
      throw <| IO.userError s!"empty or repeated {label} module: {text}"
    seen := seen.insert name
    names := names.push name
  return names

/-- Recognize generated name components after the private owner prefix is removed. -/
private def generated : Name → Bool
  | .anonymous => false
  | .str parent text => text.startsWith "_" || generated parent
  | .num parent _ => generated parent

/-- Observe persisted declaration ranges without initializing imported extensions. -/
private def hasRange (env : Environment) (name : Name) : Bool :=
  (declRangeExt.find? env name).isSome || (declRangeExt.find? (level := .server) env name).isSome

/-- Select safe non-meta source-facing declarations and registered global compiler rewrites. -/
private def auditRoot (env : Environment) (rewrites : NameHashSet) (info : ConstantInfo) : Bool :=
  let name := info.name
  let text := name.toString
  let constructorApi :=
    if text.endsWith ".inj" || text.endsWith ".injEq" then
      match env.find? name.getPrefix with
      | some (.ctorInfo ctor) => hasRange env ctor.induct
      | _ => false
    else false
  let excluded := (generated (privateToUserName name) && !hasRange env name && !constructorApi) ||
    text.endsWith ".congr_simp" || text.endsWith ".eq_def" || text.endsWith ".induct_unfolding" ||
    info.isUnsafe || isMarkedMeta env name
  !excluded || rewrites.contains name

/-- Record each selected root with both the scanned and first defining module. -/
private structure Root where
  scanned : Name
  owner : Name
  name : Name
  canonical : Bool

/-- Share the module index and registered global rewrites of a private import. -/
private structure Inventory where
  indices : NameMap Nat
  rewrites : NameHashSet

/-- Read installed extension entries without running initializers in checked artifacts. -/
private def inventory (env : Environment) : Inventory := Id.run do
  let mut indices : NameMap Nat := {}
  let mut rewrites : NameHashSet := {}
  for index in [:env.header.moduleData.size] do
    indices := indices.insert env.header.modules[index]!.module index
    for entry in Compiler.CSimp.ext.ext.getModuleEntries env index do
      if let .global rewrite := entry then
        rewrites := rewrites.insert rewrite.thmName
  return ⟨indices, rewrites⟩

/-- Select roots from the original private constant and extra-name inventories.

Extra names with no kernel declaration can be compiler-only names. Every name
in the kernel inventory must resolve, including the private and generated
declarations excluded as roots and retained through other roots' bodies.
-/
private def select (env : Environment) (census : Inventory) (assigned canonical support : Array Name) :
    IO (Array Root × Array (Name × Nat) × Nat) := do
  for name in support do
    unless census.indices.contains name do
      throw <| IO.userError s!"missing audit support module: {name}"
  let mut output := #[]
  let mut counts := #[]
  let mut canonicalCount := 0
  for owner in assigned ++ canonical.filter (!assigned.contains ·) do
    let some index := census.indices.get? owner
      | throw <| IO.userError s!"missing selected module: {owner}"
    let data := env.header.moduleData[index]!
    if data.constNames.size != data.constants.size then
      throw <| IO.userError s!"incomplete private declaration inventory: {owner}"
    for name in data.constNames do
      unless (env.find? name).isSome do
        throw <| IO.userError s!"missing private kernel declaration: {owner}: {name}"
    let isCanonical := canonical.contains owner
    let mut seen : NameHashSet := {}
    let start := output.size
    for name in data.constNames ++ data.extraConstNames do
      if seen.contains name then continue
      seen := seen.insert name
      let some info := env.find? name | continue
      if auditRoot env census.rewrites info then
        let some ownerIndex := env.getModuleIdxFor? name
          | throw <| IO.userError s!"missing first defining owner: {name}"
        output := output.push ⟨owner, env.header.modules[ownerIndex]!.module, name, isCanonical⟩
    let count := output.size - start
    if assigned.contains owner then
      counts := counts.push (owner, count)
    if isCanonical then
      canonicalCount := canonicalCount + count
  return (output, counts, canonicalCount)

/-- Derive the retained logical dependency edges used by the axiom audit.

Definitions and opaque declarations retain bodies at the private import
level. Constructor types are included from their inductive family, while
quotient declarations have no named-axiom dependency.
-/
private def dependencies (info : ConstantInfo) : Array Name :=
  let type := match info with
    | .quotInfo _ => #[]
    | _ => info.type.getUsedConstants
  match info with
  | .defnInfo val => type ++ val.value.getUsedConstants
  | .thmInfo val => type ++ val.value.getUsedConstants
  | .opaqueInfo val => type ++ val.value.getUsedConstants
  | .inductInfo val => type ++ val.ctors.toArray
  | _ => type

/-- Build reverse edges and collect named axioms in the complete retained closure.

All roots share an import and each reachable kernel record is visited once.
Reverse propagation computes the same set for roots connected by cycles,
including cycles in datatype groups.
-/
private def reachableAxioms (env : Environment) (roots : Array Root) :
    IO (NameMap (Array Name) × Array Name) := do
  let mut pending := roots.map (·.name)
  let mut seen : NameHashSet := {}
  let mut reverse : NameMap (Array Name) := {}
  let mut axioms := #[]
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name
      | throw <| IO.userError
          s!"missing retained kernel dependency: {name}, used by {(reverse.find? name).getD #[]}"
    if let .axiomInfo _ := info then
      axioms := axioms.push name
    for dependency in dependencies info do
      reverse := reverse.alter dependency fun readers => some ((readers.getD #[]).push name)
      if !seen.contains dependency then
        pending := pending.push dependency
  return (reverse, axioms.qsort Name.lt)

/-- Associate each dirty declaration with every axiom that reaches it. -/
private def axiomClosures (reverse : NameMap (Array Name)) (axioms : Array Name) :
    NameMap (Array Name) := Id.run do
  let mut closures : NameMap (Array Name) := {}
  for dependency in axioms do
    let mut pending := #[dependency]
    let mut seen : NameHashSet := {}
    while let some name := pending.back? do
      pending := pending.pop
      if seen.contains name then continue
      seen := seen.insert name
      closures := closures.alter name fun old => some ((old.getD #[]).push dependency)
      pending := pending ++ (reverse.find? name).getD #[]
  return closures

/-- Identify a source-policy candidate at its original source span. -/
private structure Candidate where
  kind : String
  line : Nat
  message : String
  start : Option Nat := none
  «end» : Option Nat := none
  owner : Option String := none
  deriving FromJson, ToJson

/-- Retain the lexical scan output for one original source. -/
private structure Source where
  path : System.FilePath
  sha256 : String
  candidates : Array Candidate
  deriving FromJson

/-- Describe the exact declaration scope that the original frontend must attribute. -/
private structure Attribution where
  owner : String
  path : System.FilePath
  sha256 : String
  candidates : Array Candidate
  owned : Array String
  omitted : Array String
  deriving ToJson

/-- Read match and projection dependencies for source-role attribution. -/
private def expressionNames (expression : Expr) (names : NameHashSet) : NameHashSet :=
  runST fun {ω} => do
    let (_, result) ← (expression.forEach (m := StateRefT NameHashSet (ST ω)) fun term =>
      match term with
      | .const name _ | .proj name .. => modify (·.insert name)
      | _ => pure ()).run names
    return result

/-- Include complete datatype and opaque proof dependencies for source-role attribution. -/
private def logicalNames (info : ConstantInfo) : NameHashSet := Id.run do
  let mut names := expressionNames info.type {}
  if let some body := info.value? (allowOpaque := true) then
    return expressionNames body names
  match info with
  | .inductInfo val =>
    for name in val.all ++ val.ctors do
      names := names.insert name
  | .ctorInfo val => names := names.insert val.induct
  | .recInfo val =>
    for name in val.all do
      names := names.insert name
    for rule in val.rules do
      names := expressionNames rule.rhs (names.insert rule.ctor)
  | _ => pure ()
  return names

/-- Follow direct calls and partial applications in a retained original IR body. -/
private def irCalls (body : IR.FnBody) : Option NameHashSet := Id.run do
  let mut calls : NameHashSet := {}
  let mut pending := #[body]
  while let some next := pending.back? do
    pending := pending.pop
    match next with
    | .vdecl (e := expr) (b := tail) .. =>
      match expr with
      | .fap target _ | .pap target _ => calls := calls.insert target
      | .ap .. => return none
      | _ => pure ()
      pending := pending.push tail
    | .jdecl (v := value) (b := tail) .. => pending := pending.push value |>.push tail
    | .set (b := tail) .. | .setTag (b := tail) .. | .uset (b := tail) ..
    | .sset (b := tail) .. | .inc (b := tail) .. | .dec (b := tail) .. | .del (b := tail) .. =>
      pending := pending.push tail
    | .case (cs := alternatives) .. =>
      for branch in alternatives do
        pending := pending.push branch.body
    | .ret .. | .jmp .. | .unreachable => pure ()
  return some calls

/-- Read the exact IR record from the original owning module. -/
private def irDecl (env : Environment) (name : Name) : Option IR.Decl := do
  let index ← env.getModuleIdxFor? name
  let data ← env.header.moduleData[index.toNat]?
  guard data.isModule
  (IR.declMapExt.getModuleIREntries env index).binSearch
    (.extern name #[] default default) (fun a b => Name.quickLt a.name b.name)

/-- Gather the logical and actual execution uses or require evidence for an unknown use. -/
private def retainedUses (env : Environment) (roots : Array Root) (rewrites : NameHashSet) :
    Except (Name × String) NameHashSet := do
  let mut logical : NameHashSet := {}
  let mut executable : NameHashSet := {}
  let mut pending := #[]
  for root in roots do
    pending := pending.push (root.name, false)
    if let some info := env.find? root.name then
      match info with
      | .defnInfo _ | .opaqueInfo _ => pending := pending.push (root.name, true)
      | _ => pure ()
  for rewrite in rewrites.toArray do
    pending := pending.push (rewrite, false)
  let mut index := 0
  while index < pending.size do
    let (name, runtime) := pending[index]!
    index := index + 1
    if (if runtime then executable else logical).contains name then continue
    let some info := env.find? name | throw (name, "missing retained kernel declaration")
    let replacement := Compiler.getImplementedBy? env name
    if let some replacement := replacement then
      pending := pending.push (replacement, runtime)
    if runtime then
      executable := executable.insert name
      pending := pending.push (name, false)
      match irDecl env (replacement.getD name) with
      | some (.extern ..) => throw (name, "native execution contract required")
      | some (.fdecl (body := body) ..) =>
        let some calls := irCalls body | throw (name, "indirect callback closure required")
        for call in calls.toArray do
          pending := pending.push (call, true)
      | none =>
        unless replacement.isSome do
          throw (name, "missing actual IR definition")
    else
      logical := logical.insert name
      for dependency in (logicalNames info).toArray do
        pending := pending.push (dependency, false)
  return executable.fold (fun names name => names.insert name) logical

/-- Read first defining module names from the same environment as the declaration census. -/
private def owner? (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).map fun index => env.header.modules[index.toNat]!.module

/-- Index importers once from the loaded private module headers. -/
private def reverseImports (env : Environment) : NameMap (Array Name) := Id.run do
  let mut reverse : NameMap (Array Name) := {}
  for index in [:env.header.moduleData.size] do
    let name := env.header.modules[index]!.module
    for imported in env.header.moduleData[index]!.imports do
      reverse := reverse.alter imported.module fun old => some ((old.getD #[]).push name)
  return reverse

/-- Include an owner and its transitive importers, retaining their actual module identities. -/
private def importers (reverse : NameMap (Array Name)) (owner : Name) : NameHashSet := Id.run do
  let mut pending := #[owner]
  let mut seen : NameHashSet := {}
  while let some next := pending.back? do
    pending := pending.pop
    if seen.contains next then continue
    seen := seen.insert next
    pending := pending ++ (reverse.find? next).getD #[]
  return seen

/-- Require source attribution only when the selected retained scope reaches the source.

The returned requests give the original frontend both the complete kernel
census owned by the file and the names proved absent from the checked scope.
Engineering and completed-import failures require no frontend replay.
-/
private def sourceAttribution (env : Environment) (census : Inventory) (roots : Array Root) (selected : Array Name)
    (sources : System.FilePath) (completedPrefixes : Array Name) : IO (Array Attribution) := do
  let data ← IO.ofExcept <| (Json.parse (← IO.FS.readFile sources)).bind (·.getObjVal? "modules")
  let sources ← IO.ofExcept <| data.getObj?
  for name in selected do
    unless sources.contains name.toString do
      throw <| IO.userError s!"missing source scan for selected owner: {name}"
  let reverse := reverseImports env
  let mut claims := #[]
  for (label, row) in sources.toList do
    let some name := Syntax.decodeNameLit ("`" ++ label)
      | throw <| IO.userError s!"invalid source policy owner: {label}"
    let some index := census.indices.find? name | continue
    let source : Source ← IO.ofExcept <| fromJson? row
    if source.candidates.isEmpty then continue
    let scope := importers reverse name
    let matching := roots.filter fun root => scope.contains root.scanned
    let explicit := selected.contains name
    unless explicit || !matching.isEmpty do continue
    for candidate in source.candidates do
      if candidate.kind == "engineering" then
        throw <| IO.userError s!"{source.path}:{candidate.line}: {candidate.message}"
    let rewrites := census.rewrites.fold (fun result rewrite =>
      if (owner? env rewrite).any scope.contains then result.insert rewrite else result) ({} : NameHashSet)
    let retained ← match retainedUses env matching rewrites with
      | .ok retained => pure retained
      | .error (dependency, reason) =>
        throw <| IO.userError s!"{source.path}: incomplete retained source-role coverage for {dependency} ({reason})"
    let owners := retained.fold (fun result dependency =>
      match owner? env dependency with
      | some owner => result.insert owner
      | none => result) ({} : NameHashSet)
    unless explicit || owners.contains name do continue
    let completedRetained := owners.fold
      (fun seen owner => seen || completedPrefixes.any (·.isPrefixOf owner)) false
    let mut mathematics := #[]
    for candidate in source.candidates do
      if candidate.kind == "mathematics" then
        mathematics := mathematics.push candidate
      else unless candidate.kind == "import" && completedRetained do
        throw <| IO.userError s!"{source.path}:{candidate.line}: {candidate.message}"
    if mathematics.isEmpty then continue
    let matchingRoots := matching.foldl (fun acc root => acc.insert root.name) ({} : NameHashSet)
    let data := env.header.moduleData[index]!
    let mut owned := #[]
    let mut omitted := #[]
    for declaration in data.constNames do
      unless owner? env declaration == some name do continue
      owned := owned.push declaration.toString
      if retained.contains declaration || matchingRoots.contains declaration then continue
      let some info := env.find? declaration
        | throw <| IO.userError s!"missing original declaration: {declaration}"
      if !explicit || !auditRoot env census.rewrites info then
        omitted := omitted.push declaration.toString
    claims := claims.push ⟨label, source.path, source.sha256, mathematics, owned, omitted⟩
  return claims

/-- Audit one collision-free group and optionally retain its selected roots and closures. -/
private def run (request : Request) : IO UInt32 := do
  let assigned ← moduleNames "assigned" request.assigned
  let canonical ← moduleNames "canonical" request.canonical
  let support ← moduleNames "support" request.support
  if (assigned.isEmpty && canonical.isEmpty) || support.isEmpty then
    throw <| IO.userError "empty audit assignment or support"
  unless canonical.all support.contains do
    throw <| IO.userError "canonical audit owner missing from the required support"
  let some sysroot ← IO.getEnv "LEAN_SYSROOT"
    | throw <| IO.userError "missing checked LEAN_SYSROOT for axiom audit"
  initSearchPath sysroot
  let imports := assigned ++ support.filter (!assigned.contains ·)
  let env ← importModules (imports.map fun name => { module := name }) {}
    (plugins := #[]) (loadExts := false) (level := .private)
  let census := inventory env
  let (roots, counts, canonicalCount) ← select env census assigned canonical support
  unless canonical.isEmpty || canonicalCount > 0 do
    throw <| IO.userError "canonical audit has no mathematical roots"
  let (reverse, axioms) ← reachableAxioms env roots
  let closures := axiomClosures reverse axioms
  let failures := roots.filter fun root => closures.contains root.name
  if request.report then
    let path := request.result.addExtension "closures.jsonl"
    let output ← IO.FS.Handle.mk path .write
    for root in roots do
      output.putStrLn <| Json.compress <| Json.mkObj [
        ("kind", "root"), ("owner", toJson root.owner.toString),
        ("scanned_module", toJson root.scanned.toString), ("name", toJson root.name.toString),
        ("canonical", toJson root.canonical),
        ("axioms", toJson <| ((closures.find? root.name).getD #[]).map Name.toString)]
  if !failures.isEmpty then
    IO.eprintln s!"unexpected project axiom closures: {failures.size} declarations"
    for root in failures.extract 0 30 do
      let axioms := (closures.find? root.name).getD #[]
      IO.eprintln s!"  {root.scanned}: {root.name}: [{String.intercalate ", " (axioms.toList.map Name.toString)}]"
    return 1
  if let some sources := request.sources then
    let completedPrefixes ← moduleNames "completed-import policy" (request.completedPrefixes.getD #[])
    if completedPrefixes.isEmpty then
      throw <| IO.userError "empty completed-import policy"
    let claims ← sourceAttribution env census roots (assigned ++ canonical) sources completedPrefixes
    IO.FS.writeFile (request.result.addExtension "attribution.json") (toJson claims).compress
  let lines := counts.map fun (owner, count) => s!"project\t{owner}\t{count}\n"
  let lines := if canonical.isEmpty then lines else lines.push s!"canonical\t@canonical\t{canonicalCount}\n"
  IO.FS.writeFile request.result (String.join lines.toList)
  return 0

end Verification.ArtifactAudit

/-- Check retained axiom dependencies in the selected private build artifacts. -/
public def main (args : List String) : IO UInt32 := do
  let [request] := args
    | throw <| IO.userError "expected one artifact audit request file"
  Verification.ArtifactAudit.run (← IO.ofExcept <| (Json.parse (← IO.FS.readFile request)).bind fromJson?)
