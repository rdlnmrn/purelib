module

-- Compile the original checker, including its retained private helpers.
import all Lake.CLI.BuiltinLint
import all Lake.CLI.Shake

/-- Return true if a declaration name contains a compiler-generated `_proof_` component
abstracted from an inline proof inside an exported `@[expose]` definition body. -/
private def hasProofComponent : Lean.Name → Bool
  | .str p s => s.startsWith "_proof_" || hasProofComponent p
  | .num p _ => hasProofComponent p
  | .anonymous => false

/-- Collapse all four `NeedsKind` bitsets into a single set of module indices. -/
private def allNeedBits (n : Lake.Shake.Needs) : Nat :=
  (n.get .pub).toNat ||| (n.get .priv).toNat ||| (n.get .metaPub).toNat ||| (n.get .metaPriv).toNat

/-- Return true if source contains top-level anonymous `example` or `#check` commands whose
references are not persisted to `.olean` constants. -/
private def hasAnonymousExampleOrCheck (src : String) : Bool :=
  (src.splitOn "\n").any fun line =>
    let t := line.trimAsciiStart
    let t := if t.startsWith "private " then (t.drop 8).trimAsciiStart
             else if t.startsWith "protected " then (t.drop 10).trimAsciiStart
             else t
    t.startsWith "example " || t.startsWith "example:" || t.startsWith "example(" ||
      t.startsWith "example{" || t.startsWith "example[" || t == "example" ||
      t.startsWith "#check " || t.startsWith "#check_failure "

/-- Compute unused private imports and private-only `public import`s of `mod` using `env` loaded at
exported level (with `mod` itself loaded at `importAll` level) and `pubModData` loaded from `mod`'s
exported `.olean` so public-interface references are separated from private proofs and bodies. -/
private def findImportIssuesInEnv (env : Lean.Environment) (pubModData : Lean.ModuleData)
    (mod : Lean.Name) (prelude? : Option Lean.Syntax)
    (entries : Array (Lean.TSyntax ``Lean.Parser.Module.«import» × Lean.Import × Bool))
    (isPrivateCandidate : Lean.Import → Bool → Bool)
    (isPublicCandidate : Lean.Import → Bool → Bool) :
    IO (Array (Lean.TSyntax ``Lean.Parser.Module.«import» × Lean.Import) ×
        Array (Lean.TSyntax ``Lean.Parser.Module.«import» × Lean.Import)) := do
  if env.header.moduleData.any (!·.isModule) then
    return (#[], #[])
  let some modIdx := env.getModuleIdx? mod
    | return (#[], #[])
  let is := Lean.indirectModUseExt.toEnvExtension.getState env
  let indirectModUses := (← Lean.indirectModUseExt.addImportedFn is.importedEntries { env := env, opts := {} }).2
  let numMods := env.header.moduleData.size
  let mut transDeps : Array Lake.Shake.Needs := Array.mkEmpty numMods
  let mut transImportAll : Array Nat := Array.mkEmpty numMods
  for i in 0...numMods do
    let m := env.header.moduleData[i]!
    let mut transImps := Lake.Shake.Needs.empty
    let mut allBits : Nat := 0
    for imp in m.imports do
      if let some (j : Nat) := env.getModuleIdx? imp.module then
        if j < transDeps.size then
          transImps := Lake.Shake.addTransitiveImps transImps imp j transDeps[j]!
          if imp.importAll then
            allBits := allBits ||| (1 <<< j) ||| transImportAll[j]!
    transDeps := transDeps.push transImps
    transImportAll := transImportAll.push allBits
  let modReachBits := allNeedBits transDeps[modIdx]!
  let visitExpr (e : Lean.Expr) (state : Nat × Std.HashMap Lean.Name Bool) :
      Nat × Std.HashMap Lean.Name Bool :=
    Lean.Expr.foldConsts e state fun ref (usedBits, reservedCache) => Id.run do
      let (isRes, reservedCache) := match reservedCache[ref]? with
        | some b => (b, reservedCache)
        | none =>
          let b := Lean.isReservedName env ref
          (b, reservedCache.insert ref b)
      if isRes then
        return (usedBits, reservedCache)
      let c := if ref.isStr && ref.getString!.startsWith "_simp_" then ref.getPrefix else ref
      let mut usedBits := usedBits
      if let some (j : Nat) := env.getModuleIdxFor? c then
        if j != modIdx then
          usedBits := usedBits ||| (1 <<< j)
          for (indMod : Nat) in indirectModUses[c]?.getD #[] do
            if modReachBits.testBit indMod then
              usedBits := usedBits ||| (1 <<< indMod)
      return (usedBits, reservedCache)
  let mut state : Nat × Std.HashMap Lean.Name Bool := (0, {})
  for ci in env.header.moduleData[modIdx]!.constants do
    state := visitExpr ci.type state
    if let some e := ci.value? (allowOpaque := true) then
      state := visitExpr e state
  let mut usedBits := state.1
  for use in Lean.getExtraModUses env modIdx do
    if let some (j : Nat) := env.getModuleIdx? use.module then
      usedBits := usedBits ||| (1 <<< j)
  for j in 0...numMods do
    if Lean.isExtraRevModUse env j then
      usedBits := usedBits ||| (1 <<< j)
  let mut pubConstNames : Std.HashSet Lean.Name := {}
  for ci in pubModData.constants do
    pubConstNames := pubConstNames.insert ci.name
  let mut localConsts : Std.HashMap Lean.Name Lean.ConstantInfo := {}
  for ci in env.header.moduleData[modIdx]!.constants do
    localConsts := localConsts.insert ci.name ci
  let collectLocalAux (e : Lean.Expr) (acc : Array Lean.Name) : Array Lean.Name :=
    Lean.Expr.foldConsts e acc fun ref pending =>
      if !pubConstNames.contains ref && localConsts.contains ref then
        pending.push ref
      else
        pending
  let mut pubState : Nat × Std.HashMap Lean.Name Bool := (0, state.2)
  let mut auxPending : Array Lean.Name := #[]
  for ci in pubModData.constants do
    let fullCi := localConsts[ci.name]?.getD ci
    pubState := visitExpr fullCi.type pubState
    auxPending := collectLocalAux fullCi.type auxPending
    match ci with
    | .axiomInfo _ | .thmInfo _ =>
      if hasProofComponent ci.name then
        if let some e := fullCi.value? (allowOpaque := true) then
          pubState := visitExpr e pubState
          auxPending := collectLocalAux e auxPending
    | .defnInfo _ =>
      if let some e := fullCi.value? (allowOpaque := true) then
        pubState := visitExpr e pubState
        auxPending := collectLocalAux e auxPending
    | _ =>
      if let some e := ci.value? (allowOpaque := false) then
        pubState := visitExpr e pubState
        auxPending := collectLocalAux e auxPending
  let mut auxVisited : Std.HashSet Lean.Name := {}
  while !auxPending.isEmpty do
    let auxName := auxPending.back!
    auxPending := auxPending.pop
    if !auxVisited.contains auxName then
      auxVisited := auxVisited.insert auxName
      if let some ci := localConsts[auxName]? then
        pubState := visitExpr ci.type pubState
        auxPending := collectLocalAux ci.type auxPending
        if let some e := ci.value? (allowOpaque := true) then
          pubState := visitExpr e pubState
          auxPending := collectLocalAux e auxPending
  let mut pubUsedBits := pubState.1
  for use in Lean.getExtraModUses env modIdx do
    if use.isExported then
      if let some (j : Nat) := env.getModuleIdx? use.module then
        pubUsedBits := pubUsedBits ||| (1 <<< j)
  let initReachBits : Nat :=
    if prelude?.isNone then
      match env.getModuleIdx? `Init with
      | some j =>
        let initImp : Lean.Import := { module := `Init, isExported := true }
        allNeedBits (Lake.Shake.addTransitiveImps .empty initImp j transDeps[j]!)
      | none => 0
    else 0
  let pubInitReachBits : Nat :=
    if prelude?.isNone then
      match env.getModuleIdx? `Init with
      | some j =>
        let initImp : Lean.Import := { module := `Init, isExported := true }
        let n := Lake.Shake.addTransitiveImps .empty initImp j transDeps[j]!
        (n.get .pub).toNat ||| (n.get .metaPub).toNat
      | none => 0
    else 0
  let impReachBits (imp : Lean.Import) : Nat :=
    match env.getModuleIdx? imp.module with
    | some j =>
      allNeedBits (Lake.Shake.addTransitiveImps .empty imp j transDeps[j]!)
    | none => 0
  let pubImpReachBits (imp : Lean.Import) : Nat :=
    if imp.isExported then
      match env.getModuleIdx? imp.module with
      | some j =>
        let n := Lake.Shake.addTransitiveImps .empty imp j transDeps[j]!
        (n.get .pub).toNat ||| (n.get .metaPub).toNat
      | none => 0
    else 0
  let impAllReachBits (imp : Lean.Import) : Nat :=
    if imp.importAll then
      match env.getModuleIdx? imp.module with
      | some (j : Nat) => (1 <<< j) ||| transImportAll[j]!
      | none => 0
    else 0
  let mut kept := Array.replicate entries.size true
  let mut unused : Array (Lean.TSyntax ``Lean.Parser.Module.«import» × Lean.Import) := #[]
  for idx in 0...entries.size do
    let (impStx, imp, keep) := entries[idx]!
    if isPrivateCandidate imp keep then
      match env.getModuleIdx? imp.module with
      | none => pure ()
      | some j =>
        -- Keep any import whose module is directly used.
        if !usedBits.testBit j then
          let mut otherReach := initReachBits
          let mut otherAllReach : Nat := 0
          for k in 0...entries.size do
            if k != idx && kept[k]! then
              otherReach := otherReach ||| impReachBits entries[k]!.2.1
              if imp.importAll then
                otherAllReach := otherAllReach ||| impAllReachBits entries[k]!.2.1
          let myReach := impReachBits imp
          let coveredByMe := myReach &&& usedBits
          let solelyProvided := coveredByMe ^^^ (coveredByMe &&& otherReach)
          let allCoveredByMe := impAllReachBits imp &&& usedBits
          let solelyAllProvided := allCoveredByMe ^^^ (allCoveredByMe &&& otherAllReach)
          if solelyProvided == 0 && solelyAllProvided == 0 then
            kept := kept.set! idx false
            unused := unused.push (impStx, imp)
  let mut pubKept := Array.replicate entries.size true
  let mut privateOnlyPublic : Array (Lean.TSyntax ``Lean.Parser.Module.«import» × Lean.Import) := #[]
  if !pubModData.constants.isEmpty then
    for idx in 0...entries.size do
      let (impStx, imp, keep) := entries[idx]!
      if isPublicCandidate imp keep then
        match env.getModuleIdx? imp.module with
        | none => pure ()
        | some j =>
          -- Flag `public import`s that are directly used privately, never used publicly,
          -- and not the sole public provider of any transitive public-interface dependency.
          if usedBits.testBit j && !pubUsedBits.testBit j then
            let mut pubOtherReach := pubInitReachBits
            for k in 0...entries.size do
              if k != idx && pubKept[k]! then
                pubOtherReach := pubOtherReach ||| pubImpReachBits entries[k]!.2.1
            let pubMyReach := pubImpReachBits imp
            let pubCoveredByMe := pubMyReach &&& pubUsedBits
            let pubSolelyProvided := pubCoveredByMe ^^^ (pubCoveredByMe &&& pubOtherReach)
            if pubSolelyProvided == 0 then
              pubKept := pubKept.set! idx false
              privateOnlyPublic := privateOnlyPublic.push (impStx, imp)
  return (unused, privateOnlyPublic)

/-- Check explicit private imports (including `import all`) and private-only `public import`s of
one `module` file using an already-loaded environment where `mod` itself is loaded at `importAll`
level and `pubModData` holds its exported `.olean`. -/
private def checkUnusedImportsInEnv (sp : Lean.SearchPath) (env : Lean.Environment)
    (pubModData : Lean.ModuleData) (mod : Lean.Name) : IO Bool := do
  let header? ← (Lake.Shake.parseHeader sp mod).toBaseIO
  let .ok ⟨path, inputCtx, stx, _⟩ := header?
    | return false
  let (module?, prelude?, importStxs) := Lake.Shake.decodeHeader stx
  if module?.isNone then
    return false
  if module?.any (·.raw.getTrailing?.any (·.toString.contains "shake: keep-all")) then
    return false
  let src := inputCtx.inputString
  if hasAnonymousExampleOrCheck src then
    return false
  let hasMetaEval := src.contains "#guard" || src.contains "#eval"
  let entries := importStxs.map fun impStx =>
    let imp := Lake.Shake.decodeImport impStx
    let keep := impStx.raw.getTrailing?.any (·.toString.contains "shake: keep")
    (impStx, imp, keep)
  let isPrivateCandidate (imp : Lean.Import) (keep : Bool) : Bool :=
    !imp.isExported && !keep && !(hasMetaEval && imp.isMeta)
  let isPublicCandidate (imp : Lean.Import) (keep : Bool) : Bool :=
    imp.isExported && !imp.isMeta && !imp.importAll && !keep
  if !entries.any (fun (_, imp, keep) => isPrivateCandidate imp keep || isPublicCandidate imp keep) then
    return false
  let (unused, privateOnlyPublic) ←
    findImportIssuesInEnv env pubModData mod prelude? entries isPrivateCandidate isPublicCandidate
  for (impStx, imp) in unused do
    let pos := inputCtx.fileMap.toPosition (impStx.raw.getPos?.getD 0)
    IO.println s!"{path}:{pos.line}:{pos.column + 1}: error: unused import '{imp.module}' [linter.unusedImports]"
  for (impStx, imp) in privateOnlyPublic do
    let pos := inputCtx.fileMap.toPosition (impStx.raw.getPos?.getD 0)
    IO.println s!"{path}:{pos.line}:{pos.column + 1}: error: public import '{imp.module}' is only used privately; use 'import {imp.module}' [linter.privateOnlyPublicImport]"
  return !unused.isEmpty || !privateOnlyPublic.isEmpty

/-- Maximum directly nested `Sigma`/`PSigma` depth inside a structure field's type combinators
(walking type-level `Sigma`/`PSigma`/`Prod`/`PProd`/`MProd`/`Sum`/`List`/`Array`/`Option`/`PLift`/`ULift`/`Subtype`
and `let`-bodies, without traversing into value/proof term arguments). -/
private partial def typeSigmaNesting (insideSigma : Bool) (e : Lean.Expr) : Nat :=
  let e := e.consumeMData
  match e with
  | .forallE _ _ b _ =>
    if insideSigma then 0 else typeSigmaNesting false b
  | .letE _ _ _ b _ =>
    typeSigmaNesting insideSigma b
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const n _ =>
      if n == `Sigma || n == `PSigma then
        let bodyMax := match args.back? with
          | some (.lam _ _ body _) => typeSigmaNesting true body
          | some a => typeSigmaNesting true a
          | none => 0
        1 + bodyMax
      else if n == `Prod || n == `PProd || n == `MProd || n == `Sum then
        args.foldl (fun acc a => max acc (typeSigmaNesting insideSigma a)) 0
      else if n == `List || n == `Array || n == `Option || n == `PLift || n == `ULift then
        match args.back? with
        | some a => typeSigmaNesting insideSigma a
        | none => 0
      else if n == `Subtype then
        match args[0]? with
        | some a => typeSigmaNesting insideSigma a
        | none => 0
      else 0
    | _ => 0
  | _ => 0

/-- Count right-associated top-level `Prod`/`PProd`/`MProd` factors of a field type. -/
private partial def topProdFactors (e : Lean.Expr) : Nat :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const n _ =>
    if n == `Prod || n == `PProd || n == `MProd then
      let args := e.getAppArgs
      if args.size == 2 then
        1 + topProdFactors args[1]!
      else 1
    else 1
  | _ => 1

/-- Drop `numParams` leading `forallE` binders and collect the remaining field binders `(name, type)`. -/
private def collectFieldBinders (numParams : Nat) (e : Lean.Expr) : Array (Lean.Name × Lean.Expr) :=
  let rec dropParams : Nat → Lean.Expr → Lean.Expr
    | 0, e => e
    | k + 1, .forallE _ _ b _ => dropParams k b
    | _, e => e
  let rec collect (e : Lean.Expr) (acc : Array (Lean.Name × Lean.Expr)) : Array (Lean.Name × Lean.Expr) :=
    match e with
    | .forallE n t b _ => collect b (acc.push (n, t))
    | _ => acc
  collect (dropParams numParams e) #[]

/-- Extract the shared stem after a symmetric SoA prefix (`leftFoo` / `left_foo` -> `some "Foo"` / `some "foo"`). -/
private def prefixStem (pfx fname : String) : Option String :=
  if fname.startsWith pfx && fname.length > pfx.length then
    let tail := (fname.drop pfx.length).toString
    match tail.toList with
    | c :: rest =>
      if c == '_' then
        if rest.isEmpty then none else some (String.ofList rest)
      else if c.isUpper then
        some tail
      else
        none
    | [] => none
  else
    none

/-- Score one symmetric prefix family (`left/right`, `first/second/third`, ...) on a structure's field names. -/
private def pairedPrefixScore (fieldNames : Array String) (prefixes : Array String) : Nat := Id.run do
  let mut stemCounts : Std.HashMap String Nat := {}
  for pfx in prefixes do
    let mut stems : Std.HashSet String := {}
    for fname in fieldNames do
      if let some st := prefixStem pfx fname then
        stems := stems.insert st
    for st in stems do
      stemCounts := stemCounts.insert st (stemCounts.getD st 0 + 1)
  let mut matchedStems : Nat := 0
  let mut totalMatched : Nat := 0
  for (_, cnt) in stemCounts do
    if cnt ≥ 2 then
      matchedStems := matchedStems + 1
      totalMatched := totalMatched + cnt
  let minStems := if prefixes.size == 2 then 3 else 2
  return if matchedStems ≥ minStems && totalMatched ≥ 6 then totalMatched else 0

/-- Score numbered parallel fields (`x0`, `x1`, `x2`, `x3`, ...) on a structure's field names. -/
private def numberedFamilyScore (fieldNames : Array String) : Nat := Id.run do
  let mut groups : Std.HashMap String (Std.HashSet String) := {}
  for fname in fieldNames do
    let rev := fname.toList.reverse
    let digitsRev := rev.takeWhile Char.isDigit
    let baseRev := rev.dropWhile Char.isDigit
    if !digitsRev.isEmpty && !baseRev.isEmpty then
      let base := String.ofList baseRev.reverse
      let digits := String.ofList digitsRev.reverse
      let prev := groups.getD base {}
      groups := groups.insert base (prev.insert digits)
  let mut best : Nat := 0
  for (_, ds) in groups do
    if ds.size > best then
      best := ds.size
  return if best ≥ 4 then best else 0

/-- Symmetric prefix families checked for SoA parallel-field clusters. -/
private def symmetricPrefixFamilies : Array (Array String) :=
  #[#["left", "right"], #["lower", "upper"], #["lo", "hi"], #["num", "den"],
    #["min", "max"], #["source", "target"], #["src", "dst"], #["before", "after"],
    #["inner", "outer"], #["start", "end"], #["prev", "next"], #["head", "tail"],
    #["top", "bottom"], #["old", "new"], #["pos", "neg"], #["re", "im"],
    #["first", "second", "third"]]

/-- Count parallel SoA fields in a structure's field-name array (0 when below threshold). -/
private def soaParallelCount (fieldNames : Array String) : Nat :=
  symmetricPrefixFamilies.foldl (fun best pfxs => max best (pairedPrefixScore fieldNames pfxs))
    (numberedFamilyScore fieldNames)

/-- Count `*_original` / `*Original` parent-copying witness fields in a structure's field-name array. -/
private def originalWitnessCount (fieldNames : Array String) : Nat :=
  fieldNames.foldl (fun acc fn =>
    if fn != "original" && (fn.endsWith "_original" || fn.endsWith "Original") then acc + 1 else acc) 0

/-- Count exact `(x, x_eq/xEq/x_spec)` uncached value+equality pairs in a structure's field-name array. -/
private def uncachedEqPairCount (fieldNames : Array String) : Nat := Id.run do
  let mut fset : Std.HashSet String := {}
  for fn in fieldNames do
    fset := fset.insert fn
  let mut acc : Nat := 0
  for fn in fieldNames do
    if fset.contains (fn ++ "_eq") || fset.contains (fn ++ "Eq") || fset.contains (fn ++ "_spec") then
      acc := acc + 1
  return acc

/-- Check semantic structure shape invariants on every non-class `structure` declared in `mod`:
own field count (`≤ 10`), `*_original` witnesses (`≤ 3`), no SoA parallel-field clusters (`≤ 3`),
uncached `(x, x_eq/xEq/x_spec)` pairs (`≤ 3`), flattened total fields across `extends` parents (`≤ 12`),
no nested `Sigma`/`PSigma` (`≤ 1` level), and no wide top-level anonymous `Prod`/`PProd`/`MProd` (`≤ 3` factors)
in field types. -/
private def checkStructureSemanticsInEnv (env : Lean.Environment) (mod : Lean.Name) : IO Bool := do
  let some modIdx := env.getModuleIdx? mod
    | return false
  let mut classNames : Std.HashSet Lean.Name := {}
  for entry in Lean.classExtension.getModuleEntries env modIdx do
    classNames := classNames.insert entry.name
  let mut failed := false
  for ci in env.header.moduleData[modIdx]!.constants do
    let .inductInfo iv := ci | continue
    if classNames.contains iv.name then continue
    let some si := Lean.getStructureInfo? env iv.name | continue
    let displayName := Lean.privateToUserName iv.name
    let ownFields : Array String := si.fieldInfo.filter (·.subobject?.isNone) |>.map (·.fieldName.toString)
    if ownFields.size > 10 then
      IO.println s!"{mod}: error: structure '{displayName}' has {ownFields.size} own fields (limit 10); decompose into compact named sub-records [linter.structureFields]"
      failed := true
    let origCount := originalWitnessCount ownFields
    if origCount > 3 then
      IO.println s!"{mod}: error: structure '{displayName}' has {origCount} '*_original' witness fields (limit 3); reference the parent owner directly instead of copying fields [linter.structureOriginalWitnesses]"
      failed := true
    let soaCount := soaParallelCount ownFields
    if soaCount > 3 then
      IO.println s!"{mod}: error: structure '{displayName}' has {soaCount} parallel SoA fields (limit 3); group into named AoS sub-records or Fin-indexed families [linter.structureSoA]"
      failed := true
    let uncachedCount := uncachedEqPairCount ownFields
    if uncachedCount > 3 then
      IO.println s!"{mod}: error: structure '{displayName}' has {uncachedCount} uncached '(x, x_eq)' pairs (limit 3); pair cached values with 'Purelib.Data.Cached' or a separate 'Prop' laws bundle [linter.structureUncachedEqPairs]"
      failed := true
    if !si.parentInfo.isEmpty then
      let flat := Lean.getStructureFieldsFlattened env iv.name (includeSubobjectFields := false)
      if flat.size > 12 then
        IO.println s!"{mod}: error: structure '{displayName}' extends parent(s) to {flat.size} total flattened fields (limit 12); prefer explicit composition fields over wide 'extends' [linter.structureExtendsTotalFields]"
        failed := true
    if let some ctorName := iv.ctors[0]? then
      if let some (.ctorInfo ctorInfo) := env.find? ctorName then
        for (fieldName, fieldType) in collectFieldBinders iv.numParams ctorInfo.type do
          let sigmaDepth := typeSigmaNesting false fieldType
          if sigmaDepth > 1 then
            IO.println s!"{mod}: error: structure '{displayName}' field '{fieldName}' nests {sigmaDepth} 'Sigma'/'PSigma' levels (limit 1); replace with a nominal 'structure' [linter.structureNestedSigmaField]"
            failed := true
          let prodFactors := topProdFactors fieldType
          if prodFactors > 3 then
            IO.println s!"{mod}: error: structure '{displayName}' field '{fieldName}' has {prodFactors} anonymous 'Prod' factors (limit 3); replace with a nominal 'structure' [linter.structureWideProdField]"
            failed := true
  return failed

/-- Run persisted text lints, unused-import checks, semantic structure checks, and detect whether
`mod` requires full environment-linter or deferred-docstring execution, all in one lightweight
`loadExts := false` environment load. -/
private def runFastModuleChecks (sp : Lean.SearchPath) (env : Lean.Environment)
    (pubModData : Lean.ModuleData) (mod : Lean.Name) : IO (Bool × Bool × Bool) := do
  let mut anyFailed := false
  let some modIdx := env.getModuleIdx? mod
    | return (false, true, true)
  let textEntries := Lean.Linter.lintLogExt.getModuleEntries env modIdx
  if !textEntries.isEmpty then
    IO.println s!"-- Text linter diagnostics in {mod}:"
    for e in textEntries do
      IO.print e.message.toString
    anyFailed := true
  let unusedFailed ← checkUnusedImportsInEnv sp env pubModData mod
  anyFailed := anyFailed || unusedFailed
  let structFailed ← checkStructureSemanticsInEnv env mod
  anyFailed := anyFailed || structFailed
  let hasEnvLinters :=
    (Lean.Linter.EnvLinter.envLinterExt.toEnvExtension.getState env).importedEntries.any (!·.isEmpty)
  let hasDeferred := !(Lean.Doc.deferredCheckExt.getModuleEntries env modIdx).isEmpty
  return (anyFailed, hasEnvLinters, hasDeferred)

/-- Run Lake's full `EnvLinter` and deferred docstring checks on `mod` (only invoked when
`mod` is non-module, registers env linters, or has deferred docstring checks). -/
private unsafe def runFullEnvChecks (sp : Lean.SearchPath) (mod : Lean.Name)
    (isModule runText runEnv runDeferred : Bool) : IO Bool := do
  Lean.enableInitializersExecution
  let level := if isModule then Lean.OLeanLevel.server else Lean.OLeanLevel.private
  let env ← Lean.importModules #[{ module := mod }, { module := `Lean.Linter.EnvLinter }] {}
    (trustLevel := 1024) (loadExts := true) (level := level)
  let linterOpts : Lean.Linter.LinterOptions := {
    toOptions := {}
    linterSets := (Lean.Linter.linterSetsExt.getState env).merged
  }
  let lintArgs : Lake.BuiltinLint.Args := { mods := #[mod] }
  let mut anyFailed := false
  if runText then
    match ← Lake.BuiltinLint.runTextLinters lintArgs linterOpts env mod with
    | .reported failed => anyFailed := anyFailed || failed
    | _ => pure ()
  if runEnv then
    let (envFailed, _) ← Lean.Core.CoreM.toIO (ctx := { fileName := "", fileMap := default }) (s := { env }) do
      let decls := match env.getModuleIdx? mod with
        | some modIdx => env.header.moduleData[modIdx]!.constNames
        | none => #[]
      let linters ← Lean.Linter.EnvLinter.getEnvLinters none
      if linters.isEmpty then
        return false
      let results ← Lean.Linter.EnvLinter.lintCore decls linters
      let failed := results.any (!·.2.isEmpty)
      if failed then
        let fmtResults ←
          Lean.Linter.EnvLinter.formatLinterResults results decls
            (groupByFilename := true) (useErrorFormat := true)
            s!"in {mod}" linters.size
        IO.print (← fmtResults.toString)
      return failed
    anyFailed := anyFailed || envFailed
  if runDeferred then
    let mut skipMods : Lean.NameSet := {}
    for m in env.header.moduleNames do
      if m != mod then
        skipMods := skipMods.insert m
    let deferred ← Lake.BuiltinLint.runDeferredChecks lintArgs linterOpts sp env mod.getRoot skipMods
    match deferred.outcome with
    | .reported failed => anyFailed := anyFailed || failed
    | _ => pure ()
  return anyFailed

/-- Populate `.olean`-only `ImportArtifacts` entries for sysroot modules under `dir` so
`importModulesCore` avoids probing `LEAN_PATH` and skips unused `.olean.server`, `.olean.private`,
`.ir.sig` and `.ir` files for upstream `Init`/`Std`/`Lean` modules. -/
private partial def addSysrootOLeans (dir : System.FilePath) (prefixName : Lean.Name)
    (arts : Lean.NameMap Lean.ImportArtifacts) : IO (Lean.NameMap Lean.ImportArtifacts) := do
  let mut arts := arts
  for entry in ← dir.readDir do
    let fn := entry.fileName
    if fn.endsWith ".olean" then
      let stem := (fn.dropEnd 6).toString
      let modName := prefixName.str stem
      if !arts.contains modName then
        arts := arts.insert modName (Lean.ImportArtifacts.ofArrays #[#[entry.path], #[]])
    else if !fn.contains '.' then
      if ← entry.path.isDir then
        arts ← addSysrootOLeans entry.path (prefixName.str fn) arts
  return arts

/-- Build minimal `ImportArtifacts` for fast module checks: strip IR from all `setup.json` entries,
keep `mod`'s own private `.olean` parts, and restrict upstream sysroot modules to `.olean` alone
unless `mod` itself performs an `import all` into the sysroot. -/
private def buildFastImportArts (sysroot : System.FilePath) (mod : Lean.Name)
    (modFile : System.FilePath) (modData : Lean.ModuleData)
    (setupPath? : Option System.FilePath) : IO (Lean.NameMap Lean.ImportArtifacts) := do
  let mut arts : Lean.NameMap Lean.ImportArtifacts := {}
  if let some setupPath := setupPath? then
    if ← setupPath.pathExists then
      let setup ← Lean.ModuleSetup.load setupPath
      for (m, a) in setup.importArts do
        let oleans := a.toArrays[0]?.getD #[]
        arts := arts.insert m (Lean.ImportArtifacts.ofArrays #[oleans, #[]])
  let hasSysrootImportAll := modData.imports.any fun i => i.importAll && !arts.contains i.module
  if !hasSysrootImportAll then
    let libDir := sysroot / "lib" / "lean"
    for root in #["Init", "Std", "Lean"] do
      let rootOlean := libDir / s!"{root}.olean"
      let rootName := Lean.Name.mkSimple root
      if !arts.contains rootName then
        if ← rootOlean.pathExists then
          arts := arts.insert rootName (Lean.ImportArtifacts.ofArrays #[#[rootOlean], #[]])
      let subDir := libDir / root
      if ← subDir.isDir then
        arts ← addSysrootOLeans subDir rootName arts
  let sFile := Lean.OLeanLevel.server.adjustFileName modFile
  let pFile := Lean.OLeanLevel.private.adjustFileName modFile
  arts := arts.insert mod (Lean.ImportArtifacts.ofArrays #[#[modFile, sFile, pFile], #[]])
  return arts

/-- Run Lake's builtin text, environment, deferred and unused-import checks on one module,
staying silent on pass. -/
private unsafe def runQuiet (sysroot : System.FilePath) (mod : Lean.Name)
    (setupPath? : Option System.FilePath) : IO UInt32 := do
  let sp ← Lean.getSrcSearchPath
  let modFile ← Lean.findOLean mod
  let (modData, region) ← Lean.readModuleData modFile
  let isModule ← Lake.BuiltinLint.getIsModule modData
  if !isModule then
    region.free
    let failed ← runFullEnvChecks sp mod false true true true
    return if failed then 1 else 0
  let arts ← buildFastImportArts sysroot mod modFile modData setupPath?
  let rootImp : Lean.Import := { module := mod, importAll := true, isExported := true }
  let (_, impState) ← Lean.importModulesCore #[rootImp]
    (globalLevel := .exported) (arts := arts) (isExported := true) (loadIRSig := true) |>.run
  let env ← Lean.finalizeImport impState (isModule := true) #[rootImp] {}
    (leakEnv := false) (loadExts := false) (level := .exported) (loadIRSig := true)
  let (anyFailed, hasEnvLinters, hasDeferred) ← runFastModuleChecks sp env modData mod
  region.free
  let mut failed := anyFailed
  if hasEnvLinters || hasDeferred then
    env.freeRegions
    let fullFailed ← runFullEnvChecks sp mod true false hasEnvLinters hasDeferred
    failed := failed || fullFailed
  return if failed then 1 else 0

/-- Run Lake's builtin checker on exactly one already built module. -/
public unsafe def main (args : List String) : IO UInt32 := do
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot
  match args with
  | [modName] => runQuiet sysroot modName.toName none
  | [modName, setupPath] => runQuiet sysroot modName.toName (some setupPath)
  | _ =>
    IO.eprintln "builtin lint worker requires a module name and optional setup.json path"
    return 1
