module

-- Compile the original checker, including its retained private helpers.
import all Lake.CLI.BuiltinLint
import all Lake.CLI.Shake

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

/-- Compute unused candidate imports of `mod` using `env` loaded at exported level (with `mod`
itself loaded at `importAll` level so its private proofs and `extraModUses` are visible without
loading upstream `.olean.private` files or scanning all imported constants for reserved names). -/
private def findUnusedImportsInEnv (env : Lean.Environment) (mod : Lean.Name)
    (prelude? : Option Lean.Syntax)
    (entries : Array (Lean.TSyntax ``Lean.Parser.Module.«import» × Lean.Import × Bool))
    (isCandidate : Lean.Import → Bool → Bool) :
    IO (Array (Lean.TSyntax ``Lean.Parser.Module.«import» × Lean.Import)) := do
  if env.header.moduleData.any (!·.isModule) then
    return #[]
  let some modIdx := env.getModuleIdx? mod
    | return #[]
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
  let initReachBits : Nat :=
    if prelude?.isNone then
      match env.getModuleIdx? `Init with
      | some j =>
        let initImp : Lean.Import := { module := `Init, isExported := true }
        allNeedBits (Lake.Shake.addTransitiveImps .empty initImp j transDeps[j]!)
      | none => 0
    else 0
  let impReachBits (imp : Lean.Import) : Nat :=
    match env.getModuleIdx? imp.module with
    | some j =>
      allNeedBits (Lake.Shake.addTransitiveImps .empty imp j transDeps[j]!)
    | none => 0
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
    if isCandidate imp keep then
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
  return unused

/-- Check explicit private imports (including `import all`) of one `module` file using an
already-loaded environment where `mod` itself is loaded at `importAll` level. -/
private def checkUnusedImportsInEnv (sp : Lean.SearchPath) (env : Lean.Environment)
    (mod : Lean.Name) : IO Bool := do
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
  let isCandidate (imp : Lean.Import) (keep : Bool) : Bool :=
    !imp.isExported && !keep && !(hasMetaEval && imp.isMeta)
  if !entries.any (fun (_, imp, keep) => isCandidate imp keep) then
    return false
  let unused ← findUnusedImportsInEnv env mod prelude? entries isCandidate
  for (impStx, imp) in unused do
    let pos := inputCtx.fileMap.toPosition (impStx.raw.getPos?.getD 0)
    IO.println s!"{path}:{pos.line}:{pos.column + 1}: error: unused import '{imp.module}' [linter.unusedImports]"
  return !unused.isEmpty

/-- Run persisted text lints, unused-import checks, and detect whether `mod` requires full
environment-linter or deferred-docstring execution, all in one lightweight `loadExts := false`
environment load. -/
private def runFastModuleChecks (sp : Lean.SearchPath) (env : Lean.Environment)
    (mod : Lean.Name) : IO (Bool × Bool × Bool) := do
  let mut anyFailed := false
  let some modIdx := env.getModuleIdx? mod
    | return (false, true, true)
  let textEntries := Lean.Linter.lintLogExt.getModuleEntries env modIdx
  if !textEntries.isEmpty then
    IO.println s!"-- Text linter diagnostics in {mod}:"
    for e in textEntries do
      IO.print e.message.toString
    anyFailed := true
  let unusedFailed ← checkUnusedImportsInEnv sp env mod
  anyFailed := anyFailed || unusedFailed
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
  region.free
  let rootImp : Lean.Import := { module := mod, importAll := true, isExported := true }
  let (_, impState) ← Lean.importModulesCore #[rootImp]
    (globalLevel := .exported) (arts := arts) (isExported := true) (loadIRSig := true) |>.run
  let env ← Lean.finalizeImport impState (isModule := true) #[rootImp] {}
    (leakEnv := false) (loadExts := false) (level := .exported) (loadIRSig := true)
  let (anyFailed, hasEnvLinters, hasDeferred) ← runFastModuleChecks sp env mod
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
