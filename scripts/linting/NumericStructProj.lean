module

public meta import Lean.Elab.Command

/-!
# Numeric structure-projection linter

Disallows positional numeric projections (`.1`, `.2`, ...) on named `structure`
types, recommending the corresponding named field projection instead. Standard
positional wrapper types (`Prod`, `PProd`, `MProd`, `And`, `Iff`, `Subtype`,
`Sigma`, `PSigma`, `ULift`, `PLift`) remain allowed.
-/

meta section

open Lean Elab Command Linter

/-- Linter option prohibiting numeric projections (`.1`, `.2`, ...) on named `structure`s. -/
public register_option linter.style.numericStructProj : Bool := {
  defValue := false
  descr := "disallow numeric projections (.1, .2, ...) on named structures"
}

/-- Standard positional types where `.1`/`.2` projections are idiomatic. -/
private def allowedPositionalStructs : NameSet :=
  NameSet.ofList [
    ``Prod, ``PProd, ``MProd, ``And, ``Iff, ``Subtype, ``Sigma, ``PSigma, ``ULift, ``PLift
  ]

/-- Unwrap `set_option ... in` wrappers so declaration-scoped linter overrides apply. -/
private partial def withSetOptionIn (cmd : CommandElab) : CommandElab := fun stx => do
  if stx.getKind == ``Lean.Parser.Command.in then
    if stx[0].getKind == ``Lean.Parser.Command.set_option then
      let (opts, _) ← Elab.elabSetOption stx[0][1] stx[0][3]
      withScope (fun scope => { scope with opts }) do
        withSetOptionIn cmd stx[2]
    else
      withSetOptionIn cmd stx[2]
  else
    cmd stx

/-- Extract the projected structure name and zero-based constructor field index from an elaborated term. -/
private def projStructName? (env : Environment) (e : Expr) : Option (Name × Nat) :=
  match e with
  | .proj structName idx _ => some (structName, idx)
  | _ =>
    let fn := e.getAppFn
    if let .const fnName _ := fn then
      if let some info := env.getProjectionFnInfo? fnName then
        if let some (.ctorInfo cinfo) := env.find? info.ctorName then
          some (cinfo.induct, info.i)
        else none
      else none
    else none

/-- Match an original (non-synthetic) numeric projection `term.k` and return its field syntax and 1-based index. -/
private def numericProjField? (stx : Syntax) : Option (Syntax × Nat) :=
  if stx.isOfKind ``Lean.Parser.Term.proj && stx.getNumArgs == 3 then
    let fieldStx := stx.getArg 2
    if fieldStx.isOfKind `fieldIdx && fieldStx.getNumArgs == 1 then
      let atom := fieldStx.getArg 0
      if atom.getPos? (canonicalOnly := true) |>.isSome then
        match atom.getAtomVal.toNat? with
        | some idx => some (fieldStx, idx)
        | none => none
      else none
    else none
  else none

/-- Collect original numeric projections targeting non-positional `structure`s from an `InfoTree`. -/
private partial def collectTree (env : Environment) (span : Option (String.Pos.Raw × String.Pos.Raw)) (t : InfoTree)
    (acc : Array (String.Pos.Raw × Syntax × Nat × Name × Nat)) :
    Array (String.Pos.Raw × Syntax × Nat × Name × Nat) :=
  match t with
  | .context _ t' => collectTree env span t' acc
  | .node info children =>
    let acc := match info with
      | .ofTermInfo ti =>
        match numericProjField? ti.stx, projStructName? env ti.expr with
        | some (fieldStx, idx), some (structName, fieldIdx) =>
          match fieldStx.getPos? (canonicalOnly := true) with
          | some pos =>
            let inSpan := match span with
              | some (lo, hi) => lo ≤ pos && pos < hi
              | none => true
            if inSpan && isStructure env structName && !allowedPositionalStructs.contains structName then
              acc.push (pos, ti.stx, idx, structName, fieldIdx)
            else acc
          | none => acc
        | _, _ => acc
      | _ => acc
    children.foldl (fun a c => collectTree env span c a) acc
  | .hole _ => acc

/-- Disallow numeric `.1`, `.2`, ... projections on named `structure` types. -/
public def numericStructProjLinter : Linter where
  run := withSetOptionIn fun cmdStx => do
    unless getLinterValue linter.style.numericStructProj (← getLinterOptions) do
      return
    if (← MonadState.get).messages.hasErrors then
      return
    let env ← getEnv
    let trees ← getInfoTrees
    let span := match cmdStx.getPos? (canonicalOnly := true), cmdStx.getTailPos? (canonicalOnly := true) with
      | some lo, some hi => some (lo, hi)
      | _, _ => none
    let mut findings : Array (String.Pos.Raw × Syntax × Nat × Name × Nat) := #[]
    let mut seen : Std.HashSet String.Pos.Raw := {}
    for tree in trees do
      for item@(pos, _, _, _, _) in collectTree env span tree #[] do
        if !seen.contains pos then
          seen := seen.insert pos
          findings := findings.push item
    for (_, stx, idx, structName, fieldIdx) in findings do
      let displayName := privateToUserName structName
      let fields := getStructureFields env structName
      let suggestion := match fields[fieldIdx]? with
        | some fname => m!"; use named field '.{fname}' instead"
        | none => m!"; use a named field projection instead"
      Linter.logLint linter.style.numericStructProj stx
        m!"numeric projection '.{idx}' on structure '{displayName}'{suggestion}"

initialize addLinter numericStructProjLinter
