module

public import Purelib.Riemann.RootContinuation.CoherentRoot.Reambient.Family
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite owner maps from the retained cross-ambient assignment attempts. -/

public section

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Reambient

open Purelib
open Purelib.Data
open Purelib.RootIsolation

/-- Read the selected target owner from an actual successful assignment attempt. -/
@[expose] def assignedOwner {polynomial : GaussianPolynomial} {ambient target : Geometry.Rational.Box}
    {input : FTA.Squarefree.Input polynomial} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {count : Nat} {output : Exact.Basic.Output polynomial target count}
    {cache : Family output.tracks} {epsilon : Rat.Fraction.Rational} {positive : 0 < epsilon} :
    FamilyAttempt input root output cache positive → Option (Fin output.tracks.length)
  | .notFitted _ _ => none
  | .unsupported _ _ _ _ => none
  | .assigned _ _ _ _ assignment => some assignment.selected.selection.owner

set_option genInjectivity false in
/-- A complete map or an unresolved entry of the same retained assignment cache.

The successful function reads an owner for every original source index and
its equation refers to the cached attempt. Failure retains a source index whose
actual attempt has no assigned owner.
-/
inductive OwnerMapAttempt {polynomial : GaussianPolynomial} {ambient target : Geometry.Rational.Box}
    {input : FTA.Squarefree.Input polynomial} {count : Nat} {output : Exact.Basic.Output polynomial target count}
    {cache : Family output.tracks} {epsilon : Rat.Fraction.Rational} {positive : 0 < epsilon}
    {tracks : List (WindingOneTrack polynomial ambient)} {roots : Family tracks}
    (attempts : AttemptCache input output cache positive roots) where
  /-- Every original source index has the retained successful target owner. -/
  | complete (owner : Fin tracks.length → Fin output.tracks.length)
      (readback : ∀ index, assignedOwner (attempts.get index) = some (owner index))
  /-- This original source index retains an unsuccessful finite attempt. -/
  | unresolved (index : Fin tracks.length) (failure : assignedOwner (attempts.get index) = none)

constructive_injectivity OwnerMapAttempt

/-- Assemble a total owner map exactly when every retained attempt is assigned. -/
@[expose] def ownerMap {polynomial : GaussianPolynomial} {ambient target : Geometry.Rational.Box}
    {input : FTA.Squarefree.Input polynomial} {count : Nat} {output : Exact.Basic.Output polynomial target count}
    {cache : Family output.tracks} {epsilon : Rat.Fraction.Rational} {positive : 0 < epsilon} :
    {tracks : List (WindingOneTrack polynomial ambient)} → {roots : Family tracks} →
      (attempts : AttemptCache input output cache positive roots) → OwnerMapAttempt attempts
  | [], _, .nil => .complete Fin.elim0 (fun index => Fin.elim0 index)
  | _ :: _, _, .cons first rest =>
    match first with
    | .notFitted _ _ => .unresolved 0 rfl
    | .unsupported _ _ _ _ => .unresolved 0 rfl
    | .assigned _ _ _ _ assignment =>
      match ownerMap rest with
      | .unresolved index failure => .unresolved index.succ failure
      | .complete owner readback =>
        .complete (Fin.cases assignment.selected.selection.owner owner) (by
          intro index
          refine Fin.cases ?_ (fun next => ?_) index
          · rfl
          · exact readback next)

/-- Equal successful cached owners come from the same separated source track.

Both selected indices are read from the retained attempts. The source
partition's separation supplies injectivity, independently of any count.
-/
theorem assignedOwner_injective {polynomial : GaussianPolynomial}
    {ambient target : Geometry.Rational.Box} {input : FTA.Squarefree.Input polynomial}
    {sourceCount targetCount : Nat} (source : Exact.Basic.Output polynomial ambient sourceCount)
    (roots : Family source.tracks) (output : Exact.Basic.Output polynomial target targetCount)
    (cache : Family output.tracks) {epsilon : Rat.Fraction.Rational} {positive : 0 < epsilon}
    (attempts : AttemptCache input output cache positive roots)
    (left right : Fin source.tracks.length) (selected : Fin output.tracks.length)
    (leftOwner : assignedOwner (attempts.get left) = some selected)
    (rightOwner : assignedOwner (attempts.get right) = some selected) : left = right := by
  cases leftResult : attempts.get left with
  | notFitted _ _ =>
    rw [leftResult] at leftOwner
    cases leftOwner
  | unsupported _ _ _ _ =>
    rw [leftResult] at leftOwner
    cases leftOwner
  | assigned _ _ _ _ leftAssignment =>
    cases rightResult : attempts.get right with
    | notFitted _ _ =>
      rw [rightResult] at rightOwner
      cases rightOwner
    | unsupported _ _ _ _ =>
      rw [rightResult] at rightOwner
      cases rightOwner
    | assigned _ _ _ _ rightAssignment =>
      have leftEq : leftAssignment.selected.selection.owner = selected := by
        rw [leftResult] at leftOwner
        exact Option.some.inj leftOwner
      have rightEq : rightAssignment.selected.selection.owner = selected := by
        rw [rightResult] at rightOwner
        exact Option.some.inj rightOwner
      exact assigned_owner_injective leftAssignment rightAssignment (leftEq.trans rightEq.symm)

/-- A completed cached map is injective on the original separated source partition. -/
theorem completeOwner_injective {polynomial : GaussianPolynomial}
    {ambient target : Geometry.Rational.Box} {input : FTA.Squarefree.Input polynomial}
    {sourceCount targetCount : Nat} (source : Exact.Basic.Output polynomial ambient sourceCount)
    (roots : Family source.tracks) (output : Exact.Basic.Output polynomial target targetCount)
    (cache : Family output.tracks) {epsilon : Rat.Fraction.Rational} {positive : 0 < epsilon}
    (attempts : AttemptCache input output cache positive roots)
    (owner : Fin source.tracks.length → Fin output.tracks.length)
    (readback : ∀ index, assignedOwner (attempts.get index) = some (owner index))
    {left right : Fin source.tracks.length} (same : owner left = owner right) : left = right := by
  apply assignedOwner_injective source roots output cache attempts left right (owner left) (readback left)
  rw [same]
  exact readback right

/-- A refined return assignment recovers the original completed-map index.

The return assignment concerns the exact target selected by the cached
forward attempt; root comparison and partition separation prove the result.
-/
theorem completeOwner_return {polynomial : GaussianPolynomial}
    {ambient target : Geometry.Rational.Box} {input : FTA.Squarefree.Input polynomial}
    {sourceCount targetCount : Nat} (source : Exact.Basic.Output polynomial ambient sourceCount)
    (roots : Family source.tracks) (output : Exact.Basic.Output polynomial target targetCount)
    (cache : Family output.tracks) {epsilon : Rat.Fraction.Rational} {positive : 0 < epsilon}
    (attempts : AttemptCache input output cache positive roots)
    (owner : Fin source.tracks.length → Fin output.tracks.length)
    (readback : ∀ index, assignedOwner (attempts.get index) = some (owner index))
    (index : Fin source.tracks.length)
    {current : State.WindingOne.Basic.WindingOneState polynomial target}
    (back : RefinedAssignment input (cache.get (owner index)) current source roots positive) :
    back.assignment.selected.selection.owner = index := by
  have found := readback index
  cases result : attempts.get index with
  | notFitted _ _ =>
    rw [result] at found
    cases found
  | unsupported _ _ _ _ =>
    rw [result] at found
    cases found
  | assigned _ _ _ _ forward =>
    have same : forward.selected.selection.owner = owner index := by
      rw [result] at found
      exact Option.some.inj found
    apply back.selected_eq_of_cached index
    have equivalent := forward.original_equivalent
    rw [same] at equivalent
    exact equivalent

end Purelib.Riemann.RootContinuation.CoherentRoot.Reambient
