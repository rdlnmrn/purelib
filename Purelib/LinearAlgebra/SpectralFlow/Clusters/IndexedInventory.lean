module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Classification
public import Purelib.RootIsolation.Exact.Ownership.Reambient

/-! Indexed access to the retained rectangle-attempt inventory. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Refinement.StrictInterior (refines)
open Purelib.RootIsolation.Exact.Ownership
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.RootIsolation
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition

/-- Decide equality of original result indices using their retained factor and degree coordinates. -/
def resultIndexDecidableEq {n : Nat} {piece : RawPiece n} {t : Rational}
    (result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩)) :
    DecidableEq (ResultIndex result) := by
  cases result with
  | zero _ => intro left; exact nomatch left
  | constant _ _ => intro left; exact nomatch left
  | positive _ _ _ _ =>
    intro left right
    apply decidable_of_iff (RootIndex.sameIndex left right = true)
    exact RootIndex.eq_of_sameIndex

/-- Select the original stored attempt at a requested result index.

The supplied list is the actual inventory. The returned occurrence retains
its bounded list position, whole stored entry, requested-index equality and
the search equation; selection does not run the rectangle scan again.
-/
def rectangleInventoryLookup {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t) (target : Box) (budget : Nat)
    (entries : List (IndexedRectangleAttempt spectrum target budget))
    (actual : entries = rectangleInventory spectrum target budget) (wanted : ResultIndex spectrum.result) :
    {selected : List.Search.Occurrence (fun entry => entry.1 = wanted) entries //
      List.Search.firstOccurrence (fun entry => entry.1 = wanted)
        (fun entry => resultIndexDecidableEq spectrum.result entry.1 wanted) entries = some selected} :=
  List.Search.firstAccepted (fun entry => entry.1 = wanted)
    (fun entry => resultIndexDecidableEq spectrum.result entry.1 wanted) entries (by
      rw [actual]
      exact rectangleInventory_covers spectrum target budget wanted)

/-- Read the selected attempt at the requested original index from its retained entry. -/
@[expose] def rectangleInventoryLookupScan {n : Nat} {piece : RawPiece n} {t : Rational}
    {spectrum : BoxSpectrum piece t} {target : Box} {budget : Nat}
    {entries : List (IndexedRectangleAttempt spectrum target budget)} {wanted : ResultIndex spectrum.result}
    (selected : List.Search.Occurrence (fun entry => entry.1 = wanted) entries) :
    RectangleAttempt spectrum wanted target 0 budget :=
  selected.accepted ▸ selected.entry.2

/-- Each cached stage box refines the original track's initial box. -/
theorem stateAt_box_refines_initial {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (cache : FactorStates boxed.result) (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (branch : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) (stage : Nat) :
    (cache.stateAt boxes degree branch index stage).box.Refines (boxes.isolation.trackAt index).initial.box := by
  rw [cache.stateAt_eq]
  exact Purelib.Riemann.RootContinuation.CoherentRoot.state_refines_of_le _ (Nat.zero_le stage)

/-- Assign the original higher root from its already cached inside stage. -/
@[expose] def assignHigherBox {boxed : FTA.Multiplicity.Basic.BoxFactor} (cache : FactorStates boxed.result)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (branch : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree)
    {target : Box} {count : Nat} (output : Exact.Basic.Output boxed.entry.part.polynomial target count)
    (stage : Nat) (inside : (cache.ownerBox (.higher boxes degree branch index) stage).StrictInterior
      output.support) {epsilon : Rational} (positive : 0 < epsilon) :
    Reambient.Assignment output (boxes.isolation.trackAt index).initial.box := by
  let track := boxes.isolation.trackAt index
  let current := cache.stateAt boxes degree branch index stage
  let refined := track.refine current epsilon positive
  have currentNested := stateAt_box_refines_initial cache boxes degree branch index stage
  have rootNested := (track.nested current epsilon positive).trans currentNested
  let assigned := Reambient.assignInside ⟨boxed.entry.part.squarefree, degree⟩ output refined
    ((track.nested current epsilon positive).trans (refines inside)) positive
  exact ⟨assigned.owner, assigned.state,
    Box.Refinement.StrictInterior.Boxes.trans_refines assigned.sourceStrict rootNested, assigned.targetStrict⟩

/-- A classified outside original owner is absent from the exact local-to-original map at that track. -/
theorem higherOutside_not_mapped {boxed : FTA.Multiplicity.Basic.BoxFactor} (cache : FactorStates boxed.result)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (branch : boxed.result = .higher boxes degree)
    {target : Box} {count : Nat} (localOutput : Exact.Basic.Output boxed.entry.part.polynomial target count)
    (index : Fin localOutput.tracks.length)
    (supported : (localOutput.tracks.get index).initial.box.Refines localOutput.support)
    {epsilon : Rational} {positive : 0 < epsilon}
    (attempts : Reambient.AttemptCache ⟨boxed.entry.part.squarefree, degree⟩ localOutput boxes.isolation positive)
    (owner : Fin boxes.isolation.tracks.length)
    (readback : (attempts.get index).owner? = some owner)
    (original : Fin boxed.entry.part.polynomial.natDegree) (stage : Nat)
    (outside : (cache.ownerBox (.higher boxes degree branch original) stage).Separated localOutput.support) :
    owner ≠ boxes.isolation.trackIndex original := by
  intro same
  let track := boxes.isolation.trackAt original
  let current := cache.stateAt boxes degree branch original stage
  let shrunk := track.refine current epsilon positive
  let assigned := (attempts.get index).assignmentOfOwner readback
  have selected : assigned.val.owner = boxes.isolation.trackIndex original := assigned.property.trans same
  have targetStrict := assigned.val.targetStrict
  rw [selected] at targetStrict
  have nested := stateAt_box_refines_initial cache boxes degree branch original stage
  have shrunkStrict := Box.Refinement.StrictInterior.Boxes.trans_refines (track.strict current epsilon positive) nested
  have apart := outside.of_refines (track.nested current epsilon positive)
    ((refines assigned.val.sourceStrict).trans supported)
  exact Reambient.not_separated ⟨boxed.entry.part.squarefree, degree⟩ track.initial
    shrunk assigned.val.state shrunkStrict targetStrict apart

end Purelib.LinearAlgebra.SpectralFlow.Clusters

end
