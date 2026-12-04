module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Classification
public import Purelib.Data.List.Search
public import Purelib.Riemann.RootContinuation.CoherentRoot.Reambient.OwnerMap
import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Inventory
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Ownership

/-! Indexed access to the retained rectangle-attempt inventory. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece RootPositions)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation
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
    apply decidable_of_iff (RootPositions.sameIndex left right = true)
    constructor
    · exact RootPositions.eq_of_sameIndex
    · intro same
      cases same
      exact decide_eq_true ⟨rfl, rfl⟩

/-- Select the original stored attempt at a requested result index.

The supplied list is the actual inventory. The returned occurrence retains
its bounded list position, whole stored entry, requested-index equality and
the search equation; selection does not run the rectangle scan again.
-/
def rectangleInventoryLookup {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : RationalSpectrum piece t) (target : Box) (budget : Nat)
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
    {spectrum : RationalSpectrum piece t} {target : Box} {budget : Nat}
    {entries : List (IndexedRectangleAttempt spectrum target budget)} {wanted : ResultIndex spectrum.result}
    (selected : List.Search.Occurrence (fun entry => entry.1 = wanted) entries) :
    RectangleAttempt spectrum wanted target 0 budget :=
  selected.accepted ▸ selected.entry.2

/-- A classified outside original owner is absent from every completed local-to-original map.

The exclusion uses the same original root cache and the actual local
assignment comparison. Local tracks need only refine the target support;
no containment of that target in the original ambient is assumed.
-/
theorem higherOutside_not_mapped {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (factor : FactorReadback piece t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (branch : boxed.result = .higher boxes degree)
    {target : Box} {count : Nat} (localOutput : Exact.Basic.Output boxed.entry.part.polynomial target count)
    (localCache : CoherentRoot.Family localOutput.tracks)
    (supported : ∀ index, (localOutput.tracks.get index).initial.box.Refines localOutput.support)
    {epsilon : Rational} {positive : 0 < epsilon}
    (attempts : CoherentRoot.Reambient.AttemptCache ⟨boxed.entry.part.squarefree, degree⟩ boxes.isolation
      (factor.higherFamily boxes degree branch) positive localCache)
    (owner : Fin localOutput.tracks.length → Fin boxes.isolation.tracks.length)
    (readback : ∀ index, CoherentRoot.Reambient.assignedOwner (attempts.get index) = some (owner index))
    (original : Fin boxed.entry.part.polynomial.natDegree) (stage : Nat)
    (outside : (factorOwnerBox factor (.higher boxes degree branch original) stage).Separated localOutput.support)
    (index : Fin localOutput.tracks.length) : owner index ≠ boxes.isolation.trackIndex original := by
  intro same
  have found := readback index
  cases result : attempts.get index with
  | notFitted _ _ =>
    rw [result] at found
    cases found
  | unsupported _ _ _ _ =>
    rw [result] at found
    cases found
  | assigned _ _ _ _ forward =>
    have selected : forward.selected.selection.owner = owner index := by
      rw [result] at found
      exact Option.some.inj found
    have comparison := forward.original_equivalent
    rw [selected, same, factor.higherFamily_get boxes degree branch original] at comparison
    exact higherOutside_not_equivalent factor boxes degree branch original localOutput.support stage outside
      (localCache.get index) (supported index) comparison.symm

/-- A classified inside original owner returns to the local index that mapped to it.

The return assignment is constructed from the original retained inside
stage, and agreement follows from the cached forward comparison.
-/
theorem higherInside_return {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (factor : FactorReadback piece t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (branch : boxed.result = .higher boxes degree)
    {target : Box} {count : Nat} (localOutput : Exact.Basic.Output boxed.entry.part.polynomial target count)
    (localCache : CoherentRoot.Family localOutput.tracks) {epsilon : Rational} {positive : 0 < epsilon}
    (attempts : CoherentRoot.Reambient.AttemptCache ⟨boxed.entry.part.squarefree, degree⟩ boxes.isolation
      (factor.higherFamily boxes degree branch) positive localCache)
    (owner : Fin localOutput.tracks.length → Fin boxes.isolation.tracks.length)
    (readback : ∀ index, CoherentRoot.Reambient.assignedOwner (attempts.get index) = some (owner index))
    (original : Fin boxed.entry.part.polynomial.natDegree) (stage : Nat)
    (inside : (factorOwnerBox factor (.higher boxes degree branch original) stage).StrictInterior
      localOutput.support) (index : Fin localOutput.tracks.length)
    (same : owner index = boxes.isolation.trackIndex original) :
    (assignHigherInside factor boxes degree branch original localOutput localCache stage
      inside positive).assignment.selected.selection.owner = index := by
  have found := readback index
  cases result : attempts.get index with
  | notFitted _ _ =>
    rw [result] at found
    cases found
  | unsupported _ _ _ _ =>
    rw [result] at found
    cases found
  | assigned _ _ _ _ forward =>
    have selected : forward.selected.selection.owner = owner index := by
      rw [result] at found
      exact Option.some.inj found
    have comparison := forward.original_equivalent
    rw [selected, same, factor.higherFamily_get boxes degree branch original] at comparison
    let back := assignHigherInside factor boxes degree branch original localOutput localCache stage inside positive
    exact back.selected_eq_of_cached index comparison

end Purelib.LinearAlgebra.SpectralFlow.Clusters
