module

public import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation.Interval
public import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Dense.RootBound
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Search

/-!
# Original nonzero evaluations on rational affine segments

The original normalized coefficient count supplies ordered unit probes.
An affine image retains each bounded probe index. One finite search returns
that same index and an original NonzeroEvaluation for the unchanged source
polynomial; the result keeps both index and point first-success readbacks.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical re im)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Data.List
open Purelib.Geometry.Rational

/-- The affine image of one original bounded unit probe. -/
def segmentPoint (origin direction : Canonical) (count : Nat) (index : Fin count) : Canonical :=
  Affine.line origin direction (unitPoint count index).re

/-- The segment probe reads the original affine line at its bounded unit parameter. -/
theorem segmentPoint_eq (origin direction : Canonical) (count : Nat) (index : Fin count) :
    segmentPoint origin direction count index = Affine.line origin direction (unitPoint count index).re := by
  unfold segmentPoint
  rfl

/-- A nonzero affine direction preserves the original bounded probe indices. -/
theorem segmentPoint_injective (origin direction : Canonical) (nonzero : direction ≠ 0) (count : Nat) :
    Function.Injective (segmentPoint origin direction count) := by
  intro first last same
  have parameters := Affine.line_injective origin direction nonzero same
  apply unitPoint_injective count
  apply Purelib.Data.Gaussian.Basic.ext
  · exact parameters
  · exact (unitPoint_im count first).trans (unitPoint_im count last).symm

/-- Enumerate affine images of the original unit probes in the same increasing index order.

The source polynomial supplies its actual normalized coefficient count
once before the callback. The source polynomial and segment remain unchanged.
-/
def segmentCandidates (polynomial : CoefficientPolynomial) (origin direction : Canonical) : List Canonical :=
  let count := polynomial.degreeCount
  List.ofFn fun index : Fin count => segmentPoint origin direction count index

/-- The affine probe table has the same original normalized coefficient count. -/
theorem segmentCandidates_length (polynomial : CoefficientPolynomial) (origin direction : Canonical) :
    (segmentCandidates polynomial origin direction).length = polynomial.degreeCount := OfFn.Basic.length_ofFn

/-- A nonconstant affine probe table contains no repeated original candidate points. -/
theorem segmentCandidates_nodup (polynomial : CoefficientPolynomial) (origin direction : Canonical)
    (nonzero : direction ≠ 0) : (segmentCandidates polynomial origin direction).Nodup :=
  OfFn.Nodup.nodup_ofFn_of_injective (segmentPoint_injective origin direction nonzero polynomial.degreeCount)

/-- The original point scan agrees with the same ordered bounded-index scan after mapping its retained points. -/
private theorem firstNonzero_map (polynomial : CoefficientPolynomial) {Alpha : Type}
    (point : Alpha → Canonical) : ∀ indices : List Alpha,
    firstNonzero polynomial (indices.map point) =
      (indices.find? fun index => decide (polynomial.eval (point index) ≠ 0)).map point
  | [] => rfl
  | index :: indices => by
      change (if polynomial.eval (point index) = 0 then firstNonzero polynomial (indices.map point)
        else some (point index)) =
        ((index :: indices).find? fun candidate => decide (polynomial.eval (point candidate) ≠ 0)).map point
      by_cases zero : polynomial.eval (point index) = 0
      · have rejected : decide (polynomial.eval (point index) ≠ 0) = false :=
          decide_eq_false (fun nonzero => nonzero zero)
        rewrite [ite_eq_left zero, List.find?_cons, rejected]
        exact firstNonzero_map polynomial point indices
      · have accepted : decide (polynomial.eval (point index) ≠ 0) = true := decide_eq_true zero
        rewrite [ite_eq_right zero, List.find?_cons, accepted]
        rfl

/-- An original nonzero evaluation retaining its actual affine probe occurrence and the same first-success scan.

The bounded index is data, so later simplex queries recover its parameter
without extracting an existential proof or searching again by point value.
The point itself is stored only by the original NonzeroEvaluation owner.
-/
abbrev SegmentEvaluation (polynomial : CoefficientPolynomial) (origin direction : Canonical) :=
  (index : Fin polynomial.degreeCount) ×
    {evaluation : NonzeroEvaluation polynomial //
      evaluation.point = segmentPoint origin direction polynomial.degreeCount index ∧
      (List.ofFn fun position : Fin polynomial.degreeCount => position).find?
        (fun candidate => decide (polynomial.eval
          (segmentPoint origin direction polynomial.degreeCount candidate) ≠ 0)) = some index}

/-- Select the first nonzero original-polynomial value on a nonconstant rational affine segment.

The existing bounded-index list search runs once in original unit-probe
order. Exhausting that same duplicate-free affine table contradicts the
original root-count law. No substituted polynomial or inverse owner is built.
-/
def findSegmentEvaluation (polynomial : CoefficientPolynomial) (origin direction : Canonical)
    (directionNonzero : direction ≠ 0) (nonzero : polynomial.isZero = false) :
    SegmentEvaluation polynomial origin direction := by
  let count := polynomial.degreeCount
  let point := segmentPoint origin direction count
  let indices := List.ofFn fun index : Fin count => index
  let keep := fun index : Fin count => decide (polynomial.eval (point index) ≠ 0)
  match outcome : indices.find? keep with
  | some index =>
      have accepted := Search.find?_eq_some_accepts_certificate outcome
      change decide (polynomial.eval (point index) ≠ 0) = true at accepted
      exact ⟨index, ⟨⟨point index, of_decide_eq_true accepted⟩, rfl, outcome⟩⟩
  | none =>
      have zeros : ∀ candidate ∈ segmentCandidates polynomial origin direction, polynomial.eval candidate = 0 := by
        intro candidate member
        rcases OfFn.Basic.mem_ofFn.mp member with ⟨index, same⟩
        have included : index ∈ indices := OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
        have rejected := Search.find?_eq_none.mp outcome index included
        have zero : polynomial.eval (point index) = 0 := by
          by_cases equal : polynomial.eval (point index) = 0
          · exact equal
          · have impossible : False := Bool.noConfusion (rejected.symm.trans (decide_eq_true equal))
            exact impossible.elim
        exact (congrArg polynomial.eval same).symm.trans zero
      have tooMany := RootBound.Extensionality.nodup_zeros_length_lt_degreeCount polynomial nonzero
        (segmentCandidates polynomial origin direction)
        (segmentCandidates_nodup polynomial origin direction directionNonzero) zeros
      have countEq := segmentCandidates_length polynomial origin direction
      exact (Nat.lt_irrefl _ (countEq.symm.trans_lt tooMany)).elim

namespace SegmentEvaluation

variable {polynomial : CoefficientPolynomial} {origin direction : Canonical}

/-- Read the same original bounded probe index. -/
@[expose] def index (selected : SegmentEvaluation polynomial origin direction) : Fin polynomial.degreeCount :=
  selected.1

/-- Read the same original NonzeroEvaluation without another polynomial scan. -/
@[expose] def evaluation (selected : SegmentEvaluation polynomial origin direction) : NonzeroEvaluation polynomial :=
  selected.2.val

/-- Read the original rational parameter of the saved probe index. -/
@[expose] def parameter (selected : SegmentEvaluation polynomial origin direction) : Fraction.Rational :=
  (unitPoint polynomial.degreeCount selected.index).re

/-- The saved original point is exactly the retained segment at its saved rational parameter. -/
theorem point_eq (selected : SegmentEvaluation polynomial origin direction) :
    selected.evaluation.point = Affine.line origin direction selected.parameter := selected.2.property.1

/-- The saved affine parameter belongs to the original half-open unit interval. -/
theorem parameter_bounds (selected : SegmentEvaluation polynomial origin direction) :
    0 ≤ selected.parameter ∧ selected.parameter < 1 := unitPoint_bounds polynomial.degreeCount selected.index

/-- The retained index is the first accepted occurrence in the same original ordered index table. -/
theorem first_index (selected : SegmentEvaluation polynomial origin direction) :
    (List.ofFn fun position : Fin polynomial.degreeCount => position).find?
      (fun candidate => decide (polynomial.eval
        (segmentPoint origin direction polynomial.degreeCount candidate) ≠ 0)) = some selected.index :=
  selected.2.property.2

/-- Mapping the saved first index gives exactly the original point scan's first successful result. -/
theorem first_point (selected : SegmentEvaluation polynomial origin direction) :
    firstNonzero polynomial (segmentCandidates polynomial origin direction) = some selected.evaluation.point := by
  let point := segmentPoint origin direction polynomial.degreeCount
  let indices := List.ofFn fun index : Fin polynomial.degreeCount => index
  have table : indices.map point = segmentCandidates polynomial origin direction :=
    OfFn.Basic.map_ofFn
  have scan := firstNonzero_map polynomial point indices
  have found := congrArg (fun result : Option (Fin polynomial.degreeCount) => result.map point) selected.first_index
  have pointEq : point selected.index = selected.evaluation.point := selected.2.property.1.symm
  exact (congrArg (firstNonzero polynomial) table.symm).trans
    (scan.trans (found.trans (congrArg some pointEq)))

end SegmentEvaluation

end Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation
