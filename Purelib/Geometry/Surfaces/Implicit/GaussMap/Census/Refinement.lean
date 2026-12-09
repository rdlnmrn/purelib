module
import Purelib.Geometry.Space.Box.Partition.Interior

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
public import Purelib.Geometry.Space.Box.Partition.Common
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.SmallWidth
import Purelib.Tactic.Ring

/-! # Stability of signed original normal preimages under actual leaf refinement -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq sumFin_swap sumFin_zero)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open PolynomialSystem.Contraction (Certificate)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
variable {system : NormalEquations equation ray} {coarse finer : box.Partition}

/-- Select a concrete rational test strictly below a positive original cutoff. -/
private theorem small_request {cutoff : Rational} (positive : 0 < cutoff) :
    let request := SmallWidth.shrinkingWidth 1 cutoff
    0 < request ∧ request < cutoff := by
  let request := SmallWidth.shrinkingWidth 1 cutoff
  have coefficient : (0 : Rational) ≤ 1 := by decide +kernel
  exact ⟨SmallWidth.shrinkingWidth_pos coefficient positive,
    (show request = 1 * request by ring1).trans_lt (SmallWidth.coefficient_mul_shrinkingWidth_lt coefficient positive)⟩

/-- Every named parent has a named child whose exact retained parent is the original index. -/
private theorem child_named (last : Named system finer) (parents : finer.LeafParents coarse)
    (index : Fin coarse.leaves.length) (parent : NamedPreimage system (coarse.leaves.get index)) :
    ∃ child : Fin finer.leaves.length, ∃ name : NamedPreimage system (finer.leaves.get child),
      last.leaf child = .inr name ∧ (parents child).val = index := by
  let request := SmallWidth.shrinkingWidth 1 last.cutoff
  have paid := small_request last.cutoff_pos
  let sample := parent.read request
  have originalInside := (coarse.leaf_refines (List.getElem_mem index.isLt)).contains sample.property
  let assigned := last.assign sample.val originalInside paid.1.le paid.2 (parent.read_residual paid.1)
  have otherInside := (parents assigned.index).property.contains assigned.strict.contains
  have same := coarse.index_eq_of_strict_and_closed (parent.read_strictInside request) otherInside
  exact ⟨assigned.index, assigned.name, assigned.name_eq, same.symm⟩

/-- No two named children can share a named parent in this refinement.

The parent contraction controls the distance of two accurate readings.
Choose a concrete request below the second child's retained inward image
clearance. The first reading must then belong to that same original child.
-/
private theorem children_eq (parents : finer.LeafParents coarse) {index : Fin coarse.leaves.length}
    (parent : NamedPreimage system (coarse.leaves.get index)) {left right : Fin finer.leaves.length}
    (a : NamedPreimage system (finer.leaves.get left)) (b : NamedPreimage system (finer.leaves.get right))
    (leftParent : (parents left).val = index) (rightParent : (parents right).val = index) : left = right := by
  let bound := Certificate.correctionMagnitude parent.attempt / (1 - parent.attempt.rate)
  let coefficient := 2 * bound
  let request := SmallWidth.shrinkingWidth coefficient b.clearance
  have coefficientNonnegative : 0 ≤ coefficient := Arithmetic.mul_nonneg_direct (by decide +kernel)
    (Field.div_nonneg_direct (Certificate.correctionMagnitude_nonneg parent.attempt)
      (Arithmetic.sub_pos_direct parent.certificate.contracts).le)
  have positive : 0 < request := SmallWidth.shrinkingWidth_pos coefficientNonnegative b.clearance_pos
  let first := a.read request
  let last := b.read request
  have inParentFirst := (parents left).property.contains first.property
  have inParentLast := (parents right).property.contains last.property
  rw [leftParent] at inParentFirst
  rw [rightParent] at inParentLast
  have compared (axis : Fin 3) : Fraction.abs (spatialCoordinate first.val axis - spatialCoordinate last.val axis) <
      b.clearance := by
    have boundByResidual := parent.certificate.abs_sub_le_of_residuals inParentLast inParentFirst
      (Arithmetic.add_le_add_direct positive.le positive.le)
      (NormalEquations.abs_sub_residual_le (b.read_residual positive) (a.read_residual positive)) axis
    have formula : Certificate.correctionMagnitude parent.attempt * (request + request) /
          (1 - parent.attempt.rate) = coefficient * request := by
      unfold coefficient bound
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    exact (boundByResidual.trans_eq formula).trans_lt
      (SmallWidth.coefficient_mul_shrinkingWidth_lt coefficientNonnegative b.clearance_pos)
  have otherInside := b.strict_of_close_to_image (b.read_image_contains request) compared
  exact (finer.index_eq_of_strict_and_closed otherInside first.property).symm

/-- The same original seed is admitted by both named child and parent, so their signs agree. -/
private theorem contribution_eq (parents : finer.LeafParents coarse) {index : Fin coarse.leaves.length}
    (parent : NamedPreimage system (coarse.leaves.get index)) {child : Fin finer.leaves.length}
    (name : NamedPreimage system (finer.leaves.get child)) (same : (parents child).val = index) (ray : Bool) :
    name.contribution ray = parent.contribution ray := by
  have parentContains := (parents child).property.contains name.attempt.seed.property
  rw [same] at parentContains
  exact name.contribution_eq_of_common_point parent name.attempt.seed.property parentContains ray

/-- Each original coarse contribution is exactly the sum of the finer contributions with that original parent. -/
private theorem sum_children (first : Named system coarse) (last : Named system finer)
    (parents : finer.LeafParents coarse) (positiveRay : Bool) (index : Fin coarse.leaves.length) :
    sumFin (fun child => if index = (parents child).val then last.contribution child positiveRay else 0) =
      first.contribution index positiveRay := by
  cases coarseRead : first.leaf index with
  | inl excluded =>
    rw [contribution_eq_match, coarseRead]
    apply Eq.trans (b := sumFin (fun _ : Fin finer.leaves.length => (0 : Int))) _ sumFin_zero
    apply sumFin_congr
    intro child
    by_cases belongs : index = (parents child).val
    · rw [ite_eq_left belongs, contribution_eq_match]
      cases leaf : last.leaf child with
      | inl _ => rfl
      | inr name =>
        let request := SmallWidth.shrinkingWidth 1 excluded.margin
        have paid := small_request excluded.margin_pos
        have inside := (parents child).property.contains (name.read request).property
        rw [← belongs] at inside
        exact False.elim (by
          obtain ⟨axis, far⟩ := excluded.margin_le_residual inside
          exact not_lt_of_ge (far.trans (name.read_residual paid.1 axis)) paid.2)
    · exact ite_eq_right belongs
  | inr parent =>
    rw [contribution_eq_match, coarseRead]
    obtain ⟨child, name, named, parentEq⟩ := child_named last parents index parent
    apply Eq.trans (b := sumFin (fun i => if i = child then parent.contribution positiveRay else 0)) _
      (sumFin_ite_eq child (fun _ => parent.contribution positiveRay))
    apply sumFin_congr
    intro candidate
    by_cases selected : candidate = child
    · subst candidate
      rw [ite_eq_left rfl, ite_eq_left parentEq.symm, contribution_eq_match, named]
      exact contribution_eq parents parent name parentEq positiveRay
    · rw [ite_eq_right selected]
      by_cases belongs : index = (parents candidate).val
      · rw [ite_eq_left belongs, contribution_eq_match]
        cases leaf : last.leaf candidate with
        | inl _ => rfl
        | inr another => exact False.elim (selected (children_eq parents parent another name belongs.symm parentEq))
      · exact ite_eq_right belongs

/-- Signed counts on either ray are invariant under a retained original parent refinement.

Both partitions independently resolve all of their original leaves. Their
actual refinement map and the original positive residual cutoffs give one
matching signed child for each named parent. Exclusions contribute zero.
-/
public theorem signedCount_eq_of_refines (first : Named system coarse) (last : Named system finer)
    (parents : finer.LeafParents coarse) (positiveRay : Bool) :
    first.signedCount positiveRay = last.signedCount positiveRay := by
  rw [first.signedCount_eq_sum, last.signedCount_eq_sum]
  let values (index : Fin coarse.leaves.length) (child : Fin finer.leaves.length) : Int :=
    if index = (parents child).val then last.contribution child positiveRay else 0
  calc
    _ = sumFin (fun index => sumFin (values index)) :=
      sumFin_congr (fun index => (sum_children first last parents positiveRay index).symm)
    _ = sumFin (fun child => sumFin (fun index => values index child)) := sumFin_swap values
    _ = _ := sumFin_congr (fun child =>
      sumFin_ite_eq (parents child).val (fun _ => last.contribution child positiveRay))

/-- A single verified common cut tree gives equality for two separately prepared original signed censuses. -/
public theorem signedCount_eq_of_common {other : box.Partition} (first : Named system coarse)
    (last : Named system other) (common : coarse.CommonRefinement other) (refined : Named system common.partition)
    (positiveRay : Bool) : first.signedCount positiveRay = last.signedCount positiveRay :=
  (first.signedCount_eq_of_refines refined common.firstParents positiveRay).trans
    (last.signedCount_eq_of_refines refined common.lastParents positiveRay).symm

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
