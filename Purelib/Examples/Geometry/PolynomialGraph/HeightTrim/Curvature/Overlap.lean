module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.Truncation
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Contact
-- The original masked coefficient has the same two executable branch tests.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.MaskedArea
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.GridOverlap
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.List.GetD
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Original cut-tree tags and Cartesian tags on the same capped disk -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap
open Purelib.Integration.Box.Common (ProductPartition ParentTags)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {depth : Nat} (saved : Slab unit depth)

/-- Read the exact capped mask at the original retained tags of a Cartesian partition. -/
@[expose] public def truncationCartesianReading (grid : Quadrature) (target : ProductPartition)
    (tags : ParentTags target) : Rational :=
  sumFin fun x => sumFin fun y =>
    saved.truncationCurvature grid (tags.tag x.val y.val) * Box.Content.boxContent (boxAt target x y)

/-- The old capped reading and the actual Cartesian read retain their original values on all common overlaps.

Each overlap keeps the two original tags and the exact common rectangle's
content. The left sum consumes the actual cached value of the original
adaptive cut tree, and the right sum consumes the Cartesian parent's
original tag. Overlaps do not introduce replacement sampling points.
-/
public theorem truncationArea_overlap (grid : Quadrature) (verticalDepth : Nat) (extra : Rational)
    (target : ProductPartition) (tags : ParentTags target) :
    let original := saved.truncationAreaObservation grid verticalDepth extra
    saved.truncationAreaReading grid verticalDepth extra - saved.truncationCartesianReading grid target tags =
      ((indices original target).map (fun index =>
        ((sample index).value - saved.truncationCurvature grid (tags.tag index.2.1.val index.2.2.val)) *
          content index)).sum := by
  let original := saved.truncationAreaObservation grid verticalDepth extra
  let atTarget (index : Index original target) :=
    saved.truncationCurvature grid (tags.tag index.2.1.val index.2.2.val)
  rw [saved.truncationAreaReading_eq]
  change original.total - saved.truncationCartesianReading grid target tags = _
  unfold truncationCartesianReading
  rw [← indices_weighted_observation original target, ← indices_weighted_target_tags original target tags]
  let word := indices original target
  let first (index : Index original target) := (sample index).value * content index
  let last (index : Index original target) := atTarget index * content index
  have additive := sum_add first (fun index => last index * (-1)) word
  rw [sum_mul_right last (-1) word] at additive
  change (word.map first).sum - (word.map last).sum =
    (word.map fun index => ((sample index).value - atTarget index) * content index).sum
  calc
    _ = (word.map first).sum + (word.map last).sum * (-1) := by ring1
    _ = (word.map fun index => first index + last index * (-1)).sum := additive.symm
    _ = _ := sum_congr _ _ word (fun index _ => by
      unfold first last
      ring1)

/-- The originally evaluated cap mask is equivalent to the exact geometry on its unit square. -/
private theorem truncationPredicate (tag : Canonical) (inside : Box.unit.Contains tag) :
    (tag.re ≤ saved.lower.interval.lower ∧ fiber tag.im tag.re ≤ 1 / 2) ↔ saved.Truncated ⟨tag.re, tag.im⟩ :=
  ⟨fun accepted => ⟨(trimmed_position _).mpr ⟨inside, accepted.2⟩, accepted.1⟩,
    fun accepted => ⟨accepted.2, ((trimmed_position _).mp accepted.1).2⟩⟩

/-- A common point rules out each of the four possible strict coordinate gaps. -/
public theorem not_separated_of_common {left right : Box} {tag : Canonical}
    (leftInside : left.Contains tag) (rightInside : right.Contains tag) : ¬ left.Separated right := by
  intro separated
  rcases separated with before | after | below | above
  · exact before.not_ge (rightInside.1.trans leftInside.2.1)
  · exact after.not_ge (leftInside.1.trans rightInside.2.1)
  · exact below.not_ge (rightInside.2.2.1.trans leftInside.2.2.2)
  · exact above.not_ge (leftInside.2.2.1.trans rightInside.2.2.2)

/-- A leaf clear of the original height cover and cap cannot change its capped mask. -/
private theorem mask_eq_of_clear (verticalDepth : Nat) {leaf : Box} (within : leaf.Refines Box.unit)
    (clear : Mesh.meetsCover leaf (saved.capContactBox :: saved.enclosures verticalDepth) = false)
    {first last : Canonical} (firstInside : leaf.Contains first) (lastInside : leaf.Contains last) :
    saved.Truncated ⟨first.re, first.im⟩ → saved.Truncated ⟨last.re, last.im⟩ := by
  intro accepted
  by_cases cap : last.re ≤ saved.lower.interval.lower
  · by_cases level : fiber last.im last.re ≤ 1 / 2
    · exact (saved.truncationPredicate last (within.contains lastInside)).mp ⟨cap, level⟩
    · exfalso
      have inactive (onDisk : saved.Truncated ⟨last.re, last.im⟩) : False :=
        level ((saved.truncationPredicate last (within.contains lastInside)).mpr onDisk).2
      obtain ⟨box, member, tag, onLeaf, onCover⟩ :=
        saved.truncationBox_contact verticalDepth within firstInside lastInside accepted inactive
      exact not_separated_of_common onLeaf onCover (Mesh.separated_of_meetsCover_false leaf clear member)
  · exfalso
    obtain ⟨box, member, tag, onLeaf, onCover⟩ := saved.truncationBox_contact verticalDepth within
      firstInside lastInside accepted (fun onDisk => cap onDisk.2)
    exact not_separated_of_common onLeaf onCover (Mesh.separated_of_meetsCover_false leaf clear member)

/-- Each original sample box pays coefficient oscillation or a contact with the old height cover or cap. -/
@[expose] public def truncationOscillation (grid : Quadrature) (verticalDepth : Nat) (leaf : Box) : Rational :=
  if Mesh.meetsCover leaf (saved.capContactBox :: saved.enclosures verticalDepth) = true then
    2 * (curvatureCeiling grid).val
  else curvatureSpatialRate * (leaf.widthX + leaf.widthY)

/-- The exact original capped mask never increases the retained original curvature ceiling. -/
private theorem truncationCurvature_magnitude (grid : Quadrature) (tag : Canonical) (inside : Box.unit.Contains tag) :
    Fraction.abs (saved.truncationCurvature grid tag) ≤ (curvatureCeiling grid).val := by
  have signed := (curvatureCeiling grid).property.2 tag inside
  have kept : Fraction.abs (curvatureSource grid tag) ≤ (curvatureCeiling grid).val :=
    Basic.max_le signed.2 ((Arithmetic.neg_le_neg_direct signed.1).trans_eq (neg_neg _))
  unfold truncationCurvature maskedCurvature
  split
  · split
    · exact kept
    · exact (curvatureCeiling grid).property.1
  · exact (curvatureCeiling grid).property.1

/-- The original capped coefficient pays the displayed local charge at two tags in the same box. -/
private theorem truncationCurve_sub_le (grid : Quadrature) (verticalDepth : Nat) {leaf : Box}
    (within : leaf.Refines Box.unit) {first last : Canonical}
    (firstInside : leaf.Contains first) (lastInside : leaf.Contains last) :
    Fraction.abs (saved.truncationCurvature grid first - saved.truncationCurvature grid last) ≤
      saved.truncationOscillation grid verticalDepth leaf := by
  unfold truncationOscillation
  cases covered : Mesh.meetsCover leaf (saved.capContactBox :: saved.enclosures verticalDepth) with
  | true =>
    rw [ite_eq_left rfl]
    have firstMagnitude := saved.truncationCurvature_magnitude grid first (within.contains firstInside)
    have lastMagnitude := saved.truncationCurvature_magnitude grid last (within.contains lastInside)
    have opposite := Bounds.Abs.abs_add_le_direct (saved.truncationCurvature grid first)
      (-saved.truncationCurvature grid last)
    rw [Bounds.Abs.abs_neg_direct] at opposite
    have same : saved.truncationCurvature grid first - saved.truncationCurvature grid last =
        saved.truncationCurvature grid first + -saved.truncationCurvature grid last := by ring1
    exact (congrArg Fraction.abs same).trans_le
      (opposite.trans ((Arithmetic.add_le_add_direct firstMagnitude lastMagnitude).trans_eq (by ring1)))
  | false =>
    rw [ite_eq_right (by decide +kernel : ¬ false = true)]
    have both := (saved.truncationPredicate first (within.contains firstInside)).trans
      ⟨saved.mask_eq_of_clear verticalDepth within covered firstInside lastInside,
        saved.mask_eq_of_clear verticalDepth within covered lastInside firstInside⟩
    have lastMask := both.trans (saved.truncationPredicate last (within.contains lastInside)).symm
    have rateNonnegative := curvatureSpatialRate_nonnegative
    have widths : 0 ≤ leaf.widthX + leaf.widthY := add_nonnegative
      (Arithmetic.sub_nonneg_direct leaf.x_valid) (Arithmetic.sub_nonneg_direct leaf.y_valid)
    unfold truncationCurvature maskedCurvature
    by_cases firstCap : first.re ≤ saved.lower.interval.lower
    · rw [ite_eq_left firstCap]
      by_cases firstLevel : fiber first.im first.re ≤ 1 / 2
      · have closed := lastMask.mp ⟨firstCap, firstLevel⟩
        rw [ite_eq_left firstLevel, ite_eq_left closed.1, ite_eq_left closed.2]
        have dx : Fraction.abs (first.re - last.re) ≤ leaf.widthX :=
          Basic.max_le (Arithmetic.sub_le_sub_direct firstInside.2.1 lastInside.1)
            ((show -(first.re - last.re) = last.re - first.re by ring1).trans_le
              (Arithmetic.sub_le_sub_direct lastInside.2.1 firstInside.1))
        have dy : Fraction.abs (first.im - last.im) ≤ leaf.widthY :=
          Basic.max_le (Arithmetic.sub_le_sub_direct firstInside.2.2.2 lastInside.2.2.1)
            ((show -(first.im - last.im) = last.im - first.im by ring1).trans_le
              (Arithmetic.sub_le_sub_direct lastInside.2.2.2 firstInside.2.2.1))
        exact (curvatureSource_secant grid (within.contains firstInside) (within.contains lastInside)).trans
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct dx dy) rateNonnegative)
      · rw [ite_eq_right firstLevel]
        have zero : (if last.re ≤ saved.lower.interval.lower then
            if fiber last.im last.re ≤ 1 / 2 then curvatureSource grid last else 0 else 0) = 0 := by
          split
          · rename_i lastCap
            exact ite_eq_right (fun lastLevel => firstLevel (lastMask.mpr ⟨lastCap, lastLevel⟩).2)
          · rfl
        rw [zero]
        exact Arithmetic.mul_nonneg_direct rateNonnegative widths
    · rw [ite_eq_right firstCap]
      have zero : (if last.re ≤ saved.lower.interval.lower then
          if fiber last.im last.re ≤ 1 / 2 then curvatureSource grid last else 0 else 0) = 0 := by
        split
        · rename_i lastCap
          exact ite_eq_right (fun lastLevel => firstCap (lastMask.mpr ⟨lastCap, lastLevel⟩).1)
        · rfl
      rw [zero]
      exact Arithmetic.mul_nonneg_direct rateNonnegative widths

/-- The mask comparison is paid by both original parent boxes at each exact common overlap.

The two sampled words keep their original values. A clear parent pays
only genuine curvature variation. A parent meeting the retained graph
boundary cover or cap pays both signs of the original coefficient ceiling.
-/
public theorem truncationArea_overlap_le (grid : Quadrature) (verticalDepth : Nat) (extra : Rational)
    (target : ProductPartition) (tags : ParentTags target) :
    let original := saved.truncationAreaObservation grid verticalDepth extra
    Fraction.abs (saved.truncationAreaReading grid verticalDepth extra -
      saved.truncationCartesianReading grid target tags) ≤
      ((indices original target).map fun index => content index *
        (saved.truncationOscillation grid verticalDepth (sample index).box +
          saved.truncationOscillation grid verticalDepth (targetBox index))).sum := by
  let original := saved.truncationAreaObservation grid verticalDepth extra
  let atTarget (index : Index original target) := tags.tag index.2.1.val index.2.2.val
  let payment (index : Index original target) := content index *
    (saved.truncationOscillation grid verticalDepth (sample index).box +
      saved.truncationOscillation grid verticalDepth (targetBox index))
  rw [saved.truncationAreaReading_eq]
  change Fraction.abs (original.total - saved.truncationCartesianReading grid target tags) ≤ _
  unfold truncationCartesianReading
  rw [← indices_weighted_observation original target, ← indices_weighted_target_tags original target tags]
  apply sum_sub_le _ _ payment
  intro index _
  change Fraction.abs ((sample index).value * content index -
    saved.truncationCurvature grid (atTarget index) * content index) ≤ payment index
  by_cases separation : (sample index).box.Separated (targetBox index)
  · have interiorSeparated : (targetBox index).InteriorSeparated (sample index).box := by
      rcases separation with before | after | below | above
      · exact .inr (.inl before.le)
      · exact .inl after.le
      · exact .inr (.inr (.inr below.le))
      · exact .inr (.inr (.inl above.le))
    have zero := content_zero_of_separated index interiorSeparated
    unfold payment
    rw [zero, Fraction.Field.mul_zero_direct, Fraction.Field.mul_zero_direct, Fraction.Field.zero_mul_direct]
    decide +kernel
  · let bridge := Box.overlapPoint (sample index).box (targetBox index)
    have parents := common_point index separation
    let x := target.horizontal.intervals.get index.2.1
    let y := target.vertical.intervals.get index.2.2
    have hx := Purelib.Data.List.getElem?_eq_getElem target.horizontal.intervals index.2.1.val index.2.1.isLt
    have hy := Purelib.Data.List.getElem?_eq_getElem target.vertical.intervals index.2.2.val index.2.2.isLt
    have tagInside : (targetBox index).Contains (atTarget index) :=
      tags.inside index.2.1.val index.2.2.val x y hx hy
    have old := saved.truncationCurve_sub_le grid verticalDepth (sample_refines_unit original index.1)
      (sample index).tag.inside parents.1
    have new := saved.truncationCurve_sub_le grid verticalDepth (targetBox_refines_unit index) parents.2 tagInside
    let first := saved.truncationCurvature grid (sample index).tag.point
    let middle := saved.truncationCurvature grid bridge
    let last := saved.truncationCurvature grid (atTarget index)
    have step : first - last = (first - middle) + (middle - last) := by ring1
    have paid : Fraction.abs (first - last) ≤
        saved.truncationOscillation grid verticalDepth (sample index).box +
          saved.truncationOscillation grid verticalDepth (targetBox index) := by
      rw [step]
      exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct old new)
    rw [(sample index).value_eq]
    change Fraction.abs (first * content index - last * content index) ≤ _
    rw [show first * content index - last * content index = content index * (first - last) by ring1,
      Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative (content_nonnegative index)]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct paid (content_nonnegative index)

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
