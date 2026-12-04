module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Tactic.Ring

/-!
# Correlated directional bounds for original tetrahedral fibers

Project the two full complementary faces along a fixed representative
of the retained coordinate secants. The remaining variation of each
secant pays a product of its width and its coordinate's width. An
endpoint refinement projects both faces against every endpoint vector
of the original coordinate-secant intervals.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SecantRanges

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_mul_right)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_mul_direct)
open Interval (Bounds)
open Interval.Arithmetic (add add_contains hull hull_contains_left hull_contains_right sub sub_contains)
open Purelib.Geometry.Space
open Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box}

/-- Select the lower endpoint of each original retained coordinate secant. -/
private def representative (saved : SecantRanges equation box) (axis : Fin 3) : Rational :=
  (saved axis).range.lower

/-- Read one fixed linear functional at each original tetrahedron vertex. -/
private def projected (index : Fin 6) (weights : Fin 3 → Rational) (vertex : Fin 4) : Rational :=
  coordinatePairing (fun axis => box.tetrahedronCoordinate index axis vertex) weights

/-- The original weighted sum of the vertex projection equals the projection of the affine location. -/
private theorem projected_affine (index : Fin 6) (point : Barycentric) (weights : Fin 3 → Rational) :
    point.affine (projected (box := box) index weights) =
      coordinatePairing (fun axis => point.affine (box.tetrahedronCoordinate index axis)) weights := by
  let value := box.tetrahedronCoordinate index
  calc
    _ = point.affine (fun vertex => coordinatePairing (fun axis => value axis vertex) weights) := rfl
    _ = _ := by
      unfold Barycentric.affine
      dsimp only [coordinatePairing]
      calc
        _ = sumFin (fun vertex =>
            point.weight vertex * value 0 vertex * weights 0 +
            point.weight vertex * value 1 vertex * weights 1 +
            point.weight vertex * value 2 vertex * weights 2) :=
          sumFin_congr (fun _ => by ring1)
        _ = _ := by
          rw [sumFin_add, sumFin_add, sumFin_mul_right, sumFin_mul_right, sumFin_mul_right]

/-- Project both actual labeled faces before subtracting their independent scalar ranges. -/
private def projectedRange (index : Fin 6) (weights : Fin 3 → Rational) {labels : Fin 4 → Bool}
    (first : {vertex : Fin 4 // labels vertex = false}) (last : {vertex : Fin 4 // labels vertex = true}) : Bounds :=
  let values := projected (box := box) index weights
  sub (Barycentric.faceBounds values labels true last.val last.property)
    (Barycentric.faceBounds values labels false first.val first.property)

/-- Pairing the displacement gives the difference of its original affine endpoint projections. -/
private theorem pairing_eq_projection (index : Fin 6) (weights : Fin 3 → Rational)
    {labels : Fin 4 → Bool} (fiber : Tetrahedron.Fiber labels) :
    coordinatePairing (fiberDisplacement fiber (box.tetrahedronVertices index)) weights =
      fiber.last.affine (projected (box := box) index weights) -
        fiber.first.affine (projected (box := box) index weights) := by
  rw [projected_affine, projected_affine]
  dsimp only [coordinatePairing]
  rw [fiberDisplacement_original box index fiber 0, fiberDisplacement_original box index fiber 1,
    fiberDisplacement_original box index fiber 2]
  ring1

/-- A projected displacement belongs to the corresponding range for the two original faces. -/
private theorem projectedRange_contains (index : Fin 6) (weights : Fin 3 → Rational)
    {labels : Fin 4 → Bool} (first : {vertex : Fin 4 // labels vertex = false})
    (last : {vertex : Fin 4 // labels vertex = true}) (fiber : Tetrahedron.Fiber labels) :
    (projectedRange (box := box) index weights first last).Contains
      (coordinatePairing (fiberDisplacement fiber (box.tetrahedronVertices index)) weights) := by
  let values := projected (box := box) index weights
  have firstInside := fiber.first.faceBounds_affine values labels false first.val first.property
    (fun vertex outside => fiber.first_off vertex (complementaryLabel outside))
  have lastInside := fiber.last.faceBounds_affine values labels true last.val last.property
    (fun vertex outside => fiber.last_off vertex (complementaryLabel outside))
  rw [pairing_eq_projection index weights fiber]
  exact sub_contains lastInside firstInside

/-- Pay one original coordinate width times secant width for the residual of its factor. -/
private def coordinateAllowance (saved : SecantRanges equation box) (axis : Fin 3) : Rational :=
  (box.axis axis).width * (saved axis).range.width

/-- The complete centered allowance sums the three original displacement times variation terms. -/
public def allowance (saved : SecantRanges equation box) : Rational :=
  saved.coordinateAllowance 0 + saved.coordinateAllowance 1 + saved.coordinateAllowance 2

/-- The actual variation is the coordinate pairing of box widths and original secant widths. -/
public theorem allowance_eq (saved : SecantRanges equation box) :
    saved.allowance = coordinatePairing (fun axis => (box.axis axis).width)
      (fun axis => (saved axis).range.width) := (rfl)

/-- The allowance is nonnegative by the ordering of all retained intervals. -/
private theorem allowance_nonneg (saved : SecantRanges equation box) : 0 ≤ saved.allowance := by
  have cost (axis : Fin 3) : 0 ≤ saved.coordinateAllowance axis :=
    Arithmetic.mul_nonneg_direct (box.axis axis).width_nonneg (saved axis).range.width_nonneg
  have total := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (cost 0) (cost 1)) (cost 2)
  rw [show (0 : Rational) + 0 + 0 = 0 by decide] at total
  exact total

/-- The signed residual interval is centered at zero with the retained allowance. -/
private def residualRange (saved : SecantRanges equation box) : Bounds :=
  let charge := saved.allowance
  have nonnegative := saved.allowance_nonneg
  ⟨-charge, charge, ((Arithmetic.neg_le_neg_direct nonnegative).trans_eq neg_zero).trans nonnegative⟩

/-- The original residual after subtracting the representative pairing lies in the centered interval. -/
private theorem residualRange_contains (saved : SecantRanges equation box) (index : Fin 6)
    {labels : Fin 4 → Bool} (fiber : Tetrahedron.Fiber labels) (factors : Fin 3 → Rational)
    (inside : ∀ axis, (saved axis).range.Contains (factors axis)) :
    (saved.residualRange).Contains
      (coordinatePairing (fiberDisplacement fiber (box.tetrahedronVertices index))
        (fun axis => factors axis - saved.representative axis)) := by
  let term := fun axis => fiberDisplacement fiber (box.tetrahedronVertices index) axis *
    (factors axis - saved.representative axis)
  have pay (axis : Fin 3) : Fraction.abs (term axis) ≤ saved.coordinateAllowance axis := by
    have displacement : Fraction.abs (fiberDisplacement fiber (box.tetrahedronVertices index) axis) ≤
        (box.axis axis).width := by
      rw [fiberDisplacement_original]
      exact (box.axis axis).abs_sub_le_width
        (box.tetrahedron_contains index fiber.last axis) (box.tetrahedron_contains index fiber.first axis)
    have variation : Fraction.abs (factors axis - saved.representative axis) ≤ (saved axis).range.width :=
      (saved axis).range.abs_sub_le_width (inside axis) ⟨le_rfl, (saved axis).range.valid⟩
    change Fraction.abs (fiberDisplacement fiber (box.tetrahedronVertices index) axis *
      (factors axis - saved.representative axis)) ≤ _
    rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_direct displacement variation (Arithmetic.abs_nonneg_direct _)
      (box.axis axis).width_nonneg
  let total := term 0 + term 1 + term 2
  have error : Fraction.abs total ≤ saved.allowance :=
    (abs_add_le_direct _ _).trans
      (Arithmetic.add_le_add_direct
        ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (pay 0) (pay 1))) (pay 2))
  have above := (Basic.le_max_left _ _).trans error
  have below := (Arithmetic.neg_le_neg_direct ((Basic.le_max_right _ _).trans error)).trans_eq (neg_neg _)
  exact ⟨below, above⟩

/-- Bound the directional secant by projection of the two actual faces plus the original secant variation.

A single linear functional is evaluated at each original vertex. Its
face ranges retain the affine relation between the three coordinates.
Only the variation from the chosen coordinate representatives uses
separate coordinate widths.
-/
public def correlatedDirection (saved : SecantRanges equation box) (index : Fin 6) {labels : Fin 4 → Bool}
    (first : {vertex : Fin 4 // labels vertex = false}) (last : {vertex : Fin 4 // labels vertex = true}) : Bounds :=
  add (projectedRange (box := box) index saved.representative first last) saved.residualRange

/-- The gap left after two variation charges is no greater than the actual projected interval floor. -/
private theorem pay_twice {gap projection residual charge : Rational}
    (read : gap = projection + residual) (upper : residual ≤ charge) :
    gap - (charge + charge) ≤ projection + -charge := by
  have bound : gap ≤ projection + charge :=
    read.symm ▸ Arithmetic.add_le_add_direct (show projection ≤ projection from le_rfl) upper
  exact (Arithmetic.sub_le_sub_direct bound (show charge + charge ≤ charge + charge from le_rfl)).trans_eq
    (by ring1)

/-- Opposite vertex value gaps beyond twice the anisotropic variation make the actual correlated floor positive.

One allowance pays the difference between the observed vertex value gap and the
representative linear projection. The other is the original correlated range's error charge.
-/
public theorem correlatedDirection_lower_pos (saved : SecantRanges equation box) (index : Fin 6)
    {labels : Fin 4 → Bool} (first : {vertex : Fin 4 // labels vertex = false})
    (last : {vertex : Fin 4 // labels vertex = true}) (values : Fin 4 → Rational)
    (readback : ∀ vertex, values vertex = spatialEval equation (box.tetrahedronVertices index vertex))
    (gap : ∀ left right : Fin 4, labels left = false → labels right = true →
      saved.allowance + saved.allowance < values right - values left) :
    0 < (saved.correlatedDirection index first last).lower := by
  let weights := saved.representative
  let projection := projected (box := box) index weights
  obtain ⟨left, falseLabel, maximum⟩ :=
    Barycentric.faceBounds_upper_attained projection labels false first.val first.property
  obtain ⟨right, trueLabel, minimum⟩ :=
    Barycentric.faceBounds_lower_attained projection labels true last.val last.property
  let fiber := Tetrahedron.Fiber.ofEdge left right falseLabel trueLabel
  let vertices := box.tetrahedronVertices index
  have positions := Tetrahedron.Fiber.ofEdge_position left right falseLabel trueLabel vertices
  have firstAt : fiber.first.position vertices = vertices left := positions.1
  have lastAt : fiber.last.position vertices = vertices right := positions.2
  rcases saved.restrict_coordinateFactors index fiber (first := 0) (last := 1)
    ⟨le_rfl, by decide +kernel⟩ ⟨by decide +kernel, le_rfl⟩ with ⟨factors, enclosed, difference⟩
  rw [fiber.restrict_zero, fiber.restrict_one, firstAt, lastAt, ← readback left, ← readback right,
    show (1 : Rational) - 0 = 1 by decide +kernel, one_mul] at difference
  let displacement := fiberDisplacement fiber vertices
  let residual := coordinatePairing displacement (fun axis => factors axis - weights axis)
  have originalProjection : coordinatePairing displacement weights = projection right - projection left := by
    rw [pairing_eq_projection]
    have edge := Tetrahedron.Fiber.ofEdge_affine left right falseLabel trueLabel projection
    exact congrArg₂ (fun a b : Rational => a - b) edge.2 edge.1
  have separate : values right - values left = (projection right - projection left) + residual := by
    rw [difference, ← originalProjection]
    dsimp only [residual, coordinatePairing]
    ring1
  have paid := pay_twice separate (saved.residualRange_contains index fiber factors enclosed).2
  change 0 < (Barycentric.faceBounds projection labels true last.val last.property).lower -
    (Barycentric.faceBounds projection labels false first.val first.property).upper + -saved.allowance
  rw [maximum, minimum]
  exact (Arithmetic.sub_pos_direct (gap left right falseLabel trueLabel)).trans_le paid

/-- The correlated interval bounds the original displacement paired with any enclosed coordinate factors. -/
public theorem correlatedDirection_contains (saved : SecantRanges equation box) (index : Fin 6)
    {labels : Fin 4 → Bool} (firstVertex : {vertex : Fin 4 // labels vertex = false})
    (lastVertex : {vertex : Fin 4 // labels vertex = true}) (fiber : Tetrahedron.Fiber labels)
    (factors : Fin 3 → Rational) (inside : ∀ axis, (saved axis).range.Contains (factors axis)) :
    (saved.correlatedDirection index firstVertex lastVertex).Contains
      (coordinatePairing (fiberDisplacement fiber (box.tetrahedronVertices index)) factors) := by
  let displacement := fiberDisplacement fiber (box.tetrahedronVertices index)
  have separate : coordinatePairing displacement factors =
      coordinatePairing displacement saved.representative +
        coordinatePairing displacement (fun axis => factors axis - saved.representative axis) := by
    dsimp only [coordinatePairing]
    ring1
  rw [separate]
  exact add_contains _ _ (projectedRange_contains (box := box) index saved.representative firstVertex lastVertex fiber)
    (saved.residualRange_contains index fiber factors inside)

/-- The correlated interval contains an exact factor of every original restricted difference. -/
public theorem restrict_correlated_factor (saved : SecantRanges equation box) (index : Fin 6)
    {labels : Fin 4 → Bool} (firstVertex : {vertex : Fin 4 // labels vertex = false})
    (lastVertex : {vertex : Fin 4 // labels vertex = true}) (fiber : Tetrahedron.Fiber labels) {first last : Rational}
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) :
    ∃ slope, (saved.correlatedDirection index firstVertex lastVertex).Contains slope ∧
      fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) last -
        fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) first = (last - first) * slope := by
  rcases saved.restrict_coordinateFactors index fiber firstInside lastInside with ⟨factors, inside, read⟩
  exact ⟨_, saved.correlatedDirection_contains index firstVertex lastVertex fiber factors inside, read⟩

/-- Select one endpoint of the indicated original interval. -/
private def intervalEnd (bounds : Bounds) (upper : Bool) : Rational :=
  if upper then bounds.upper else bounds.lower

/-- Select one of the eight endpoint vectors of the original coordinate-secant intervals. -/
private def endpointVector (saved : SecantRanges equation box) (first middle last : Bool) (axis : Fin 3) :
    Rational :=
  let upper := Fin.cases first (Fin.cases middle (Fin.cases last Fin.elim0)) axis
  intervalEnd (saved axis).range upper

/-- The endpoint hull contains the range selected by any one Boolean index. -/
private theorem hull_selected (range : Bool → Bounds) (endIndex : Bool) {value : Rational}
    (inside : (range endIndex).Contains value) :
    (hull (range false) (range true)).Contains value := by
  cases endIndex
  · exact hull_contains_left _ _ inside
  · exact hull_contains_right _ _ inside

/-- Hull the eight scalar ranges in coordinate endpoint order. -/
private def endpointHull (range : Bool → Bool → Bool → Bounds) : Bounds :=
  let last a b := hull (range a b false) (range a b true)
  let middle a := hull (last a false) (last a true)
  hull (middle false) (middle true)

/-- Every selected endpoint range belongs to the retained hull. -/
private theorem endpointHull_contains (range : Bool → Bool → Bool → Bounds)
    (first middle last : Bool) {value : Rational} (inside : (range first middle last).Contains value) :
    (endpointHull range).Contains value := by
  have one := hull_selected (range first middle) last inside
  have two := hull_selected (fun choice => hull (range first choice false) (range first choice true)) middle one
  exact hull_selected (fun choice => hull (hull (range choice false false) (range choice false true))
    (hull (range choice true false) (range choice true true))) first two

/-- For a fixed displacement the two products with selected endpoints bound the exact factor product. -/
private theorem product_endpoint_bounds (bounds : Bounds) (displacement factor : Rational)
    (inside : bounds.Contains factor) :
    displacement * intervalEnd bounds (!decide (0 ≤ displacement)) ≤ displacement * factor ∧
      displacement * factor ≤ displacement * intervalEnd bounds (decide (0 ≤ displacement)) := by
  by_cases forward : 0 ≤ displacement
  · rw [decide_eq_true forward]
    exact ⟨Arithmetic.mul_le_mul_of_nonneg_left_direct inside.1 forward,
      Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2 forward⟩
  · rw [decide_eq_false_iff_not.mpr forward]
    have reverse := (Arithmetic.lt_of_not_ge_direct forward).le
    exact ⟨Arithmetic.mul_le_mul_of_nonpositive_left inside.2 reverse,
      Arithmetic.mul_le_mul_of_nonpositive_left inside.1 reverse⟩

/-- Project the two original faces against all endpoints of the actual coordinate-secant intervals.

The hull uses eight linear projections. Each projection keeps the affine
relation between the original coordinates throughout each labeled face.
-/
public def endpointDirection (saved : SecantRanges equation box) (index : Fin 6) {labels : Fin 4 → Bool}
    (first : {vertex : Fin 4 // labels vertex = false}) (last : {vertex : Fin 4 // labels vertex = true}) : Bounds :=
  endpointHull (fun a b c => projectedRange (box := box) index (saved.endpointVector a b c) first last)

/-- The endpoint projections bound the original displacement pairing for any admitted coordinate factors. -/
public theorem endpointDirection_contains (saved : SecantRanges equation box) (index : Fin 6)
    {labels : Fin 4 → Bool} (first : {vertex : Fin 4 // labels vertex = false})
    (last : {vertex : Fin 4 // labels vertex = true}) (fiber : Tetrahedron.Fiber labels)
    (factors : Fin 3 → Rational) (inside : ∀ axis, (saved axis).range.Contains (factors axis)) :
    (saved.endpointDirection index first last).Contains
      (coordinatePairing (fiberDisplacement fiber (box.tetrahedronVertices index)) factors) := by
  let displacement := fiberDisplacement fiber (box.tetrahedronVertices index)
  let sign := fun axis => decide (0 ≤ displacement axis)
  let ranges := fun a b c => projectedRange (box := box) index (saved.endpointVector a b c) first last
  have paid (axis : Fin 3) := product_endpoint_bounds (saved axis).range (displacement axis) (factors axis)
    (inside axis)
  have lower := endpointHull_contains ranges (!sign 0) (!sign 1) (!sign 2)
    (projectedRange_contains (box := box) index (saved.endpointVector (!sign 0) (!sign 1) (!sign 2)) first last fiber)
  have upper := endpointHull_contains ranges (sign 0) (sign 1) (sign 2)
    (projectedRange_contains (box := box) index (saved.endpointVector (sign 0) (sign 1) (sign 2)) first last fiber)
  change (endpointHull ranges).Contains (coordinatePairing displacement factors)
  constructor
  · refine lower.1.trans ?_
    exact Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (paid 0).1 (paid 1).1) (paid 2).1
  · exact (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (paid 0).2 (paid 1).2) (paid 2).2).trans upper.2

/-- The endpoint hull contains an exact secant factor of every original restricted difference. -/
public theorem restrict_endpoint_factor (saved : SecantRanges equation box) (index : Fin 6)
    {labels : Fin 4 → Bool} (firstVertex : {vertex : Fin 4 // labels vertex = false})
    (lastVertex : {vertex : Fin 4 // labels vertex = true}) (fiber : Tetrahedron.Fiber labels) {first last : Rational}
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) :
    ∃ slope, (saved.endpointDirection index firstVertex lastVertex).Contains slope ∧
      fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) last -
        fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) first = (last - first) * slope := by
  rcases saved.restrict_coordinateFactors index fiber firstInside lastInside with ⟨factors, inside, read⟩
  exact ⟨_, saved.endpointDirection_contains index firstVertex lastVertex fiber factors inside, read⟩

end Purelib.Geometry.Surfaces.Implicit.SecantRanges
