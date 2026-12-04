module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.GaussMap.Projective.Atlas
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Finite displacement in a retained dominant normal chart -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.DominantChart

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Plane (Point)

/-- Read any nearby normal in the earlier normal's same ordered projective axes. -/
@[expose] public def read {normal : Fin 3 → Rational} (chart : DominantChart normal)
    (next : Fin 3 → Rational) : Point Rational :=
  let pivot := next chart.axis
  ⟨next (graphAxes chart.axis).t / pivot, next (graphAxes chart.axis).r / pivot⟩

/-- A coordinate displacement smaller than the original pivot leaves a positive modulus floor. -/
public theorem floor_le_next {first last motion : Rational} (gap : ratAbs (last - first) ≤ motion) :
    ratAbs first - motion ≤ ratAbs last := by
  apply Arithmetic.sub_le_iff_le_add_direct.mpr
  calc
    ratAbs first = ratAbs (last + -(last - first)) := by congr 1; ring1
    _ ≤ ratAbs last + ratAbs (-(last - first)) := Bounds.Abs.abs_add_le_direct _ _
    _ ≤ ratAbs last + motion :=
      Arithmetic.add_le_add_direct le_rfl ((Bounds.Abs.abs_neg_direct _).trans_le gap)

/-- A coordinate displacement smaller than the original pivot preserves the original ray sign. -/
public theorem samePivotSign {first last motion : Rational} (gap : ratAbs (last - first) ≤ motion)
    (positive : 0 < ratAbs first - motion) : (0 < last ↔ 0 < first) := by
  have small := Arithmetic.lt_of_sub_pos_direct positive
  constructor
  · intro lastPositive
    by_cases firstPositive : 0 < first
    · exact firstPositive
    · have firstNonpositive := Arithmetic.le_of_not_gt_direct firstPositive
      rw [Bounds.Abs.abs_of_nonpositive firstNonpositive] at small
      have below : -first ≤ last - first := by
        calc
          -first = 0 - first := by ring1
          _ ≤ last - first := Arithmetic.sub_le_sub_right_direct lastPositive.le _
      exact (small.2 ((below.trans (Basic.le_max_left _ _)).trans gap)).elim
  · intro firstPositive
    by_cases lastPositive : 0 < last
    · exact lastPositive
    · have lastNonpositive := Arithmetic.le_of_not_gt_direct lastPositive
      rw [Bounds.Abs.abs_of_nonnegative firstPositive.le] at small
      have below : first ≤ -(last - first) := by
        rw [show -(last - first) = first - last by ring1]
        exact (show first = first - 0 by ring1).trans_le
          (Arithmetic.sub_le_sub_left_direct lastNonpositive _)
      exact (small.2 ((below.trans (Basic.le_max_right _ _)).trans gap)).elim

/-- Clearing the new pivot bounds the projective movement by the actual changes of both coordinates. -/
private theorem ratioShift {firstCoordinate firstPivot firstRatio lastCoordinate lastPivot motion floor : Rational}
    (read : firstRatio * firstPivot = firstCoordinate) (ratioBound : ratAbs firstRatio ≤ 1)
    (coordinateGap : ratAbs (lastCoordinate - firstCoordinate) ≤ motion)
    (pivotGap : ratAbs (lastPivot - firstPivot) ≤ motion)
    (floorPositive : 0 < floor) (pivotFloor : floor ≤ ratAbs lastPivot) :
    ratAbs (lastCoordinate / lastPivot - firstRatio) ≤ (2 * motion) / floor := by
  have nonzero : lastPivot ≠ 0 := by
    intro vanished
    have impossible := floorPositive.trans_le pivotFloor
    rw [vanished, Bounds.Abs.abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0)] at impossible
    exact impossible.false
  let delta := lastCoordinate / lastPivot - firstRatio
  have linear :
      delta * lastPivot = (lastCoordinate - firstCoordinate) + -(firstRatio * (lastPivot - firstPivot)) := by
    calc
      delta * lastPivot = lastCoordinate / lastPivot * lastPivot - firstRatio * lastPivot := by
        dsimp only [delta]
        ring1
      _ = (lastCoordinate - firstCoordinate) + -(firstRatio * (lastPivot - firstPivot)) := by
        rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero, ← read]
        ring1
  have product : ratAbs (-(firstRatio * (lastPivot - firstPivot))) ≤ motion := by
    rw [Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_mul_direct]
    exact ((Arithmetic.mul_le_mul_direct ratioBound pivotGap
      (Arithmetic.abs_nonneg_direct _) (by decide : (0 : Rational) ≤ 1))).trans_eq
        (Fraction.Field.one_mul _)
  apply (Field.le_div_iff_pos floorPositive).mpr
  calc
    ratAbs delta * floor ≤ ratAbs delta * ratAbs lastPivot :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct pivotFloor (Arithmetic.abs_nonneg_direct _)
    _ = ratAbs (delta * lastPivot) := (Bounds.Abs.abs_mul_direct _ _).symm
    _ = _ := congrArg ratAbs linear
    _ ≤ _ := (Bounds.Abs.abs_add_le_direct _ _).trans
      ((Arithmetic.add_le_add_direct coordinateGap product).trans_eq (by ring1))

/-- A checked modulus floor on the new pivot pays both ratios in the original dominant chart. -/
public theorem read_shift_le_of_floor {normal : Fin 3 → Rational} (chart : DominantChart normal)
    {next : Fin 3 → Rational} {motion floor : Rational}
    (gap : ∀ axis, ratAbs (next axis - normal axis) ≤ motion)
    (positive : 0 < floor) (bounded : floor ≤ ratAbs (next chart.axis)) :
    let radius := 2 * motion / floor
    ratAbs ((chart.read next).x - chart.point.x) ≤ radius ∧
      ratAbs ((chart.read next).y - chart.point.y) ≤ radius := by
  dsimp only [read]
  exact ⟨ratioShift chart.x_mul_pivot chart.point_in_square.1 (gap _) (gap _) positive bounded,
    ratioShift chart.y_mul_pivot chart.point_in_square.2 (gap _) (gap _) positive bounded⟩

/-- Both actual nearby projective ratios lie within the same rational displacement budget.

The original dominant chart bounds its original ratios by one. A
common original normal-entry displacement pays changes of both the
numerator and pivot. The positive remainder of the original pivot
magnitude is the lower floor of the new denominator.
-/
public theorem read_shift_le {normal : Fin 3 → Rational} (chart : DominantChart normal)
    {next : Fin 3 → Rational} {motion : Rational} (gap : ∀ axis, ratAbs (next axis - normal axis) ≤ motion)
    (positive : 0 < ratAbs (normal chart.axis) - motion) :
    let radius := 2 * motion / (ratAbs (normal chart.axis) - motion)
    ratAbs ((chart.read next).x - chart.point.x) ≤ radius ∧
      ratAbs ((chart.read next).y - chart.point.y) ≤ radius :=
  read_shift_le_of_floor chart gap positive (floor_le_next (gap chart.axis))

end Purelib.Geometry.Surfaces.Implicit.GaussMap.DominantChart
