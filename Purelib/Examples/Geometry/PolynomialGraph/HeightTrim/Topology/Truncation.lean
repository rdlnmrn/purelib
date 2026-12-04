module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Boundary
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Exact finite disk truncations of the original nonrational height trim -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip (Slabs)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialPosition)

/-- The top wall of the original trim at any admitted truncated horizontal coordinate. -/
@[expose] public def profile (x : Rational) : Rational :=
  if x ≤ 1 / 2 then 1 else (levelPoint x).y

/-- The actual top wall changes at the original rational top meet. -/
public theorem profile_before {x : Rational} (before : x ≤ 1 / 2) : profile x = 1 :=
  ite_eq_left before

/-- The exact level curve supplies the actual upper wall from the top meet onwards. -/
public theorem profile_after {x : Rational} (after : (1 / 2 : Rational) ≤ x) :
    profile x = (levelPoint x).y := by
  unfold profile
  by_cases before : x ≤ 1 / 2
  · rw [ite_eq_left before, Basic.le_antisymm _ _ before after]
    decide +kernel
  · exact ite_eq_right before

/-- A positive horizontal fiber belongs below the level exactly below its rational ordinate. -/
private theorem le_level_iff {x : Rational} (positive : 0 < x) (y : Rational) :
    y ≤ (levelPoint x).y ↔ fiber y x ≤ 1 / 2 := by
  let square := x * x
  have squared := Arithmetic.mul_pos_direct positive positive
  have shifted : y ≤ (levelPoint x).y ↔ 1 + y ≤ (1 / 2) / square := by
    constructor
    · intro inside
      exact (Arithmetic.add_le_add_direct (show (1 : Rational) ≤ 1 from le_rfl) inside).trans_eq (by
        dsimp only [levelPoint, square]
        ring1)
    · intro inside
      have down := Arithmetic.sub_le_sub_right_direct inside 1
      exact (show y = 1 + y - 1 by ring1).trans_le down
  have scaled := Field.le_div_iff_pos (denominator := square) squared (left := 1 + y) (right := 1 / 2)
  exact shifted.trans (scaled.trans ⟨fun bound => (show fiber y x = (1 + y) * square by unfold fiber square; ring1)
    ▸ bound, fun bound => (show (1 + y) * square = fiber y x by unfold fiber square; ring1) ▸ bound⟩)

/-- The exact upper-wall comparison is the original ambient trim and unit top constraint. -/
public theorem profile_le_iff {x y : Rational} (nonnegative : 0 ≤ x) :
    y ≤ profile x ↔ y ≤ 1 ∧ fiber y x ≤ 1 / 2 := by
  by_cases before : x ≤ 1 / 2
  · rw [profile_before before]
    constructor
    · intro inside
      have heightBound := (fiber_le_of_y_le x inside).trans
        (fiber_le_of_x_le (by decide +kernel : (0 : Rational) ≤ 1) nonnegative before)
      exact ⟨inside, heightBound.trans_eq (show fiber 1 (1 / 2) = 1 / 2 by decide +kernel)⟩
    · exact And.left
  · have after := Arithmetic.lt_of_not_ge_direct before
    have xPositive := (show (0 : Rational) < 1 / 2 by decide +kernel).trans after
    rw [profile_after after.le]
    constructor
    · intro below
      have heightBound := (le_level_iff xPositive y).mp below
      refine ⟨Arithmetic.le_of_not_gt_direct fun above => ?_, heightBound⟩
      have rise := fiber_lt_of_x_lt (y := 1) (by decide +kernel) (by decide +kernel) after
      have higher := (show (1 / 2 : Rational) = fiber 1 (1 / 2) by decide +kernel).trans_lt rise
      exact higher.not_ge ((fiber_le_of_y_le x above.le).trans heightBound)
    · intro inside
      exact (le_level_iff xPositive y).mpr inside.2

namespace Slab

variable {depth : Nat} (saved : Slab unit depth)

/-- The reference rectangle ends at the actual inside marker of the original bottom bracket. -/
@[expose] public def truncationBox : Box :=
  ⟨0, saved.lower.interval.lower, 0, 1,
    (by decide +kernel : (0 : Rational) ≤ 1 / 2).trans saved.refines.1.1, by decide +kernel⟩

/-- The original trim truncated only at the current original bottom marker. -/
@[expose] public def Truncated (point : Point Rational) : Prop :=
  Trimmed (polynomialPosition height 2 point) ∧ point.x ≤ saved.lower.interval.lower

/-- The actual retained horizontal coordinate has strictly positive admissible height. -/
public theorem profile_positive {x : Rational} (beforeEnd : x ≤ saved.lower.interval.lower) :
    0 < profile x := by
  by_cases first : x ≤ 1 / 2
  · rw [profile_before first]
    decide +kernel
  · have after := Arithmetic.lt_of_not_ge_direct first
    have positive := (show (0 : Rational) < 1 / 2 by decide +kernel).trans after
    let wall := (levelPoint saved.lower.interval.lower).y
    have wallPositive : 0 < wall := saved.bottomBracket_arc_gap.1
    have markerPositive := positive.trans_le beforeEnd
    have identical := levelPoint_height markerPositive
    have bounded : fiber wall x ≤ 1 / 2 :=
      (fiber_le_of_x_le wallPositive.le positive.le beforeEnd).trans identical.le
    exact wallPositive.trans_le ((profile_le_iff positive.le).mpr
      ⟨((trimmed_position _).mp saved.bottomBracket_inner_arc).1.2.2.2, bounded⟩)

/-- The exact rational map preserves each original abscissa and scales the ordinate below the true profile. -/
@[expose] public def truncationLift (point : Point Rational) : Point Rational :=
  ⟨point.x, profile point.x * point.y⟩

/-- The retained positive width explicitly inverts the original fiber transport. -/
@[expose] public def truncationLower (point : Point Rational) : Point Rational :=
  ⟨point.x, point.y / profile point.x⟩

/-- Lift every reference point to the exact independently prescribed original truncation. -/
public theorem truncationLift_inside (saved : Slab unit depth) (point : Point Rational)
    (inside : saved.truncationBox.Contains ⟨point.x, point.y⟩) : saved.Truncated (truncationLift point) := by
  have xBefore : point.x ≤ saved.lower.interval.lower := inside.2.1
  have xNonnegative : 0 ≤ point.x := inside.1
  have yNonnegative : 0 ≤ point.y := inside.2.2.1
  have yBefore : point.y ≤ 1 := inside.2.2.2
  have height := saved.profile_positive xBefore
  have up : profile point.x * point.y ≤ profile point.x :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct yBefore height.le).trans_eq (by ring1)
  have original := profile_le_iff xNonnegative |>.mp up
  have xUpper : point.x ≤ 1 := xBefore.trans (saved.lower.interval.valid.trans saved.refines.1.2)
  exact ⟨(trimmed_position _).mpr
    ⟨⟨xNonnegative, xUpper, Arithmetic.mul_nonneg_direct height.le yNonnegative, original.1⟩, original.2⟩,
    xBefore⟩

/-- Lower each point of the actual independent truncation into the original finite reference rectangle. -/
public theorem truncationLower_inside (point : Point Rational) (inside : saved.Truncated point) :
    saved.truncationBox.Contains ⟨(truncationLower point).x, (truncationLower point).y⟩ := by
  have original := (trimmed_position point).mp inside.1
  have xNonnegative : 0 ≤ point.x := original.1.1
  have height := saved.profile_positive inside.2
  have below := (profile_le_iff xNonnegative).mpr ⟨original.1.2.2.2, original.2⟩
  refine ⟨xNonnegative, inside.2, Field.div_nonneg_direct original.1.2.2.1 height.le, ?_⟩
  exact (Field.div_le_iff_pos height).mpr (below.trans_eq (Fraction.Field.one_mul _).symm)

/-- The exact transported coordinate is inverted on both the original and reference fiber. -/
public theorem truncation_roundtrip (point : Point Rational) (beforeEnd : point.x ≤ saved.lower.interval.lower) :
    truncationLower (truncationLift point) = point ∧ truncationLift (truncationLower point) = point := by
  have positive := saved.profile_positive beforeEnd
  constructor
  · refine Point.ext rfl ?_
    change (profile point.x * point.y) / profile point.x = point.y
    apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne', Fraction.Field.mul_comm]
  · refine Point.ext rfl ?_
    change profile point.x * (point.y / profile point.x) = point.y
    rw [Fraction.Field.mul_comm]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'

/-- The existing oriented slab topology of the same reference domain uses the actual top switch as its seam. -/
public def truncationSlabs : Slabs (GraphStrip.ofBox saved.truncationBox) [1 / 2] :=
  Slabs.ofCuts _ _ ((show (0 : Rational) < 1 / 2 by decide +kernel).trans_le saved.refines.1.1)

/-- The original cell counts compute Euler one on each exact finite rational disk truncation. -/
public theorem truncation_euler : saved.truncationSlabs.triangulation.eulerCharacteristic = 1 :=
  saved.truncationSlabs.eulerCharacteristic

/-- The common full-height reference seam maps to the same original physical seam without rescaling. -/
public theorem truncationLift_seam (y : Rational) :
    truncationLift ⟨1 / 2, y⟩ = ⟨1 / 2, y⟩ := by
  refine Point.ext rfl ?_
  change profile (1 / 2) * y = y
  rw [profile_before le_rfl, Fraction.Field.one_mul]

/-- The first upper boundary reads the original unit-square top in its original horizontal coordinate. -/
public theorem truncationLift_top {x : Rational} (before : x ≤ 1 / 2) :
    truncationLift ⟨x, 1⟩ = ⟨x, 1⟩ := by
  refine Point.ext rfl ?_
  change profile x * 1 = 1
  rw [profile_before before, Fraction.Field.mul_one_direct]

/-- The right upper boundary is exactly the original directed level arc, including its inside endpoint. -/
public theorem truncationLift_arc {x : Rational} (after : (1 / 2 : Rational) ≤ x) :
    truncationLift ⟨x, 1⟩ = levelPoint x := by
  refine Point.ext rfl ?_
  change profile x * 1 = (levelPoint x).y
  rw [profile_after after, Fraction.Field.mul_one_direct]

/-- The bottom boundary keeps the original horizontal coordinate and ordinate zero. -/
public theorem truncationLift_bottom (x : Rational) : truncationLift ⟨x, 0⟩ = ⟨x, 0⟩ :=
  Point.ext rfl (Fraction.Field.mul_zero_direct _)

/-- The original vertical right cap has a proved height bounded by the shared bottom bracket. -/
public theorem truncationLift_cap_height :
    0 < (truncationLift ⟨saved.lower.interval.lower, 1⟩).y ∧
      (truncationLift ⟨saved.lower.interval.lower, 1⟩).y ≤ 8 * saved.lower.interval.width := by
  rw [truncationLift_arc saved.refines.1.1]
  exact saved.bottomBracket_arc_gap

end Slab

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
