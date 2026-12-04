module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Coverage
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Quarter
import Purelib.RationalFunctions.Curve.Canonical.Circle.Inverse
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Data.Vector.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Original retained rational boundaries of closed disk sectors

A certified view adopts a supplied original vector of radial, circle and
return-radial curves. Its original finite coefficient owners remain stored
entries. The interval, quotient readings and boundary laws use those same
entries without rebuilding circle or line curves at parameter evaluation.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical zero_re zero_im mul_re mul_im)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical

/-- The actual parameter interval of each original radial or quarter-circle boundary occurrence. -/
@[expose] def interval : Purelib.Data.Rat.Interval := ⟨0, 1, by decide⟩

/-- The original quadrant axis reads its same two coordinates in the Gaussian curve carrier. -/
@[expose] def base (index : Quadrant) : Canonical := ⟨(Quadrant.axis index).x, (Quadrant.axis index).y⟩

/-- The three original rational boundary curves of an indexed sector are radial out, circle arc and radial back. -/
@[expose] def boundaryFormula (index : Quadrant) (side : Fin 3) : RationalCurve :=
  if side.val = 0 then Line.segment 0 (base index)
  else if side.val = 1 then Circle.circle (base index)
  else Line.segment (base (Quadrant.next index)) 0

/-- The original four-by-three boundary coefficient bank retains its finite vector parents and bounded indices. -/
abbrev BoundaryData := VectorData (VectorData RationalCurve 3) 4

/-- Each original boundary-bank occurrence has the actual corresponding line or circle coefficient owner. -/
@[expose] def BoundaryLaw (curves : BoundaryData) : Prop :=
  ∀ index side, (curves.get index).get side = boundaryFormula index side

/-- A certified view retains the supplied original boundary coefficient bank and its exact occurrence readbacks.

The existing rational curve already owns each numerator and denominator.
This view has a distinct cache boundary: all twelve original curve entries
are stored once with their quadrant and side indices. It creates no second
curve or curved-cell record, and downstream reads consume this same bank.
-/
@[expose] def Boundaries : Type := { curves : BoundaryData // BoundaryLaw curves }

namespace Boundaries

/-- Adopt the same supplied original boundary coefficient vector with its actual occurrence readback evidence. -/
@[expose] def ofCurves (curves : BoundaryData) (law : BoundaryLaw curves) : Boundaries := ⟨curves, law⟩

/-- Construct the twelve original line/circle coefficient entries once in their retained bounded bank. -/
@[expose] def ofQuadrants : Boundaries :=
  let curves := vectorOfFn (fun index => vectorOfFn (fun side => boundaryFormula index side))
  ⟨curves, fun index side => by
    change (vectorOfFn (fun index => vectorOfFn (fun side => boundaryFormula index side)) index).get side = _
    rewrite [vectorOfFn_apply]
    exact vectorOfFn_apply _ side⟩

/-- Read one exact original curve occurrence from its same retained bank and bounded indices. -/
@[expose] def curve (boundaries : Boundaries) (index : Quadrant) (side : Fin 3) : RationalCurve :=
  (boundaries.val.get index).get side

/-- The original bank occurrence retains the same exact line/circle expression readback. -/
theorem curve_eq (boundaries : Boundaries) (index : Quadrant) (side : Fin 3) :
    boundaries.curve index side = boundaryFormula index side := boundaries.property index side

/-- The same stored first occurrence is its original outward radial segment. -/
theorem radial_out_curve (boundaries : Boundaries) (index : Quadrant) :
    boundaries.curve index 0 = Line.segment 0 (base index) := boundaries.curve_eq index 0

/-- The same stored middle occurrence is its original quarter-circle curve owner. -/
theorem arc_curve (boundaries : Boundaries) (index : Quadrant) :
    boundaries.curve index 1 = Circle.circle (base index) := boundaries.curve_eq index 1

/-- The same stored final occurrence is its original returning radial segment. -/
theorem radial_in_curve (boundaries : Boundaries) (index : Quadrant) :
    boundaries.curve index 2 = Line.segment (base (Quadrant.next index)) 0 := boundaries.curve_eq index 2

/-- Read one actual boundary point from its original stored curve at the supplied rational parameter. -/
@[expose] def point (boundaries : Boundaries) (index : Quadrant) (side : Fin 3)
    (parameter : Rational) : Point Rational :=
  let original := boundaries.curve index side
  let value := original.point parameter
  ⟨value.re, value.im⟩

/-- All same original stored curve denominators remain nonzero at every actual parameter, including the chart center. -/
theorem defined (boundaries : Boundaries) (index : Quadrant) (side : Fin 3) (parameter : Rational) :
    (boundaries.curve index side).denominatorAt parameter ≠ 0 := by
  have positions : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2 := by decide
  rcases positions side with rfl | rfl | rfl
  · rewrite [boundaries.radial_out_curve]
    exact Line.segment_defined _ _ _
  · rewrite [boundaries.arc_curve]
    exact Circle.circle_denominator_ne _ _
  · rewrite [boundaries.radial_in_curve]
    exact Line.segment_defined _ _ _

/-- The original outward radial point is the actual scalar contraction of its same original quadrant axis. -/
theorem radial_out_point (boundaries : Boundaries) (index : Quadrant) (parameter : Rational) :
    boundaries.point index 0 parameter = Point.Vector.scale parameter (Quadrant.axis index) := by
  dsimp only [point]
  rewrite [boundaries.radial_out_curve, Line.segment_point]
  dsimp only [base, Point.Vector.scale]
  apply Point.ext <;> simp only [zero_re, zero_im] <;> ring1

/-- The original returning radial point is the actual reversed contraction of its same original terminal axis. -/
theorem radial_in_point (boundaries : Boundaries) (index : Quadrant) (parameter : Rational) :
    boundaries.point index 2 parameter = Point.Vector.scale (1 - parameter) (Quadrant.axis (Quadrant.next index)) := by
  dsimp only [point]
  rewrite [boundaries.radial_in_curve, Line.segment_point]
  dsimp only [base, Point.Vector.scale]
  apply Point.ext <;> simp only [zero_re, zero_im] <;> ring1

/-- The same stored arc reads the actual original circle point at its original base and supplied parameter. -/
theorem arc_point (boundaries : Boundaries) (index : Quadrant) (parameter : Rational) :
    boundaries.point index 1 parameter =
      (⟨((Circle.circle (base index)).point parameter).re,
        ((Circle.circle (base index)).point parameter).im⟩ : Point Rational) := by
  dsimp only [point]
  rewrite [boundaries.arc_curve]
  rfl

/-- The original stored circle occurrence is the same actual quarter rotation of the unit-base circle point. -/
theorem arc_rotate (boundaries : Boundaries) (index : Quadrant) (parameter : Rational) :
    boundaries.point index 1 parameter = Quadrant.rotate index
      ⟨((Circle.circle 1).point parameter).re, ((Circle.circle 1).point parameter).im⟩ := by
  rewrite [boundaries.arc_point, Circle.circle_point_scale]
  have indices : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;>
    simp only [-eq_self, -iff_self, base, Quadrant.axis, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three, mul_re, mul_im] <;> apply Point.ext <;> ring1

/-- The original stored arc has the actual rational quarter-circle coordinate readback. -/
theorem arc_coordinates (boundaries : Boundaries) (index : Quadrant) (parameter : Rational) :
    boundaries.point index 1 parameter = Quadrant.rotate index
      ⟨(1 - parameter ^ 2) / (parameter ^ 2 + 1), (2 * parameter) / (parameter ^ 2 + 1)⟩ := by
  rewrite [boundaries.arc_rotate]
  have coordinates := Circle.circle_one_coordinates parameter
  rewrite [coordinates.1, coordinates.2]
  rfl

/-- Every actual point of the same original stored circle occurrence has squared radius one. -/
theorem arc_radius (boundaries : Boundaries) (index : Quadrant) (parameter : Rational) :
    radiusSquared.eval (Point.environment (boundaries.point index 1 parameter)) = 1 := by
  rewrite [radiusSquared_eval, boundaries.arc_point]
  have norm := Circle.normSq_circle_point (base index) parameter
  change _ = _ at norm
  change _ = 1
  exact norm.trans (Quadrant.axis_radius index)

/-- The actual original stored quarter arc stays in its same closed disk sector on the retained interval. -/
theorem arc_contains (boundaries : Boundaries) (index : Quadrant) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) : Contains index (boundaries.point index 1 parameter) := by
  constructor
  · change radiusSquared.eval (Point.environment (boundaries.point index 1 parameter)) ≤ 1
    rewrite [boundaries.arc_radius]
    exact Fraction.Order.Basic.le_refl 1
  · rewrite [boundaries.arc_coordinates]
    apply (Quadrant.contains_rotate index _).mpr
    have square : parameter ^ 2 ≤ 1 := by
      have multiplied := Arithmetic.mul_le_mul_of_nonneg_right_direct upper lower
      have one : (1 : Rational) * parameter = parameter := by ring1
      rewrite [one] at multiplied
      have power : parameter ^ 2 = parameter * parameter := by ring1
      rewrite [power]
      exact multiplied.trans upper
    have denominator : 0 ≤ parameter ^ 2 + 1 := by
      have added := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct parameter)
        (show (0 : Rational) ≤ 1 by decide)
      have zero : (0 : Rational) + 0 = 0 := by ring1
      rewrite [zero] at added
      exact added
    exact ⟨Fraction.Order.Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct square) denominator,
      Fraction.Order.Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) lower) denominator⟩

/-- The original stored quarter-circle points belong to the actual circle portion of the same sector boundary. -/
theorem arc_boundary (boundaries : Boundaries) (index : Quadrant) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) : OnBoundary index (boundaries.point index 1 parameter) :=
  ⟨boundaries.arc_contains index parameter lower upper, Or.inr (Or.inr (boundaries.arc_radius index parameter))⟩

/-- The actual original quarter arc joins its initial and counterclockwise terminal axes. -/
theorem arc_endpoints (boundaries : Boundaries) (index : Quadrant) :
    boundaries.point index 1 0 = Quadrant.axis index ∧
      boundaries.point index 1 1 = Quadrant.axis (Quadrant.next index) := by
  constructor
  · rewrite [boundaries.arc_coordinates]
    have point : (⟨(1 - (0 : Rational) ^ 2) / (0 ^ 2 + 1), (2 * 0) / (0 ^ 2 + 1)⟩ : Point Rational) =
        ⟨1, 0⟩ := by apply Point.ext <;> decide
    rewrite [point]
    rfl
  · rewrite [boundaries.arc_coordinates, Quadrant.next_axis]
    have point : (⟨(1 - (1 : Rational) ^ 2) / (1 ^ 2 + 1), (2 * 1) / (1 ^ 2 + 1)⟩ : Point Rational) =
        ⟨0, 1⟩ := by apply Point.ext <;> decide
    rewrite [point]
    rfl

/-- Compute the actual primary-circle parameter from the same original point after its quadrant inverse rotation. -/
@[expose] def arcParameter (index : Quadrant) (original : Point Rational) : Rational :=
  let point := Quadrant.unrotate index original
  point.y / (1 + point.x)

/-- Every original unit-radius point of the quadrant has its computed parameter in the same stored quarter arc.

The original inverse quarter rotation supplies nonnegative coordinates.
The actual primary-circle coverage theorem reads the same supplied point,
and its imaginary-coordinate sign restricts the parameter to the unit interval.
No radial inverse is assumed.
-/
theorem arc_covers (boundaries : Boundaries) (index : Quadrant) (original : Point Rational)
    (radius : radiusSquared.eval (Point.environment original) = 1)
    (quadrant : Quadrant.Contains index original) :
    0 ≤ arcParameter index original ∧ arcParameter index original ≤ 1 ∧
      boundaries.point index 1 (arcParameter index original) = original := by
  let point := Quadrant.unrotate index original
  let unit : Canonical := ⟨point.x, point.y⟩
  have norm : Purelib.Data.Gaussian.Norm.Basic.normSq unit = 1 := by
    change point.x ^ 2 + point.y ^ 2 = 1
    rewrite [pow_two, pow_two]
    dsimp only [point]
    rewrite [Quadrant.unrotate_radius]
    rewrite [radiusSquared_eval] at radius
    exact radius
  have coverage := Circle.primaryUnitCircle_covers unit norm quadrant.1
  have scalePositive : 0 < 1 + point.x := by
    have added := Arithmetic.add_lt_add_right_direct (show (0 : Rational) < 1 by decide) point.x
    have zero : (0 : Rational) + point.x = point.x := by ring1
    rewrite [zero] at added
    exact quadrant.1.trans_lt added
  refine ⟨Fraction.Order.Field.div_nonneg_direct quadrant.2 scalePositive.le, coverage.2.1, ?_⟩
  have value : (Circle.circle 1).point (arcParameter index original) = unit := coverage.2.2
  rewrite [boundaries.arc_rotate, value]
  exact Quadrant.rotate_unrotate index original

/-- Both original unit axes belong to the same actual closed chart sector. -/
theorem contains_axes (index : Quadrant) :
    Contains index (Quadrant.axis index) ∧ Contains index (Quadrant.axis (Quadrant.next index)) := by
  have disk (axisIndex : Quadrant) : InDisk (Quadrant.axis axisIndex) := by
    change radiusSquared.eval (Point.environment (Quadrant.axis axisIndex)) ≤ 1
    rewrite [radiusSquared_eval, Quadrant.axis_radius]
    exact Fraction.Order.Basic.le_refl 1
  exact ⟨⟨disk index, Quadrant.contains_axis index⟩,
    ⟨disk (Quadrant.next index), Quadrant.contains_next_axis index⟩⟩

/-- The actual stored outward radial points remain in the same closed sector, including the chart center. -/
theorem radial_out_contains (boundaries : Boundaries) (index : Quadrant) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) : Contains index (boundaries.point index 0 parameter) := by
  rewrite [boundaries.radial_out_point]
  exact contains_scale index _ (contains_axes index).1 parameter lower upper

/-- The actual stored returning radial points remain in the same closed sector, including the chart center. -/
theorem radial_in_contains (boundaries : Boundaries) (index : Quadrant) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) : Contains index (boundaries.point index 2 parameter) := by
  rewrite [boundaries.radial_in_point]
  have reversedUpper : 1 - parameter ≤ 1 := by
    have subtracted := Arithmetic.add_le_add_right_direct
      (Arithmetic.neg_le_neg_direct lower) 1
    have zero : -(0 : Rational) + 1 = 1 := by ring1
    have difference : -parameter + 1 = 1 - parameter := by ring1
    rewrite [zero, difference] at subtracted
    exact subtracted
  exact contains_scale index _ (contains_axes index).2 (1 - parameter)
    (Arithmetic.sub_nonneg_direct upper) reversedUpper

/-- The two same stored radial occurrences read their actual center and unit-axis endpoints. -/
theorem radial_endpoints (boundaries : Boundaries) (index : Quadrant) :
    (boundaries.point index 0 0 = ⟨0, 0⟩ ∧ boundaries.point index 0 1 = Quadrant.axis index) ∧
      (boundaries.point index 2 0 = Quadrant.axis (Quadrant.next index) ∧
        boundaries.point index 2 1 = ⟨0, 0⟩) := by
  constructor
  · rewrite [boundaries.radial_out_point, boundaries.radial_out_point]
    exact scale_endpoints _
  · rewrite [boundaries.radial_in_point, boundaries.radial_in_point]
    have first : (1 : Rational) - 0 = 1 := by ring1
    have second : (1 : Rational) - 1 = 0 := by ring1
    rewrite [first, second, Point.Vector.scale_one, Point.Vector.scale_zero]
    exact ⟨rfl, rfl⟩

/-- Adjacent same-chart sectors identify their original radial occurrences in reversed parameter order. -/
theorem radial_seam (boundaries : Boundaries) (index : Quadrant) (parameter : Rational) :
    boundaries.point index 2 parameter = boundaries.point (Quadrant.next index) 0 (1 - parameter) := by
  rewrite [boundaries.radial_in_point, boundaries.radial_out_point]
  rfl

/-- The reflected original quarter reads the coordinate reflection at its rational reversed parameter. -/
theorem arc_reflected (boundaries : Boundaries) (index : Quadrant) (parameter : Rational) (lower : 0 ≤ parameter) :
    boundaries.point (Quadrant.reflected index) 1 (Circle.reverseQuarter parameter) =
      ⟨(boundaries.point index 1 parameter).x, -(boundaries.point index 1 parameter).y⟩ := by
  rewrite [boundaries.arc_rotate, boundaries.arc_rotate, Circle.circle_one_reverseQuarter parameter lower]
  exact Quadrant.reflected_rotate index
    (⟨((Circle.circle 1).point parameter).re, ((Circle.circle 1).point parameter).im⟩ : Point Rational)

/-- Every original stored arc point belongs to the actual rational sphere chart overlap. -/
theorem arc_overlap (boundaries : Boundaries) (index : Quadrant) (parameter : Rational) :
    Transition.Overlap (boundaries.point index 1 parameter) := by
  change 0 < radiusSquared.eval (Point.environment (boundaries.point index 1 parameter))
  rewrite [boundaries.arc_radius]
  decide

/-- The original sphere overlap identifies the same stored quarter occurrences at rational reversed parameters. -/
theorem arc_transition (boundaries : Boundaries) (index : Quadrant) (parameter : Rational) (lower : 0 ≤ parameter) :
    Transition.map.eval (boundaries.point index 1 parameter) =
      boundaries.point (Quadrant.reflected index) 1 (Circle.reverseQuarter parameter) := by
  rewrite [Transition.map_eval _ (boundaries.arc_overlap index parameter),
    ← radiusSquared_eval, boundaries.arc_radius]
  have quotients (value : Rational) : value / 1 = value := by
    have inverseOne : (1 : Rational)⁻¹ = 1 := by decide
    rewrite [Fraction.Field.div_eq_mul_inv_direct, inverseOne]
    exact Fraction.Field.mul_one_direct value
  rewrite [quotients, quotients]
  exact (boundaries.arc_reflected index parameter lower).symm

/-- The original upper and lower chart quarter occurrences have exactly the same ambient equatorial position.

The same original rational overlap and its genuine involution identify the
positions. The retained quarter curves are read at their fractional reversed
parameters; no endpoint-only or desired-winding premise is used.
-/
theorem arc_equatorial_seam (boundaries : Boundaries) (index : Quadrant) (parameter : Rational)
    (lower : 0 ≤ parameter) :
    Opposite.position (boundaries.point index 1 parameter) =
      Stereographic.position (boundaries.point (Quadrant.reflected index) 1 (Circle.reverseQuarter parameter)) := by
  have overlap := boundaries.arc_overlap index parameter
  have agreement := Transition.position_agreement
    (Transition.map.eval (boundaries.point index 1 parameter)) (Transition.image_overlap _ overlap)
  rewrite [Transition.map_involutive _ overlap, boundaries.arc_transition index parameter lower] at agreement
  exact agreement

end Boundaries

end Purelib.Geometry.Space.Sphere.Stereographic.Sector
