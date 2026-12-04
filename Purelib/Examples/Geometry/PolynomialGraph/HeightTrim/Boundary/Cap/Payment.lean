module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Cap.Variation
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Boundary
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight
-- The cap comparison reads the original bottom candidate at its exact retained marker.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Corner
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Tactic.Ring

/-! # The actual cap boundary pays the original nonrational corner -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Connection)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialConnection polynomialMetric)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {depth : Nat} (saved : Slab unit depth)

/-- The true velocity of the cap in its original normalized directed clock. -/
@[expose] public def capVelocity : Point Rational :=
  ⟨0, (saved.truncationCap 1).y⟩

/-- The positive sample at the upper end is the exact original level-arc point. -/
public theorem truncationCap_finish :
    saved.truncationCap 1 = levelPoint saved.lower.interval.lower :=
  truncationLift_arc saved.refines.1.1

/-- The retained representative is exactly a positive rescaling of the actual cap velocity. -/
public theorem capVelocity_eq :
    let x := saved.lower.interval.lower
    let height := (saved.truncationCap 1).y
    let factor := height / Cap.cutTime x
    0 < factor ∧ saved.capVelocity =
      ⟨factor * (Cap.ray x).x, factor * (Cap.ray x).y⟩ := by
  let x := saved.lower.interval.lower
  have xIn : unit.Contains x :=
    ⟨(by decide +kernel : (0 : Rational) ≤ 1 / 2).trans saved.refines.1.1,
      saved.lower.interval.valid.trans saved.refines.1.2⟩
  have cutPositive := (show (0 : Rational) < 2 / 3 by decide +kernel).trans_le (Cap.cutTime_bounds xIn).1
  change 0 < (saved.truncationCap 1).y / Cap.cutTime x ∧ _
  refine ⟨Field.div_pos_direct saved.truncationLift_cap_height.1 cutPositive, Point.ext ?_ ?_⟩
  · exact (Fraction.Field.mul_zero_direct _).symm
  · exact (Fraction.Field.div_mul_cancel_of_ne _ _ cutPositive.ne').symm

/-- Both actual cap turns keep the positive corner sign of the original cut. -/
public theorem capCorners_positive :
    let x := (bottomMeet.sample depth).re
    0 < positionDeterminant bottomRay (Cap.ray x) ∧
      0 < positionDeterminant (Cap.ray x) (levelRay (saved.truncationCap 1)) := by
  rw [saved.bottomMeet_sample]
  let x := saved.lower.interval.lower
  have xPositive := (show (0 : Rational) < 1 / 2 by decide +kernel).trans_le saved.refines.1.1
  have xIn : unit.Contains x := ⟨xPositive.le, saved.lower.interval.valid.trans saved.refines.1.2⟩
  have cutPositive := (show (0 : Rational) < 2 / 3 by decide +kernel).trans_le (Cap.cutTime_bounds xIn).1
  have one : positionDeterminant bottomRay (Cap.ray x) = Cap.cutTime x := by
    dsimp only [positionDeterminant, bottomRay, Cap.ray]
    ring1
  have two : positionDeterminant (Cap.ray x) (levelRay (saved.truncationCap 1)) = Cap.cutTime x * (x / 2) := by
    dsimp only [positionDeterminant, Cap.ray, levelRay, truncationCap, truncationLift, x]
    ring1
  change 0 < positionDeterminant bottomRay (Cap.ray x) ∧
    0 < positionDeterminant (Cap.ray x) (levelRay (saved.truncationCap 1))
  rw [one, two]
  exact ⟨cutPositive, Arithmetic.mul_pos_direct cutPositive (Field.div_pos_direct xPositive (by decide +kernel))⟩

/-- The original induced connection reads no smooth curvature on the actual temporary cap. -/
public theorem truncationCap_geodesic_zero (time : Rational) :
    Connection.Geodesic.covariantTurningExpression (polynomialConnection height) (saved.truncationCap time)
      saved.capVelocity saved.capVelocity ⟨0, 0⟩ = 0 :=
  verticalSideCoefficient_eq_zero saved.lower.interval.lower (saved.truncationCap time).y
    (saved.truncationCap 1).y

/-- Read the two original signed angles where the actual temporary cap meets the original trim. -/
@[expose] public def capCorners (grid first last : Quadrature) : Rational :=
  let x := saved.lower.interval.lower
  Cap.lowerCorner grid first x + Cap.upperCorner grid last x (saved.truncationCap 1).y

/-- The independently refined original corner clocks contribute their own finite discretization allowance. -/
@[expose] public def capClockAllowance (whole first last : Quadrature) : Rational :=
  (cornerClockRate *
    ((1 / 2 : Rational) ^ whole.depth +
      max ((1 / 2 : Rational) ^ first.depth) ((1 / 2 : Rational) ^ last.depth))) * (1 / 4)

/-- The actual dyadic corner clock payment is nonnegative at all three original depths. -/
public theorem capClockAllowance_nonnegative (whole first last : Quadrature) :
    0 ≤ capClockAllowance whole first last := by
  unfold capClockAllowance
  have power (index : Nat) : (0 : Rational) ≤ (1 / 2 : Rational) ^ index :=
    Arithmetic.pow_nonneg_direct (by decide +kernel) index
  have both : (0 : Rational) ≤ (1 / 2 : Rational) ^ whole.depth +
      max ((1 / 2 : Rational) ^ first.depth) ((1 / 2 : Rational) ^ last.depth) :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (power _) ((power _).trans (Basic.le_max_left _ _)))
  exact Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct cornerClockRate_nonnegative both)
    (by decide +kernel)

/-- The actual positive cap height contributes a separately shrinking geometric allowance. -/
public def capHeightAllowance : Rational :=
  (Cap.upperRate * (8 * saved.lower.interval.width)) * (1 / 4)

/-- The two true cap turns pay the original bottom turn as the cap height and clock meshes shrink.

The content shown at the earlier endpoint is the exact original bottom
corner readback. The two terms are the displacement of the actual
upper corner and the reindexing of the same original connector clocks.
-/
public theorem capCorners_sub_le (grid whole first last : Quadrature) :
    Fraction.abs (saved.capCorners grid first last - saved.bottomCorner grid whole) ≤
      saved.capHeightAllowance + capClockAllowance whole first last := by
  let x := saved.lower.interval.lower
  let h := (saved.truncationCap 1).y
  let lower := Cap.lowerCorner grid first x
  let upper := Cap.upperCorner grid last x h
  let collapsed := Cap.upperCorner grid last x 0
  let original := cornerReading grid whole x
  have xIn : unit.Contains x :=
    ⟨(by decide +kernel : (0 : Rational) ≤ 1 / 2).trans saved.refines.1.1,
      saved.lower.interval.valid.trans saved.refines.1.2⟩
  have hIn : unit.Contains h := by
    change unit.Contains (saved.truncationCap 1).y
    rw [saved.truncationCap_finish]
    exact ((trimmed_position _).mp saved.bottomBracket_inner_arc).1.2.2
  have variation := Cap.upperCorner_sub_le grid last xIn hIn
  have summed := Cap.collapsedCorners_sub_le grid whole first last xIn
  have height := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct saved.truncationLift_cap_height.2 Cap.upperRate_nonnegative)
    (by decide +kernel : (0 : Rational) ≤ 1 / 4)
  unfold capCorners bottomCorner
  change Fraction.abs (lower + upper - original) ≤ _
  rw [show lower + upper - original = (upper - collapsed) + (lower + collapsed - original) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (variation.trans height) summed)

/-- The named physical-height allowance decays at the exact original bisection depth. -/
public theorem capHeightAllowance_eq :
    saved.capHeightAllowance = (Cap.upperRate * (1 / 2 : Rational) ^ depth) := by
  have width := congrArg (fun value : Interval.Bisection.Bracket (fiber unit.lower) (1 / 2) => value.interval.width)
    saved.lower_eq
  have law := width.trans (bracket_width unit.lower ⟨le_rfl, unit.valid⟩ depth)
  unfold capHeightAllowance
  rw [law]
  have scale (rate time : Rational) : (rate * (8 * (time * (1 / 2)))) * (1 / 4) = rate * time := by
    calc
      _ = (rate * time) * ((8 * (1 / 2)) * (1 / 4)) := by ring1
      _ = _ := by rw [show (8 * (1 / 2) : Rational) * (1 / 4) = 1 by decide +kernel, mul_one]
  exact scale _ _

/-- A later actual cap also pays the earlier enclosure of the same named bottom meet. -/
public theorem capCorners_later_sub_le {later : Nat} (next : Slab unit later) (nested : depth ≤ later)
    (grid whole first last : Quadrature) :
    Fraction.abs (next.capCorners grid first last - saved.bottomCorner grid whole) ≤
      next.capHeightAllowance + capClockAllowance whole first last + saved.bottomCornerError := by
  let incoming := next.capCorners grid first last
  let middle := next.bottomCorner grid whole
  let original := saved.bottomCorner grid whole
  change Fraction.abs (incoming - original) ≤ _
  rw [show incoming - original = (incoming - middle) + (middle - original) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (next.capCorners_sub_le grid whole first last)
    (bottomCorner_later_le grid whole saved next nested))

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
