module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Geodesic
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Reading
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Original directed arc readings with a paid nonrational endpoint -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Arc

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing (OmittedArc)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialPosition)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The original arc's negative clock includes all possible bottom bracket tags and the exact top end. -/
@[expose] public def extent : Bounds := ⟨-1, -(1 / 2), by decide +kernel⟩

/-- The original clock reverses the abscissa while preserving the ascending-ordinate boundary. -/
public theorem coordinate_in {time : Rational} (inside : extent.Contains time) :
    crossingSpan.Contains (-time) := by
  have lower : -(1 / 2 : Rational) ≥ time := inside.2
  have upper : -(1 : Rational) ≤ time := inside.1
  refine ⟨?_, ?_⟩
  · exact (show (1 / 2 : Rational) = -(-(1 / 2)) by decide +kernel).trans_le
      (Arithmetic.neg_le_neg_direct lower)
  · exact (Arithmetic.neg_le_neg_direct upper).trans_eq (by decide +kernel)

/-- Dividing a retained nonnegative reading by a denominator at least one cannot increase it. -/
private theorem divide_small {value denominator : Rational} (nonnegative : 0 ≤ value) (floor : 1 ≤ denominator) :
    0 ≤ value / denominator ∧ value / denominator ≤ value := by
  have positive := (show (0 : Rational) < 1 by decide +kernel).trans_le floor
  exact ⟨Field.div_nonneg_direct nonnegative positive.le,
    (Field.div_le_iff_pos positive).mpr
      ((show value = value * 1 by ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct floor nonnegative))⟩

/-- Every actual normalized geodesic tag has signed magnitude at most 144 full-turn units per clock unit.

The fixed rational ceiling uses the true speed floor, the induced
determinant bounds, and the common rational period normalization.
-/
public theorem coefficient_bounds (grid : Quadrature) {time : Rational} (inside : extent.Contains time) :
    -(144 : Rational) ≤ coefficient grid time ∧ coefficient grid time ≤ 0 := by
  let x := -time
  let det := determinant x
  let speed := 1 + (1 / x ^ 3) ^ 2
  have xInside := coordinate_in inside
  have low : (1 / 2 : Rational) ≤ x := xInside.1
  have high : x ≤ 1 := xInside.2
  have xPositive := (show (0 : Rational) < 1 / 2 by decide +kernel).trans_le low
  have inverseNonnegative : 0 ≤ (1 : Rational) / x := Field.div_nonneg_direct (by decide +kernel) xPositive.le
  have invBound : (1 : Rational) / x ≤ 2 :=
    (Field.div_le_iff_pos xPositive).mpr ((show (1 : Rational) = 2 * (1 / 2) by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct low (by decide +kernel)))
  have firstSquared := Arithmetic.pow_le_pow_direct inverseNonnegative invBound 2
  have secondSquared : (x ^ 2) ^ 2 ≤ 1 := by
    have first : x ^ 2 ≤ 1 :=
      (Arithmetic.pow_le_pow_direct xPositive.le high 2).trans_eq (by decide +kernel)
    exact (Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct x) first 2).trans_eq (by decide +kernel)
  have detLower : 1 ≤ det :=
    (show (1 : Rational) = 1 + 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct (1 / x)))
        (Arithmetic.sq_nonneg_direct (x ^ 2)))
  have detUpper : det ≤ 6 :=
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct le_rfl firstSquared)
      secondSquared).trans_eq (by decide +kernel)
  have weight := grid.density_bounds (lower := 1) (upper := 6) (by decide +kernel) le_rfl detLower detUpper
  have weightUpper : grid.density det ≤ 12 := weight.2.trans_eq (by decide +kernel)
  have xFourth := Arithmetic.pow_le_pow_direct (show (0 : Rational) ≤ 1 / 2 by decide +kernel) low 4
  have numerator : (3 : Rational) / x ^ 4 ≤ 48 := by
    apply (Field.div_le_iff_pos (Arithmetic.pow_pos_direct xPositive 4)).mpr
    exact (show (3 : Rational) = 48 * (1 / 2) ^ 4 by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct xFourth (by decide +kernel))
  have numeratorNonnegative : 0 ≤ (3 : Rational) / x ^ 4 :=
    Field.div_nonneg_direct (by decide +kernel) (Arithmetic.pow_pos_direct xPositive 4).le
  have speedFloor : 1 ≤ speed :=
    (show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct (1 / x ^ 3)))
  have first := divide_small numeratorNonnegative detLower
  have last := divide_small first.1 speedFloor
  let weighted := grid.density det * (((3 : Rational) / x ^ 4) / det / speed)
  have weightedNonneg : 0 ≤ weighted := Arithmetic.mul_nonneg_direct weight.1 last.1
  have weightedUpper : weighted ≤ 576 :=
    (Arithmetic.mul_le_mul_direct weightUpper (last.2.trans (first.2.trans numerator)) last.1
      (show (0 : Rational) ≤ 12 by decide +kernel)).trans_eq (by decide +kernel)
  have positive := (show (0 : Rational) < 4 by decide +kernel).trans_le grid.four_le_fullTurnDenominator
  have normalized : weighted / grid.fullTurnDenominator ≤ 144 :=
    (Field.div_le_iff_pos positive).mpr (weightedUpper.trans
      ((show (576 : Rational) = 144 * 4 by decide +kernel).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct grid.four_le_fullTurnDenominator (by decide +kernel))))
  exact ⟨Arithmetic.neg_le_neg_direct normalized,
    (Arithmetic.neg_le_neg_direct (Field.div_nonneg_direct weightedNonneg positive.le)).trans_eq (by decide +kernel)⟩

/-- Read the original signed smooth geodesic term at the selected finite clock tags. -/
@[expose] public def read (grid : Quadrature) (span : Bounds) (clockDepth : Nat) : Rational :=
  Clock.taggedReading (Clock.dyadic span clockDepth) (coefficient grid)

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Arc

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing (OmittedArc)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialPosition)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {depth : Nat} (saved : Slab unit depth)

/-- The original retained arc starts at the inside horizontal marker and ends at its exact top vertex. -/
@[expose] public def arcSpan : Bounds :=
  ⟨-saved.lower.interval.lower, -(1 / 2), Arithmetic.neg_le_neg_direct saved.refines.1.1⟩

/-- The original bottom bracket in the same ascending-ordinate arc clock. -/
@[expose] public def arcEndpoint : Bounds :=
  ⟨-saved.lower.interval.upper, -saved.lower.interval.lower,
    Arithmetic.neg_le_neg_direct saved.lower.interval.valid⟩

/-- Changing only the original clock sign preserves the exact bracket width. -/
public theorem arcEndpoint_width : saved.arcEndpoint.width = saved.lower.interval.width := by
  dsimp only [arcEndpoint, Bounds.width]
  ring1

/-- All of the nonrational endpoint uncertainty lies in the admitted original arc clock. -/
public theorem arcEndpoint_refines : saved.arcEndpoint.Refines Arc.extent :=
  ⟨Arithmetic.neg_le_neg_direct saved.refines.1.2, Arithmetic.neg_le_neg_direct saved.refines.1.1⟩

/-- Each original retained curve point is on the actual trimmed polynomial chart. -/
public theorem arcSpan_trimmed {time : Rational} (inside : saved.arcSpan.Contains time) :
    Trimmed (polynomialPosition height 2 (levelPoint (-time))) := by
  have first : -(1 / 2 : Rational) ≥ time := inside.2
  have last : -saved.lower.interval.lower ≤ time := inside.1
  have xLower : (1 / 2 : Rational) ≤ -time :=
    (show (1 / 2 : Rational) = -(-(1 / 2)) by decide +kernel).trans_le (Arithmetic.neg_le_neg_direct first)
  have xBefore : -time ≤ saved.lower.interval.lower :=
    (Arithmetic.neg_le_neg_direct last).trans_eq (by ring1)
  have xUpper := xBefore.trans (saved.lower.interval.valid.trans saved.refines.1.2)
  have xNonnegative := (show (0 : Rational) ≤ 1 / 2 by decide +kernel).trans xLower
  have below : fiber 0 saved.lower.interval.lower ≤ 1 / 2 := saved.lower.lower_eq ▸ saved.lower.below
  exact levelPoint_trimmed ⟨xLower, xUpper⟩ ((fiber_le_of_x_le (by decide +kernel) xNonnegative xBefore).trans below)

/-- Read the original retained ascending-ordinate arc on the actual inside marker. -/
@[expose] public def readArc (grid : Quadrature) (clockDepth : Nat) : Rational :=
  Arc.read grid saved.arcSpan clockDepth

/-- Read a specified omitted subspan of the original nonrational endpoint bracket. -/
@[expose] public def omittedArc (grid : Quadrature) (span : Bounds) (inside : span.Refines saved.arcEndpoint)
    (clockDepth : Nat) : OmittedArc saved.arcEndpoint (Arc.coefficient grid) :=
  OmittedArc.read (Arc.coefficient grid) span inside clockDepth

/-- The original smooth coefficient pays any omitted signed endpoint reading by the current bracket width. -/
public theorem omittedArc_paid (grid : Quadrature) (span : Bounds) (inside : span.Refines saved.arcEndpoint)
    (clockDepth : Nat) :
    Fraction.abs (saved.omittedArc grid span inside clockDepth).total ≤ 144 * saved.lower.interval.width := by
  have bound := (saved.omittedArc grid span inside clockDepth).total_le
    (ceiling := 144) (by decide +kernel) (fun time member => by
      have insideExtent : Arc.extent.Contains time :=
        ⟨saved.arcEndpoint_refines.1.trans member.1, member.2.trans saved.arcEndpoint_refines.2⟩
      have signed := Arc.coefficient_bounds grid insideExtent
      exact ⟨signed.1, signed.2.trans (by decide +kernel)⟩)
  exact bound.trans_eq (congrArg (fun value => (144 : Rational) * value) saved.arcEndpoint_width)

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
