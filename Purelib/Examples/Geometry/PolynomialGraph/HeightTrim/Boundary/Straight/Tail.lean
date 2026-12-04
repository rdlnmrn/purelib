module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight.Enclosure
-- The original omitted bottom term uses its exact saved extension span.
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Reading
import Purelib.Tactic.Ring

/-! # The actual omitted bottom boundary has a uniform normalized payment -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing (OmittedArc)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- On the original unit bottom edge, every normalized tag is nonnegative and at most one. -/
private theorem bottomCoefficient_uniform (grid : Quadrature) {x : Rational} (inside : unit.Contains x) :
    0 ≤ horizontalCoefficient grid 1 (1 * x) 0 ∧ horizontalCoefficient grid 1 (1 * x) 0 ≤ 1 := by
  let det := graphDeterminant x 0
  let weight := grid.density det / det
  let speed := 1 + (2 * x) ^ 2
  have coordinate : (1 : Rational) * x = x := by ring1
  rw [coordinate]
  have read : horizontalCoefficient grid 1 x 0 =
      (2 * x ^ 2 * weight / speed) / grid.fullTurnDenominator := by
    unfold horizontalCoefficient
    rw [show (2 : Rational) * x * (1 + 0) = 2 * x by ring1]
    dsimp only [weight, speed, det]
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have detFloor : 1 ≤ det := one_le_graphDeterminant x 0
  have detPos := (show (0 : Rational) < 1 by decide +kernel).trans_le detFloor
  have density := grid.density_bounds (lower := 1) (upper := det) (by decide +kernel) le_rfl detFloor le_rfl
  have weightNonneg : 0 ≤ weight := Field.div_nonneg_direct density.1 detPos.le
  have weightBound : weight ≤ 2 :=
    (Field.div_le_iff_pos detPos).mpr (density.2.trans_eq (by
      rw [show ((1 / 2 : Rational)⁻¹) = 2 by decide +kernel]
      ring1))
  have xBound := (Arithmetic.pow_le_pow_direct inside.1 inside.2 2).trans_eq
    (show (1 : Rational) ^ 2 = 1 by decide +kernel)
  have speedFloor : 1 ≤ speed :=
    (show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _))
  have scaleNonneg : 0 ≤ 2 * x ^ 2 :=
    Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct _)
  have rawNonneg : 0 ≤ 2 * x ^ 2 * weight := Arithmetic.mul_nonneg_direct scaleNonneg weightNonneg
  have rawBound : 2 * x ^ 2 * weight ≤ 4 :=
    (Arithmetic.mul_le_mul_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct xBound (by decide +kernel))
      weightBound weightNonneg (by decide +kernel)).trans_eq (by decide +kernel)
  have speedPos := (show (0 : Rational) < 1 by decide +kernel).trans_le speedFloor
  have denomBound := grid.four_le_fullTurnDenominator
  have denomPositive := (show (0 : Rational) < 4 by decide +kernel).trans_le denomBound
  rw [read]
  exact ⟨Field.div_nonneg_direct (Field.div_nonneg_direct rawNonneg speedPos.le) denomPositive.le,
    (Field.div_le_iff_pos denomPositive).mpr
      (((Field.divide_le_self rawNonneg speedFloor).trans rawBound).trans
        (denomBound.trans_eq (by ring1)))⟩

namespace Slab

/-- Every later retained original bottom endpoint extension is paid by the same original bracket width. -/
public theorem readBottomExtension_abs_le {depth later : Nat} (saved : Slab unit depth) (next : Slab unit later)
    (nested : depth ≤ later) (grid : Quadrature) (endpointDepth : Nat) :
    Fraction.abs (saved.readBottomExtension next nested grid endpointDepth) ≤ saved.lower.interval.width := by
  let source := fun time => horizontalCoefficient grid 1 (1 * time) 0
  let span := saved.bottomExtension next nested
  let observed := OmittedArc.read source span (saved.bottomExtension_refines next nested) endpointDepth
  have paid := observed.total_le (ceiling := 1) (by decide +kernel) (fun time inside => by
    have xInside : unit.Contains time :=
      ⟨(by decide +kernel : (0 : Rational) ≤ 1 / 2).trans (saved.refines.1.1.trans inside.1),
        inside.2.trans saved.refines.1.2⟩
    have signed := bottomCoefficient_uniform grid xInside
    exact ⟨(by decide +kernel : (-1 : Rational) ≤ 0).trans signed.1, signed.2⟩)
  change Fraction.abs observed.total ≤ _
  exact paid.trans_eq (by ring1)

end Slab

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
