module

import Purelib.Data.Rat.Fraction.Field
public import Purelib.RootIsolation.Owner.Local.Fibre
public import Purelib.Geometry.Rational.Box.Square.Centered
public import Purelib.Data.Nat.Positive
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Power.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Fraction

/-!
# Positive neighborhoods of original local polynomial inverse coordinates

The original winding owner and derivative certificate determine one positive
target square. Every target in that square has its persistent inverse name
in the original source box. A smaller coordinate square also admits every
positive power as a target, including its zero center.
-/

public section

namespace Purelib.RootIsolation.Owner.Local.Fibre

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Owner.Local
open Purelib.Approximation.Gaussian
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

set_option genInjectivity false in
/-- A positive target square for the polynomial inverse belonging to one original winding owner.

The original owner and its local derivative certificate remain indices.
The retained radius pays both constant-perturbation budgets, and the
degree and nonzero evidence justify persistent Newton-band refinement.
-/
structure Neighborhood
    {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    (source : Basic.LocalOwner polynomial)
    (separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial source.box) where
  /-- The original polynomial is nonzero. -/
  nonzero : polynomial.isZero = false
  /-- The original polynomial has degree at least two. -/
  degreeAtLeastTwo : 2 ≤ polynomial.natDegree
  /-- The positive half-width of the target square. -/
  radius : Fraction.Rational
  /-- The same target radius is positive. -/
  radius_positive : 0 < radius
  /-- The target square fits the retained small unit disk. -/
  radius_quarter : radius ≤ 1 / 4
  /-- The target radius pays half the original boundary-clearance bound. -/
  radius_clearance : radius ≤ source.clearance.bound / 4
  /-- The target radius pays the original derivative-separation threshold. -/
  radius_derivative : radius ≤ separation.threshold / 8

constructive_injectivity Neighborhood

namespace Neighborhood

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {source : Basic.LocalOwner polynomial}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial source.box}

/-- Compute one positive target neighborhood from the original owner and local derivative separation. -/
@[expose] def ofOwner (source : Basic.LocalOwner polynomial) (nonzero : polynomial.isZero = false)
    (degreeAtLeastTwo : 2 ≤ polynomial.natDegree)
    (separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial source.box) :
    Neighborhood source separation :=
  { nonzero := nonzero
    degreeAtLeastTwo := degreeAtLeastTwo
    radius := min (1 / 4) (min (source.clearance.bound / 4) (separation.threshold / 8))
    radius_positive := Fraction.Order.Basic.lt_min (by decide)
      (Fraction.Order.Basic.lt_min
        (Fraction.Order.Field.div_pos_direct source.clearance.positive (by decide))
        (Fraction.Order.Field.div_pos_direct separation.threshold_pos (by decide)))
    radius_quarter := Fraction.Order.Basic.min_le_left _ _
    radius_clearance := (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _)
    radius_derivative := (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_right _ _) }

/-- The actual target square centered at the zero value of the original polynomial. -/
@[expose] def box (neighborhood : Neighborhood source separation) : Box :=
  Box.Square.Centered.BoxTransport.centeredBox 0 neighborhood.radius neighborhood.radius_positive.le

/-- The target square is proper because its retained radius is positive. -/
theorem box_proper (neighborhood : Neighborhood source separation) : neighborhood.box.Proper :=
  Box.Square.Centered.centeredSquare_proper 0 neighborhood.radius_positive

/-- The zero target lies inside the same retained positive square. -/
theorem zero_inside (neighborhood : Neighborhood source separation) : neighborhood.box.Contains 0 := by
  apply Box.Square.Centered.centeredBox_contains_of_normSq_sub_le neighborhood.radius_positive.le
  rw [Gaussian.Basic.sub_zero, Gaussian.Norm.Basic.normSq_zero]
  exact Order.Arithmetic.sq_nonneg_direct _

/-- Every target in the retained square has quadrance at most twice its retained radius. -/
theorem target_norm_le (neighborhood : Neighborhood source separation) {point : Gaussian.Basic.Canonical}
    (inside : neighborhood.box.Contains point) : Gaussian.Norm.Basic.normSq point ≤ 2 * neighborhood.radius := by
  have small := Box.Square.Centered.centeredSquare_normSq_sub_center_le 0 neighborhood.radius_positive.le inside
  rw [Gaussian.Basic.sub_zero] at small
  have radiusLeOne : neighborhood.radius ≤ 1 := neighborhood.radius_quarter.trans (by decide)
  have squareLe : neighborhood.radius ^ 2 ≤ neighborhood.radius := by
    rw [pow_two]
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct radiusLeOne
      neighborhood.radius_positive.le).trans (by rw [Fraction.Field.one_mul])
  exact small.trans (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squareLe (by decide))

/-- Every retained inverse target pays one eighth of the original source boundary clearance.

The same stored radius is at most one quarter and at most one quarter of
the boundary bound. Its actual square target therefore has a uniform
quadrance allowance, independent of the selected target point or root.
-/
theorem target_norm_le_eighth (neighborhood : Neighborhood source separation)
    {point : Gaussian.Basic.Canonical} (inside : neighborhood.box.Contains point) :
    Gaussian.Norm.Basic.normSq point ≤ source.clearance.bound / 8 := by
  have original := Box.Square.Centered.centeredSquare_normSq_sub_center_le 0
    neighborhood.radius_positive.le inside
  rewrite [Gaussian.Basic.sub_zero] at original
  have square := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    neighborhood.radius_quarter neighborhood.radius_positive.le
  have twice := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct square
    (by decide : (0 : Fraction.Rational) ≤ 2)
  have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    neighborhood.radius_clearance (by decide : (0 : Fraction.Rational) ≤ 1 / 2)
  have firstScalar (radius : Fraction.Rational) : 2 * ((1 / 4) * radius) = radius * (1 / 2) := by
    have regroup (value coefficient : Fraction.Rational) :
        2 * (coefficient * value) = value * (2 * coefficient) := by ring1
    have coefficient : (2 : Fraction.Rational) * (1 / 4) = 1 / 2 := by decide
    exact (regroup radius (1 / 4)).trans (congrArg (fun factor => radius * factor) coefficient)
  have lastScalar (bound : Fraction.Rational) : (bound / 4) * (1 / 2) = bound / 8 := by
    have coefficient : (4 : Fraction.Rational)⁻¹ * (1 / 2) = (8 : Fraction.Rational)⁻¹ := by decide
    rewrite [Fraction.Field.div_eq_mul_inv_direct bound 4, Fraction.Field.div_eq_mul_inv_direct bound 8]
    exact (Fraction.Field.mul_assoc bound 4⁻¹ (1 / 2)).trans
      (congrArg (fun factor => bound * factor) coefficient)
  have paid : 2 * neighborhood.radius ^ 2 ≤ neighborhood.radius * (1 / 2) := by
    have squareRead : neighborhood.radius ^ 2 = neighborhood.radius * neighborhood.radius :=
      pow_two neighborhood.radius
    exact (congrArg (fun value : Fraction.Rational => 2 * value) squareRead).trans_le
      (twice.trans_eq (firstScalar neighborhood.radius))
  exact original.trans (paid.trans (scaled.trans_eq (lastScalar source.clearance.bound)))

/-- Every retained target pays the strict original source boundary clearance. -/
theorem target_small (neighborhood : Neighborhood source separation) {point : Gaussian.Basic.Canonical}
    (inside : neighborhood.box.Contains point) : Gaussian.Norm.Basic.normSq point < source.clearance.bound := by
  have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct neighborhood.radius_clearance
    (show (0 : Fraction.Rational) ≤ 2 by decide)
  have half : 2 * (source.clearance.bound / 4) = source.clearance.bound / 2 := by
    calc
      2 * (source.clearance.bound / 4) = source.clearance.bound * (2 / 4) := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = source.clearance.bound * (1 / 2) := by
        rw [show (2 / 4 : Fraction.Rational) = 1 / 2 by decide]
      _ = source.clearance.bound / 2 := by
        rw [Fraction.Field.div_eq_mul_inv_direct 1 2, Fraction.Field.one_mul,
          Fraction.Field.div_eq_mul_inv_direct source.clearance.bound 2]
  rw [half] at scaled
  have halfLess : source.clearance.bound / 2 < source.clearance.bound := by
    apply (Fraction.Order.Field.div_lt_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
    calc
      source.clearance.bound = 0 + source.clearance.bound := by ring1
      _ < source.clearance.bound + source.clearance.bound :=
        Order.Arithmetic.add_lt_add_right_direct source.clearance.positive _
      _ = source.clearance.bound * 2 := by ring1
  exact ((neighborhood.target_norm_le inside).trans scaled).trans_lt
    halfLess

/-- Every retained target pays the original derivative-separation perturbation budget. -/
theorem target_derivative_small (neighborhood : Neighborhood source separation) {point : Gaussian.Basic.Canonical}
    (inside : neighborhood.box.Contains point) : Gaussian.Norm.Basic.normSq point ≤ separation.threshold / 4 := by
  have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct neighborhood.radius_derivative
    (show (0 : Fraction.Rational) ≤ 2 by decide)
  have quarter : 2 * (separation.threshold / 8) = separation.threshold / 4 := by
    calc
      2 * (separation.threshold / 8) = separation.threshold * (2 / 8) := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = separation.threshold * (1 / 4) := by
        rw [show (2 / 8 : Fraction.Rational) = 1 / 4 by decide]
      _ = separation.threshold / 4 := by
        rw [Fraction.Field.div_eq_mul_inv_direct 1 4, Fraction.Field.one_mul,
          Fraction.Field.div_eq_mul_inv_direct separation.threshold 4]
  rw [quarter] at scaled
  exact (neighborhood.target_norm_le inside).trans scaled

/-- Compute the persistent local inverse coordinate at a target in the same retained square. -/
@[expose] def value (neighborhood : Neighborhood source separation) (point : Gaussian.Basic.Canonical)
    (inside : neighborhood.box.Contains point) : Name.Coherent.CoherentNamed :=
  Fibre.value source neighborhood.nonzero neighborhood.degreeAtLeastTwo separation point
    (neighborhood.target_small inside) (neighborhood.target_derivative_small inside)

/-- The actual persistent inverse coordinate satisfies the original polynomial's target equation. -/
@[expose] def value_equation (neighborhood : Neighborhood source separation) (point : Gaussian.Basic.Canonical)
    (inside : neighborhood.box.Contains point) :
    Equivalence.NamedEquivalent (Horner.polynomialEval polynomial (neighborhood.value point inside)).name
      (Name.Basic.Named.exact point) :=
  Fibre.value_equation source neighborhood.nonzero neighborhood.degreeAtLeastTwo separation point
    (neighborhood.target_small inside) (neighborhood.target_derivative_small inside)

/-- Every possible inverse-coordinate reading remains inside the exact original source occurrence. -/
theorem value_possible_inside (neighborhood : Neighborhood source separation) (point : Gaussian.Basic.Canonical)
    (inside : neighborhood.box.Contains point) (state : (neighborhood.value point inside).name.process.State)
    {reading : Gaussian.Basic.Canonical}
    (possible : (neighborhood.value point inside).name.process.Possible state reading) : source.box.Contains reading :=
  Fibre.value_possible_inside source neighborhood.nonzero neighborhood.degreeAtLeastTwo separation point
    (neighborhood.target_small inside) (neighborhood.target_derivative_small inside) state possible

/-- The smaller coordinate square whose every positive power stays in the original target square. -/
@[expose] def powerBox (neighborhood : Neighborhood source separation) : Box :=
  Box.Square.Centered.BoxTransport.centeredBox 0 (neighborhood.radius / 2)
    (Fraction.Order.Field.div_pos_direct neighborhood.radius_positive (by decide)).le

/-- The positive-power coordinate square is proper. -/
theorem powerBox_proper (neighborhood : Neighborhood source separation) : neighborhood.powerBox.Proper :=
  Box.Square.Centered.centeredSquare_proper 0
    (Fraction.Order.Field.div_pos_direct neighborhood.radius_positive (by decide))

/-- The ramification coordinate zero lies inside the same positive-power square. -/
theorem powerBox_zero_inside (neighborhood : Neighborhood source separation) : neighborhood.powerBox.Contains 0 := by
  apply Box.Square.Centered.centeredBox_contains_of_normSq_sub_le
    (Fraction.Order.Field.div_pos_direct neighborhood.radius_positive (by decide)).le
  rw [Gaussian.Basic.sub_zero, Gaussian.Norm.Basic.normSq_zero]
  exact Order.Arithmetic.sq_nonneg_direct _

/-- Every positive power of a coordinate in the smaller square lies in the original inverse target square. -/
theorem power_inside (neighborhood : Neighborhood source separation) (degree : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : neighborhood.powerBox.Contains point) :
    neighborhood.box.Contains (point ^ degree.value) := by
  have normBound := Box.Square.Centered.centeredSquare_normSq_sub_center_le 0
    (Fraction.Order.Field.div_pos_direct neighborhood.radius_positive (by decide)).le inside
  rw [Gaussian.Basic.sub_zero] at normBound
  have halfSquare : 2 * (neighborhood.radius / 2) ^ 2 = (1 / 2 : Fraction.Rational) * neighborhood.radius ^ 2 := by
    rw [pow_two, Fraction.Field.div_mul_div_direct, show (2 : Fraction.Rational) * 2 = 4 by decide]
    calc
      2 * (neighborhood.radius * neighborhood.radius / 4) =
          neighborhood.radius * neighborhood.radius * (2 / 4) := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = (1 / 2 : Fraction.Rational) * neighborhood.radius ^ 2 := by
        rw [show (2 / 4 : Fraction.Rational) = 1 / 2 by decide, pow_two]
        ring1
  rw [halfSquare] at normBound
  have radiusLeOne : neighborhood.radius ≤ 1 := neighborhood.radius_quarter.trans (by decide)
  have squareBound : neighborhood.radius ^ 2 ≤ 1 :=
    (Order.Arithmetic.pow_le_pow_direct neighborhood.radius_positive.le
      radiusLeOne 2).trans_eq (by decide)
  have normAtMostOne : Gaussian.Norm.Basic.normSq point ≤ 1 :=
    normBound.trans ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squareBound (by decide)).trans
      (by decide))
  have halfBound : (1 / 2 : Fraction.Rational) * neighborhood.radius ^ 2 ≤ neighborhood.radius ^ 2 :=
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (show (1 / 2 : Fraction.Rational) ≤ 1 by decide)
      (Order.Arithmetic.sq_nonneg_direct neighborhood.radius)).trans_eq (Fraction.Field.one_mul _)
  have powerBound : Gaussian.Norm.Basic.normSq (point ^ degree.value) ≤ neighborhood.radius ^ 2 := by
    rw [Gaussian.Power.normSq_pow]
    exact (Fraction.Power.Order.pow_le_self_of_nonnegative_le_one
      (Gaussian.Norm.Basic.normSq_nonneg point) normAtMostOne degree.positive).trans
        (normBound.trans halfBound)
  apply Box.Square.Centered.centeredBox_contains_of_normSq_sub_le neighborhood.radius_positive.le
  rw [Gaussian.Basic.sub_zero]
  exact powerBound

/-- Read the same local inverse at the positive-power target of the retained smaller coordinate square. -/
@[expose] def powerValue (neighborhood : Neighborhood source separation) (degree : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : neighborhood.powerBox.Contains point) : Name.Coherent.CoherentNamed :=
  neighborhood.value (point ^ degree.value) (neighborhood.power_inside degree point inside)

/-- The retained inverse at a positive-power target satisfies the actual original polynomial equation. -/
@[expose] def powerValue_equation (neighborhood : Neighborhood source separation) (degree : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : neighborhood.powerBox.Contains point) :
    Equivalence.NamedEquivalent (Horner.polynomialEval polynomial (neighborhood.powerValue degree point inside)).name
      (Name.Basic.Named.exact (point ^ degree.value)) :=
  neighborhood.value_equation (point ^ degree.value) (neighborhood.power_inside degree point inside)

/-- Every reading of the inverse at a positive-power target stays in its exact original branch occurrence. -/
theorem powerValue_possible_inside (neighborhood : Neighborhood source separation) (degree : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : neighborhood.powerBox.Contains point)
    (state : (neighborhood.powerValue degree point inside).name.process.State) {reading : Gaussian.Basic.Canonical}
    (possible : (neighborhood.powerValue degree point inside).name.process.Possible state reading) :
    source.box.Contains reading :=
  neighborhood.value_possible_inside (point ^ degree.value) (neighborhood.power_inside degree point inside)
    state possible

end Neighborhood

end Purelib.RootIsolation.Owner.Local.Fibre
