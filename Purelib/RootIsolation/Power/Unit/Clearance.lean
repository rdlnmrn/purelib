module

import Purelib.Polynomial.Dense.Gaussian.Bounds.Box

import Purelib.Polynomial.Dense.Gaussian.GCD

import Purelib.Data.Rat.Fraction.Order.Field

import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Cast

import Purelib.Tactic.Ring

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
public import Purelib.Polynomial.Clearance.Box.Boundary.Newton.Square.Separated
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Anchor
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Square.Bounds
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Square.Separated
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Power.Gaussian.DerivativeSeparation
import Purelib.RootIsolation.Power.Bounds
public import Purelib.RootIsolation.Power.Unit.Box
import Purelib.RootIsolation.Power.Unit.Newton
import Purelib.RootIsolation.Power.Unit.Radius
import Purelib.RootIsolation.Power.Unit.Source
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Basic
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Certificate
import Purelib.RootIsolation.State.WindingOne.Basic

open Purelib.Data.Rat.Fraction
open Purelib.Polynomial.Power

open Purelib.Polynomial.Dense.Gaussian.Newton.Box

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)

open Purelib.Data.Gaussian.Norm.Basic (normSq)

open Purelib.Data

open Purelib

open Purelib.Data.Rat

open Purelib.Geometry.Rational

open Purelib.Polynomial

open Purelib.RootIsolation

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Clearance

open Purelib.Data.Gaussian

/-- The exact Gaussian parameter one used to evaluate the common unit-circle clearance budget. -/
def unitReferenceParameter : Canonical := 1
end Purelib.RootIsolation.Power.Unit.Clearance

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Clearance

open Purelib.Data.Gaussian

/-- The retained reference parameter is nonzero. -/
theorem unitReferenceParameter_nonzero :
  unitReferenceParameter ≠ 0 := by
  decide
end Purelib.RootIsolation.Power.Unit.Clearance

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Clearance

open Purelib.Data.Gaussian

/-- The retained reference parameter has quadrance one. -/
theorem unitReferenceParameter_unit : normSq
  unitReferenceParameter = 1 :=
  Norm.Basic.normSq_one
end Purelib.RootIsolation.Power.Unit.Clearance

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Clearance

open Purelib.Data.Gaussian

/-- The coefficient-computed positive boundary clearance of a robust owner. -/
def unitRobustBoundaryClearance
    {parameter : Canonical} (parameterNonzero : parameter ≠ 0)
    (parameterUnit : normSq parameter = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (index : Fin degree.value) :
    Clearance.Box.Boundary.Basic.BoundaryClearance (Power.Gaussian.rootPolynomial parameter degree)
      (Box.unitRobustBox parameterNonzero parameterUnit degree degreeAtLeastTwo
        index) := by
  let p := Power.Gaussian.rootPolynomial parameter degree
  let ambient := Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox p
  let source := Source.unitRobustSourceState parameterNonzero parameterUnit degree
    degreeAtLeastTwo index
  let separation := Gaussian.DerivativeSeparation.unitParameterDerivativeSeparation parameterUnit degree
    degreeAtLeastTwo ambient
  let newton := Newton.unitRobustNewton parameterNonzero parameterUnit degree
    degreeAtLeastTwo index
  let r := Radius.unitRobustRadius parameterUnit degree degreeAtLeastTwo
  have degreeTwo : 2 ≤ p.natDegree := by
    rw [Power.Gaussian.rootPolynomial_degree]
    exact degreeAtLeastTwo
  have targetRefines :
      (Box.Square.Centered.Affine.centeredSquare
        (Anchor.anchorNewtonCenter p source.box) r
        (Radius.unitRobustRadius_pos parameterUnit degree degreeAtLeastTwo).le).Refines
          ambient := by
    rw [← Box.unitRobustBox_eq_centeredNewtonSquare parameterNonzero parameterUnit
      degree degreeAtLeastTwo index]
    exact Box.unitRobustBox_refinesAmbient parameterNonzero parameterUnit degree
      degreeAtLeastTwo index
  have displacement :
      normSq (Anchor.anchorNewtonCenter p source.box -
        source.box.anchor) ≤ r ^ 2 := by
    rw [← newton.point_eq]
    exact Box.unitRobustNewton_displacement_le_radius_sq parameterNonzero
      parameterUnit degree degreeAtLeastTwo index
  have taylor :
      2 * (36 * Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound p ambient *
        r ^ 2) ≤ separation.margin := by
    simpa only [separation, Gaussian.DerivativeSeparation.unitParameterDerivativeSeparation] using
      Radius.unitRobustRadius_taylor parameterUnit degree degreeAtLeastTwo
  rw [Box.unitRobustBox_eq_centeredNewtonSquare parameterNonzero parameterUnit
    degree degreeAtLeastTwo index]
  exact Clearance.Box.Boundary.Newton.Square.Separated.separatedNewtonSquareBoundaryClearance degreeTwo
    newton source.refinesAmbient
    (Radius.unitRobustRadius_pos parameterUnit degree degreeAtLeastTwo)
    targetRefines displacement taylor
end Purelib.RootIsolation.Power.Unit.Clearance

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Clearance

open Purelib.Data.Gaussian

/-- The robust boundary certificate retains exactly the squared dominance margin divided by four times the linearization
majorant. -/
theorem unitRobustBoundaryClearance_bound
    {parameter : Canonical} (parameterNonzero : parameter ≠ 0)
    (parameterUnit : normSq parameter = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (index : Fin degree.value) :
    (unitRobustBoundaryClearance parameterNonzero parameterUnit degree
      degreeAtLeastTwo index).bound =
      let p := Power.Gaussian.rootPolynomial parameter degree
      let ambient := Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox p
      let separation := Gaussian.DerivativeSeparation.unitParameterDerivativeSeparation parameterUnit degree
        degreeAtLeastTwo ambient
      let r := Radius.unitRobustRadius parameterUnit degree degreeAtLeastTwo
      Square.Separated.separatedNewtonDominanceMargin separation r ^ 2 /
        (4 * Square.Bounds.separatedNewtonLinearizationMajorant
          p ambient r) := by
  unfold unitRobustBoundaryClearance
  rfl
end Purelib.RootIsolation.Power.Unit.Clearance

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Clearance

open Purelib.Data.Gaussian

/-- The common boundary budget expression for every robust owner at one unit
parameter.  It contains only finite coefficient majorants and the fixed
rational radius. -/
def unitRobustClearanceScale
    {parameter : Canonical} (parameterUnit : normSq parameter = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value) : Fraction.Rational :=
  let p := Power.Gaussian.rootPolynomial parameter degree
  let ambient := Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox p
  let separation := Gaussian.DerivativeSeparation.unitParameterDerivativeSeparation parameterUnit degree
    degreeAtLeastTwo ambient
  let r := Radius.unitRobustRadius parameterUnit degree degreeAtLeastTwo
  Square.Separated.separatedNewtonDominanceMargin separation r ^ 2 /
    (4 * Square.Bounds.separatedNewtonLinearizationMajorant p ambient r)
end Purelib.RootIsolation.Power.Unit.Clearance

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Clearance

open Purelib.Data.Gaussian

/-- One parameter-free positive rational budget shared by all robust boxes on
the unit circuit. -/
def uniformRobustClearance (degree : RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) : Fraction.Rational :=
  unitRobustClearanceScale unitReferenceParameter_unit degree degreeAtLeastTwo
end Purelib.RootIsolation.Power.Unit.Clearance

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Clearance

open Purelib.Data.Gaussian

/-- The robust boundary certificate's bound equals the coefficient-derived clearance scale. -/
theorem unitRobustBoundaryClearance_bound_eq_scale
    {parameter : Canonical} (parameterNonzero : parameter ≠ 0)
    (parameterUnit : normSq parameter = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (index : Fin degree.value) :
    (unitRobustBoundaryClearance parameterNonzero parameterUnit degree
      degreeAtLeastTwo index).bound =
        unitRobustClearanceScale parameterUnit degree degreeAtLeastTwo := by
  exact unitRobustBoundaryClearance_bound parameterNonzero parameterUnit degree
    degreeAtLeastTwo index
end Purelib.RootIsolation.Power.Unit.Clearance

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Clearance

open Purelib.Data.Gaussian

/-- The common clearance budget for all unit-parameter robust boxes is positive. -/
theorem uniformRobustClearance_pos (degree :
  RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) :
    0 < uniformRobustClearance degree degreeAtLeastTwo := by
  let index : Fin degree.value := ⟨0, degree.positive⟩
  have positive :=
    (unitRobustBoundaryClearance unitReferenceParameter_nonzero
      unitReferenceParameter_unit degree degreeAtLeastTwo index).positive
  rw [unitRobustBoundaryClearance_bound_eq_scale] at positive
  exact positive
end Purelib.RootIsolation.Power.Unit.Clearance

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Clearance

open Purelib.Data.Gaussian

/-- The common clearance scale depends on a unit parameter only through its
quadrance. -/
theorem unitRobustClearanceScale_eq_of_normSq_eq
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (equalNorm : normSq source = normSq target)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value) :
    unitRobustClearanceScale sourceUnit degree degreeAtLeastTwo =
      unitRobustClearanceScale targetUnit degree degreeAtLeastTwo := by
  unfold unitRobustClearanceScale
    Square.Separated.separatedNewtonDominanceMargin
    Square.Bounds.newtonErrorBudget
    Square.Bounds.separatedNewtonLinearizationMajorant
  dsimp only [Gaussian.DerivativeSeparation.unitParameterDerivativeSeparation]
  rw [Radius.unitRobustRadius_eq_of_normSq_eq sourceUnit targetUnit equalNorm degree
      degreeAtLeastTwo,
    Bounds.denseTaylorRemainderBound_polynomial_eq_of_normSq_eq equalNorm degree,
    Power.Gaussian.derivative_polynomial_eq source target degree,
    Bounds.largeSquareBox_polynomial_eq_of_normSq_eq equalNorm degree]
end Purelib.RootIsolation.Power.Unit.Clearance

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Clearance

open Purelib.Data.Gaussian

/-- Every retained robust unit-parameter box has exactly the same parameter-independent clearance bound. -/
theorem unitRobustBoundaryClearance_uniform
    {parameter : Canonical} (parameterNonzero : parameter ≠ 0)
    (parameterUnit : normSq parameter = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (index : Fin degree.value) :
    (unitRobustBoundaryClearance parameterNonzero parameterUnit degree
      degreeAtLeastTwo index).bound =
        uniformRobustClearance degree degreeAtLeastTwo := by
  rw [unitRobustBoundaryClearance_bound_eq_scale]
  exact unitRobustClearanceScale_eq_of_normSq_eq parameterUnit
    unitReferenceParameter_unit
    (parameterUnit.trans unitReferenceParameter_unit.symm) degree
    degreeAtLeastTwo
end Purelib.RootIsolation.Power.Unit.Clearance

end

public section

namespace Purelib.RootIsolation.Power.Unit.Clearance

open Purelib.Data.Gaussian

/-- The actual robust boundary budget is at most one five-hundred-twelfth of its squared Newton radius.

The retained dominance margin is at most the linear derivative margin times
the squared radius. Squaring it and using the original derivative-majorant
floor one gives the bound without changing any boundary certificate.
-/
theorem unitRobustClearanceScale_le_radius_sq
    {parameter : Canonical} (unit : normSq parameter = 1)
    (degree : RootDegree) (atLeastTwo : 2 ≤ degree.value) :
    unitRobustClearanceScale unit degree atLeastTwo ≤
      Radius.unitRobustRadius unit degree atLeastTwo ^ 2 / 512 := by
  let polynomial := Power.Gaussian.rootPolynomial parameter degree
  let ambient := Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial
  let separation := Gaussian.DerivativeSeparation.unitParameterDerivativeSeparation
    unit degree atLeastTwo ambient
  let radius := Radius.unitRobustRadius unit degree atLeastTwo
  let majorant := Dense.Gaussian.Bounds.Box.denseEvalNormMajorant
    (Dense.Gaussian.GCD.derivative polynomial) ambient
  let dominance := Square.Separated.separatedNewtonDominanceMargin separation radius
  have radiusPositive : 0 < radius := Radius.unitRobustRadius_pos unit degree atLeastTwo
  have squarePositive : 0 < radius ^ 2 :=
    Order.Arithmetic.pow_pos_direct radiusPositive 2
  have taylor : 2 * (36 * Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
      polynomial ambient * radius ^ 2) ≤ separation.margin := by
    exact Radius.unitRobustRadius_taylor unit degree atLeastTwo
  have dominancePositive : 0 < dominance :=
    Square.Separated.separatedNewtonDominanceMargin_pos separation radiusPositive taylor
  have errorNonnegative : 0 ≤ Square.Bounds.newtonErrorBudget polynomial ambient radius := by
    exact Order.Arithmetic.mul_nonneg_direct
      (Order.Arithmetic.mul_nonneg_direct
        (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 36) (Nat.zero_le 36))
        (Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound_pos polynomial ambient).le)
      (Order.Arithmetic.sq_nonneg_direct (radius ^ 2))
  have dominanceLe : dominance ≤ radius ^ 2 / 8 := by
    have raw := Order.Arithmetic.sub_le_sub_left_direct errorNonnegative
      (separation.margin * radius ^ 2)
    change dominance ≤ radius ^ 2 / 8
    exact raw.trans_eq (by
      change (1 * (8 : Fraction.Rational)⁻¹) * radius ^ 2 - 0 =
        radius ^ 2 * (8 : Fraction.Rational)⁻¹
      ring1)
  have majorantFloor : (1 : Fraction.Rational) ≤ majorant :=
    Fraction.Order.Basic.le_max_left _ _
  have denominatorPositive : 0 < 4 * (2 * majorant * radius ^ 2) :=
    Order.Arithmetic.mul_pos_direct (by decide)
      (Order.Arithmetic.mul_pos_direct
        (Order.Arithmetic.mul_pos_direct (by decide)
          (Dense.Gaussian.Bounds.Box.denseEvalNormMajorant_pos _ _)) squarePositive)
  change dominance ^ 2 / (4 * (2 * majorant * radius ^ 2)) ≤ radius ^ 2 / 512
  apply (Fraction.Order.Field.div_le_iff_pos denominatorPositive).mpr
  calc
    dominance ^ 2 ≤ (radius ^ 2 / 8) ^ 2 :=
      Order.Arithmetic.pow_le_pow_direct dominancePositive.le dominanceLe 2
    _ = (radius ^ 2 / 512) * (8 * radius ^ 2) := by
      change (radius ^ 2 * (8 : Fraction.Rational)⁻¹) ^ 2 =
        (radius ^ 2 * (512 : Fraction.Rational)⁻¹) * (8 * radius ^ 2)
      have denominator : (512 : Fraction.Rational) = 8 * 8 * 8 := by
        change ((8 * 8 * 8 : Nat) : Fraction.Rational) = 8 * 8 * 8
        rewrite [Fraction.Cast.natCast_mul_direct, Fraction.Cast.natCast_mul_direct]
        rfl
      have eightPositive : (0 : Fraction.Rational) < 8 :=
        Fraction.Cast.Order.natCast_pos_direct (n := 8) (by decide)
      have cancellation := Fraction.Field.mul_inv_cancel (8 : Fraction.Rational)
        eightPositive.ne'
      rewrite [denominator, Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct]
      calc
        (radius ^ 2 * (8 : Fraction.Rational)⁻¹) ^ 2 =
            (8 * (8 : Fraction.Rational)⁻¹) *
              (radius ^ 2 * (8 : Fraction.Rational)⁻¹) ^ 2 := by
          rewrite [cancellation]
          ring1
        _ = _ := by ring1
    _ ≤ (radius ^ 2 / 512) * (4 * (2 * majorant * radius ^ 2)) := by
      have coefficient := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct majorantFloor squarePositive.le)
        (show (0 : Fraction.Rational) ≤ 8 by decide)
      have denominatorLe : 8 * radius ^ 2 ≤ 4 * (2 * majorant * radius ^ 2) := by
        exact (show 8 * radius ^ 2 = 8 * (1 * radius ^ 2) by ring1).trans_le
          (coefficient.trans_eq (by ring1))
      exact Order.Arithmetic.mul_le_mul_of_nonneg_left_direct denominatorLe
        (Fraction.Order.Field.div_nonneg_direct squarePositive.le
          (Fraction.Cast.Order.natCast_pos_direct (n := 512) (by decide)).le)

/-- The same parameter-free circuit clearance pays every original unit owner's squared Newton radius. -/
theorem uniformRobustClearance_le_radius_sq
    {parameter : Canonical} (unit : normSq parameter = 1)
    (degree : RootDegree) (atLeastTwo : 2 ≤ degree.value) :
    uniformRobustClearance degree atLeastTwo ≤
      Radius.unitRobustRadius unit degree atLeastTwo ^ 2 / 512 := by
  have same := unitRobustClearanceScale_eq_of_normSq_eq unitReferenceParameter_unit unit
    (unitReferenceParameter_unit.trans unit.symm) degree atLeastTwo
  exact same.trans_le (unitRobustClearanceScale_le_radius_sq unit degree atLeastTwo)

end Purelib.RootIsolation.Power.Unit.Clearance

end
