module

import Purelib.Polynomial.Dense.Gaussian.Constants
import Purelib.Data.Nat.Subtraction

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.Norm.Nonzero
import Purelib.Data.Gaussian.Power
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.Polynomial.Winding.Polygon.Comparison
public import Purelib.Polynomial.Winding.Polygon.Comparison.Dominance
import Purelib.RootIsolation.Power.Unit.Box
public import Purelib.RootIsolation.Power.Unit.Move.Budget
import Purelib.RootIsolation.Power.Unit.Segment.Bounds
import Purelib.RootIsolation.Power.Unit.Segment.Residual
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Geometry.Rational.Box.Basic

open Purelib.Geometry

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Constants (gaussianConstant)

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Winding.Polygon.Comparison (SegmentHomotopyFormula)

open Purelib.Data.Gaussian.Norm.Basic (normSq)

open Purelib.Data

open Purelib

open Purelib.Data.Rat

open Purelib.Polynomial

open Purelib.RootIsolation

section
public section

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

namespace Purelib.RootIsolation.Power.Unit.Segment.Homotopy

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (sub_im sub_re)

/-- Edgewise finite Rouché formula from a displayed residual estimate. -/
private theorem unitRobustSegmentHomotopy_of_residual
    {source parameterStart parameterFinish start finish : Canonical}
    (sourceUnit : normSq source = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (index : Fin degree.value)
    (startInside : (Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeAtLeastTwo index).Contains start)
    (finishInside : (Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeAtLeastTwo index).Contains finish)
    (residual : ∀ {time : Fraction.Rational},
      (0 : Fraction.Rational) ≤ time ∧ time ≤ 1 →
      normSq
          ((Rational.Affine.line start (finish - start) time) ^ degree.value -
            Rational.Affine.line parameterStart
              (parameterFinish - parameterStart) time) ≤
        (1 / 8 : Fraction.Rational)) :
    SegmentHomotopyFormula
      (Power.Coordinate.coordinatePositivePower (degree.value - 1))
      Monomial.Coordinate.coordinatePolynomial start finish parameterStart
        parameterFinish := open Purelib.Geometry.Rational in by
  let power := Power.Coordinate.coordinatePositivePower (degree.value - 1)
  let coordinate := Monomial.Coordinate.coordinatePolynomial
  have exponent : degree.value - 1 + 1 = degree.value :=
    Nat.Subtraction.sub_add_cancel degree.positive
  apply SegmentHomotopyFormula.of_normDominance power coordinate start finish parameterStart parameterFinish
    (1 / 8) (by decide)
  intro time timeInside
  have powerLower := Bounds.unitRobustSegment_power_lower
    (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeAtLeastTwo
    index startInside finishInside timeInside
  rewrite [← Power.normSq_pow] at powerLower
  have dominance := (show (1 / 8 : Fraction.Rational) = 1 / 4 - 1 / 8 by decide).trans_le
    (Fraction.Order.Arithmetic.sub_le_sub_direct powerLower (residual timeInside))
  simpa only [-eq_self, -iff_self, power, coordinate, Power.Coordinate.coordinatePositivePower_eval,
    Monomial.Coordinate.coordinatePolynomial_eval, exponent] using dominance

/-- The original robust residual margin survives multiplication of both polynomial images.

The supplied source box and actual segment endpoints provide the same
quarter power lower bound and eighth residual estimate as the unscaled
comparison. No geometric reading or numerical preparation is replaced.
-/
private theorem unitRobustSegmentHomotopy_mul_of_residual
    {source parameterStart parameterFinish start finish : Canonical}
    (sourceUnit : normSq source = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (index : Fin degree.value)
    (startInside : (Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeAtLeastTwo index).Contains start)
    (finishInside : (Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeAtLeastTwo index).Contains finish)
    (factor : Canonical) (nonzero : factor ≠ 0)
    (residual : ∀ {time : Fraction.Rational},
      (0 : Fraction.Rational) ≤ time ∧ time ≤ 1 →
      normSq
          ((Rational.Affine.line start (finish - start) time) ^ degree.value -
            Rational.Affine.line parameterStart
              (parameterFinish - parameterStart) time) ≤
        (1 / 8 : Fraction.Rational)) :
    SegmentHomotopyFormula
      (gaussianConstant factor * Power.Coordinate.coordinatePositivePower (degree.value - 1))
      (gaussianConstant factor * Monomial.Coordinate.coordinatePolynomial) start finish parameterStart
        parameterFinish := open Purelib.Geometry.Rational in by
  let power := Power.Coordinate.coordinatePositivePower (degree.value - 1)
  let coordinate := Monomial.Coordinate.coordinatePolynomial
  have exponent : degree.value - 1 + 1 = degree.value :=
    Nat.Subtraction.sub_add_cancel degree.positive
  refine SegmentHomotopyFormula.of_normDominance_mul_left power coordinate start finish
    parameterStart parameterFinish (1 / 8) (by decide) ?_ factor nonzero
  intro time timeInside
  have powerLower := Bounds.unitRobustSegment_power_lower
    (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeAtLeastTwo
    index startInside finishInside timeInside
  rewrite [← Power.normSq_pow] at powerLower
  have dominance := (show (1 / 8 : Fraction.Rational) = 1 / 4 - 1 / 8 by decide).trans_le
    (Fraction.Order.Arithmetic.sub_le_sub_direct powerLower (residual timeInside))
  simpa only [-eq_self, -iff_self, power, coordinate, Power.Coordinate.coordinatePositivePower_eval,
    Monomial.Coordinate.coordinatePolynomial_eval, exponent] using dominance

end Purelib.RootIsolation.Power.Unit.Segment.Homotopy

end

section
public section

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

namespace Purelib.RootIsolation.Power.Unit.Segment.Homotopy

open Purelib.Data.Gaussian

/-- The two connector edges after a parameter move are compared with the
constant target parameter. -/
theorem unitRobustSegmentConstantTargetHomotopy
    {source target start finish : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : Move.Budget.UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : Fin degree.value)
    (startInside : (Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeAtLeastTwo index).Contains start)
    (finishInside : (Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeAtLeastTwo index).Contains finish) :
    SegmentHomotopyFormula
      (Power.Coordinate.coordinatePositivePower (degree.value - 1))
      Monomial.Coordinate.coordinatePolynomial start finish target target := by
  apply unitRobustSegmentHomotopy_of_residual sourceUnit degree degreeAtLeastTwo
    index startInside finishInside
  intro time timeInside
  rw [Rational.Affine.Segment.line_self]
  exact Residual.unitRobustSegment_constantTarget_residual_le_eighth sourceUnit
    targetUnit degree degreeAtLeastTwo small index startInside finishInside
    timeInside

/-- A common nonzero Gaussian factor compares the same robust segment and retained parameter readings.

The original small move, degree index and both box memberships provide
the existing residual bound. Its positive dominance margin is multiplied
by the squared norm of the supplied common factor.
-/
theorem unitRobustSegmentConstantTargetHomotopy_mul
    {source target start finish : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : Move.Budget.UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : Fin degree.value)
    (startInside : (Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeAtLeastTwo index).Contains start)
    (finishInside : (Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeAtLeastTwo index).Contains finish)
    (factor : Canonical) (nonzero : factor ≠ 0) :
    SegmentHomotopyFormula
      (gaussianConstant factor * Power.Coordinate.coordinatePositivePower (degree.value - 1))
      (gaussianConstant factor * Monomial.Coordinate.coordinatePolynomial) start finish target target := by
  apply unitRobustSegmentHomotopy_mul_of_residual sourceUnit degree degreeAtLeastTwo
    index startInside finishInside factor nonzero
  intro time timeInside
  rw [Rational.Affine.Segment.line_self]
  exact Residual.unitRobustSegment_constantTarget_residual_le_eighth sourceUnit
    targetUnit degree degreeAtLeastTwo small index startInside finishInside
    timeInside
end Purelib.RootIsolation.Power.Unit.Segment.Homotopy

end

section
public section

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

namespace Purelib.RootIsolation.Power.Unit.Segment.Homotopy

open Purelib.Data.Gaussian

/-- Edgewise finite Rouché formula comparing a robust lifted segment with
the synchronized parameter segment. -/
theorem unitRobustSegmentHomotopy
    {source target start finish : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : Move.Budget.UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : Fin degree.value)
    (startInside : (Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeAtLeastTwo index).Contains start)
    (finishInside : (Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeAtLeastTwo index).Contains finish) :
    SegmentHomotopyFormula
      (Power.Coordinate.coordinatePositivePower (degree.value - 1))
      Monomial.Coordinate.coordinatePolynomial start finish source target := by
  apply unitRobustSegmentHomotopy_of_residual sourceUnit degree degreeAtLeastTwo
    index startInside finishInside
  intro time timeInside
  exact Residual.unitRobustSegment_parameter_residual_le_eighth sourceUnit targetUnit
    degree degreeAtLeastTwo small index startInside finishInside timeInside

/-- A common nonzero Gaussian factor compares the same robust segment and retained parameter readings.

The original small move, degree index and both box memberships provide
the existing residual bound. Its positive dominance margin is multiplied
by the squared norm of the supplied common factor.
-/
theorem unitRobustSegmentHomotopy_mul
    {source target start finish : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : Move.Budget.UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : Fin degree.value)
    (startInside : (Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeAtLeastTwo index).Contains start)
    (finishInside : (Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeAtLeastTwo index).Contains finish)
    (factor : Canonical) (nonzero : factor ≠ 0) :
    SegmentHomotopyFormula
      (gaussianConstant factor * Power.Coordinate.coordinatePositivePower (degree.value - 1))
      (gaussianConstant factor * Monomial.Coordinate.coordinatePolynomial) start finish source target := by
  apply unitRobustSegmentHomotopy_mul_of_residual sourceUnit degree degreeAtLeastTwo
    index startInside finishInside factor nonzero
  intro time timeInside
  exact Residual.unitRobustSegment_parameter_residual_le_eighth sourceUnit targetUnit
    degree degreeAtLeastTwo small index startInside finishInside timeInside
end Purelib.RootIsolation.Power.Unit.Segment.Homotopy

end
