module

public import Purelib.RationalFunctions.Curve.Turning.Expression
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Clock variation for a scanned Euclidean turning coefficient -/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Ascending
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

variable {curve : RationalCurve}

/-- Derive a rational clock slope from the same scanned Euclidean turning source.

The actual cached scan supplies the denominator floor. The original
turning quotient supplies both coefficient tables and their Horner scales.
The resulting bound uses direct rational arithmetic.
-/
@[noinline] def euclideanTurningSlope (prepared : Prepared curve 0 1)
    (scan : Comparison prepared.edge 1)
    (defined : ∀ time, scan.interval.Contains time → curve.denominatorAt time ≠ 0) :
    {slope : Rational // 0 ≤ slope ∧
      ∀ first last, scan.interval.Contains first → scan.interval.Contains last →
        Fraction.abs ((prepared.turningCoefficient 1 first).re - (prepared.turningCoefficient 1 last).re) ≤
          slope * Fraction.abs (first - last)} := by
  let expression := prepared.turningExpression prepared.edge.derivatives 1
  let numerator := Rational.Dense.toDense expression.numerator
  let denominator := Rational.Dense.toDense expression.denominator
  let numeratorBounds := Lipschitz.denseHornerSqBounds numerator scan.interval
  let denominatorBounds := Lipschitz.denseHornerSqBounds denominator scan.interval
  let clearance := scan.retained_clearance
  let floor := clearance.bound ^ 2
  have floorPositive : 0 < floor := Arithmetic.exact_rational_sq_pos clearance.positive.ne'
  have normLower (time : Rational) (inside : scan.interval.Contains time) :
      clearance.bound ≤ denominator.eval time := by
    have read := clearance.lower time inside
    change clearance.bound ≤ prepared.edge.realPart.eval time ^ 2 + prepared.edge.imagPart.eval time ^ 2 at read
    rw [Rational.Dense.eval, prepared.turningExpression_denominator]
    exact read.trans_eq (by dsimp only [Turn.Path.value, Pair.norm]; ring1)
  have squaredLower (time : Rational) (inside : scan.interval.Contains time) :
      floor ≤ denominator.eval time ^ 2 :=
    Arithmetic.pow_le_pow_direct clearance.positive.le (normLower time inside) 2
  have numeratorProof := Lipschitz.denseHornerSqBounds_nonneg numerator scan.interval
  have denominatorProof := Lipschitz.denseHornerSqBounds_nonneg denominator scan.interval
  let squaredSlope := Quotient.differenceBound numeratorBounds denominatorBounds floor
  have slopeNonnegative : 0 ≤ squaredSlope := Quotient.differenceBound_nonnegative _ _ _ floorPositive
    numeratorProof.1 numeratorProof.2 denominatorProof.1 denominatorProof.2
  let slope := 1 + squaredSlope
  have slopePositive : 0 ≤ slope :=
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) slopeNonnegative).le
  have squaredPaid : squaredSlope ≤ slope ^ 2 := by
    apply Arithmetic.le_of_sub_nonneg_direct
    have identity : slope ^ 2 - squaredSlope = 1 + squaredSlope + squaredSlope ^ 2 := by
      dsimp only [slope]
      ring1
    rw [identity]
    exact slopePositive.trans
      (by
        have increment := Arithmetic.add_le_add_direct
          (show (1 : Rational) + squaredSlope ≤ 1 + squaredSlope from Basic.le_refl _)
          (Arithmetic.sq_nonneg_direct squaredSlope)
        exact (show (1 : Rational) + squaredSlope = 1 + squaredSlope + 0 by ring1).trans_le increment)
  refine ⟨slope, slopePositive, ?_⟩
  have reading (time : Rational) (inside : scan.interval.Contains time) :
      (prepared.turningCoefficient 1 time).re = numerator.eval time / denominator.eval time := by
    have nonzero : prepared.position 1 time ≠ 0 := by
      intro zero
      have ends : prepared.edge.start ≤ time ∧ time ≤ prepared.edge.stop :=
        ⟨scan.start_eq ▸ inside.1, scan.stop_eq ▸ inside.2⟩
      exact prepared.point_nonzero_of_comparison 1 scan time ends (defined time inside)
        (Purelib.Data.Gaussian.Basic.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
    have read := prepared.turningExpression_physical prepared.edge.derivatives rfl 1 (by decide +kernel)
      expression rfl time (defined time inside) nonzero
    have nonzeroDenominator := (clearance.positive.trans_le (normLower time inside)).ne'
    rw [Rational.Dense.eval] at nonzeroDenominator
    rw [RationalPolynomial.eval_scalar expression time nonzeroDenominator] at read
    rw [Prepared.turningCoefficient_unit, Rational.Dense.eval, Rational.Dense.eval]
    exact (congrArg Canonical.re read).symm
  intro first last firstInside lastInside
  have paid := Quotient.difference_sq_le numerator denominator scan.interval numeratorBounds denominatorBounds
    rfl rfl floor floorPositive squaredLower firstInside lastInside
  rw [reading first firstInside, reading last lastInside]
  apply Arithmetic.le_of_sq_le_sq_direct
    (Arithmetic.mul_nonneg_direct slopePositive (Arithmetic.abs_nonneg_direct _))
  rewrite [Bounds.Abs.abs_sq_direct, Fraction.Field.mul_pow_direct, Bounds.Abs.abs_sq_direct]
  exact paid.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct squaredPaid (Arithmetic.sq_nonneg_direct _))

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
