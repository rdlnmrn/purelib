module

public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Tactic.Ring

/-! # Ordinary loss allocation from the saved child's affine footprint floor -/

namespace Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Algebra.FiniteSum.Fin (sumFin)

variable {polynomial : CoefficientPolynomial} {box : Box} {primitive : DensePrimitive polynomial box}
  {center reading : Canonical} {radius epsilon : Rational}

/-- The saved signed footprint area times its certified affine density, scaled by the original clip bound. -/
@[expose] public def affineFootprintFloor (saved : PreparedTriangle primitive center radius epsilon reading) :
    Rational :=
  (normSq reading / 4 / 256) * (saved.step ^ 2 / 2)

/-- The affine floor is positive for the original positive child and its original nonzero reading. -/
public theorem affineFootprintFloor_positive (saved : PreparedTriangle primitive center radius epsilon reading)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon) (readingPositive : 0 < normSq reading) :
    0 < saved.affineFootprintFloor := by
  have tolerancePositive : 0 < epsilon ^ 2 / 2 :=
    Field.div_pos_direct (Arithmetic.pow_pos_direct epsilonPositive 2) (by decide)
  have step := triangleStep_bounds radiusPositive primitive.remainderBound_nonnegative tolerancePositive
  have stepPositive : 0 < saved.step := step.1.trans_eq saved.1.property.symm
  exact Arithmetic.mul_pos_direct
    (Field.div_pos_direct (Field.div_pos_direct readingPositive (by decide))
      (Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < (256 : Nat))))
    (Field.div_pos_direct (Arithmetic.pow_pos_direct stepPositive 2) (by decide))

/-- Allocate half the affine footprint floor across the original cells with one spare share. -/
@[expose] public def affineLossRequest (saved : PreparedTriangle primitive center radius epsilon reading)
    (cellCount : Nat) : Rational :=
  (saved.affineFootprintFloor / 2) / ((cellCount : Rational) + 1)

/-- Each original cell receives a positive request from the saved footprint floor. -/
public theorem affineLossRequest_positive (saved : PreparedTriangle primitive center radius epsilon reading)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon)
    (readingPositive : 0 < normSq reading) (cellCount : Nat) : 0 < saved.affineLossRequest cellCount :=
  Field.div_pos_direct
    (Field.div_pos_direct (saved.affineFootprintFloor_positive radiusPositive epsilonPositive readingPositive)
      (by decide))
    (Arithmetic.add_pos_of_nonneg_of_pos_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) (by decide))

/-- The spare share keeps the complete loss requests strictly below the paid half floor. -/
public theorem affineLossRequests_lt (saved : PreparedTriangle primitive center radius epsilon reading)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon)
    (readingPositive : 0 < normSq reading) (cellCount : Nat) :
    sumFin (fun _ : Fin cellCount => saved.affineLossRequest cellCount) < saved.affineFootprintFloor / 2 := by
  let share := saved.affineLossRequest cellCount
  have countLt : (cellCount : Rational) < (cellCount : Rational) + 1 :=
    (show (cellCount : Rational) = (cellCount : Rational) + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) _)
  have denominator := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le cellCount)) (by decide : (0 : Rational) < 1)
  have exactShare : ((cellCount : Rational) + 1) * share = saved.affineFootprintFloor / 2 :=
    (Fraction.Field.mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne _ _ denominator.ne')
  exact ((Algebra.FiniteSum.Fin.Rational.sum_constant cellCount share).le.trans_lt
    (Arithmetic.mul_lt_mul_of_pos_right_direct countLt
      (saved.affineLossRequest_positive radiusPositive epsilonPositive readingPositive cellCount))).trans_eq
    exactShare

/-- The complete ordinary request family spends at most half the same affine footprint floor. -/
public theorem affineLossRequests_le (saved : PreparedTriangle primitive center radius epsilon reading)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon)
    (readingPositive : 0 < normSq reading) (cellCount : Nat) :
    sumFin (fun _ : Fin cellCount => saved.affineLossRequest cellCount) ≤ saved.affineFootprintFloor / 2 :=
  (saved.affineLossRequests_lt radiusPositive epsilonPositive readingPositive cellCount).le

end Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle
