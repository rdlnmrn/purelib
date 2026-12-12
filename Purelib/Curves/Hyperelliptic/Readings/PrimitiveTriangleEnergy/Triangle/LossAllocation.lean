module

public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Finite loss allocation from the actual paid positive child -/

namespace Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Energy
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)

variable {polynomial : CoefficientPolynomial} {box : Box} {primitive : DensePrimitive polynomial box}
  {center reading : Canonical} {radius epsilon : Rational}

/-- Read the positive energy of the original three cached primitive values. -/
@[expose] public def paidEnergy (saved : PreparedTriangle primitive center radius epsilon reading) : Rational :=
  AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint saved.values.first)
    (Polygon.energyPrimitivePoint saved.values.second)
    (Polygon.energyPrimitivePoint saved.values.third)

/-- The energy uses the exact strict bound retained by the paid child. -/
public theorem paidEnergy_positive (saved : PreparedTriangle primitive center radius epsilon reading) :
    0 < saved.paidEnergy := saved.energy_positive

/-- Allocate half the actual positive child energy across the original finite family count with one spare share. -/
@[expose] public def lossRequest (saved : PreparedTriangle primitive center radius epsilon reading)
    (cellCount : Nat) : Rational :=
  (saved.paidEnergy / 2) / ((cellCount : Rational) + 1)

/-- The paid child supplies a positive request to each original block. -/
public theorem lossRequest_positive (saved : PreparedTriangle primitive center radius epsilon reading)
    (cellCount : Nat) : 0 < saved.lossRequest cellCount :=
  Field.div_pos_direct (Field.div_pos_direct saved.paidEnergy_positive (by decide))
    (Arithmetic.add_pos_of_nonneg_of_pos_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
      (by decide))

/-- Summing the unchanged original block requests spends at most half the retained positive energy. -/
public theorem lossRequests_le (saved : PreparedTriangle primitive center radius epsilon reading)
    (cellCount : Nat) :
    sumFin (fun _ : Fin cellCount => saved.lossRequest cellCount) ≤ saved.paidEnergy / 2 := by
  let share := saved.lossRequest cellCount
  have countLe : (cellCount : Rational) ≤ (cellCount : Rational) + 1 :=
    (show (cellCount : Rational) = (cellCount : Rational) + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide))
  have denominator := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le cellCount)) (by decide : (0 : Rational) < 1)
  have exactShare : ((cellCount : Rational) + 1) * share = saved.paidEnergy / 2 := by
    calc
      _ = share * ((cellCount : Rational) + 1) := by ring1
      _ = _ := Rat.Fraction.Field.div_mul_cancel_of_ne _ _ denominator.ne'
  exact ((Purelib.Algebra.FiniteSum.Fin.Rational.sum_constant cellCount share).le.trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct countLe (saved.lossRequest_positive cellCount).le)).trans_eq
    exactShare

end Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle
