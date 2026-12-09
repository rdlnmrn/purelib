module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Jacobian
public import Purelib.Data.Rat.Sign.Basic
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! Read the exact Gauss numerator in rational quarter-period units. -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Rat
open Fraction (Rational)
open Sign.Basic (sign sign_mul sign_of_pos)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

namespace GaussMap

/-- Read the original Gauss-map numerator in the same rational quarter-period units as the implicit chart. -/
public def periodDensity (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) (time : Rational) : Rational :=
  transversalNumerator gradient transversal first second ambient *
    Vector3.determinant first second transversal * gradient.dot transversal /
      Transversal.periodDenominator gradient transversal first second time

/-- The signed Gauss-map expression equals the original rational curvature density at every auxiliary tag.

The same transversal, original Gram determinant and auxiliary clock
determine the positive denominator. The oriented volume keeps the
original coordinate orientation while converting the determinant
numerator into the curvature reading.
-/
public theorem periodDensity_eq (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) (time : Rational) (regular : gradient.dot transversal ≠ 0)
    (frame : Vector3.determinant first second transversal ≠ 0) :
    periodDensity gradient transversal first second ambient time =
      Transversal.periodDensity gradient transversal first second ambient time := by
  unfold periodDensity
  rw [Transversal.periodDensity_eq_quotient _ _ _ _ _ _ regular frame, transversalNumerator_eq _ _ _ _ _ regular]
  apply congrArg (fun numerator : Rational => numerator / Transversal.periodDenominator
    gradient transversal first second time)
  let cofactor := Graph.pairing ambient.adjugate gradient gradient
  let volume := Vector3.determinant first second transversal
  let pivot := gradient.dot transversal
  change cofactor * (volume / pivot) * volume * pivot = cofactor * volume ^ 2
  calc
    _ = cofactor * ((volume / pivot) * pivot) * volume := by ring1
    _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ regular]; ring1

/-- A positively oriented regular chart keeps the exact sign of the normal-area numerator. -/
public theorem periodDensity_sign (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) (time : Rational)
    (oriented : 0 < Vector3.determinant first second transversal * gradient.dot transversal) :
    sign (periodDensity gradient transversal first second ambient time) =
      sign (transversalNumerator gradient transversal first second ambient) := by
  have frameNe : Vector3.determinant first second transversal ≠ 0 := fun zero => by
    rw [zero, zero_mul] at oriented
    exact oriented.2 (le_rfl)
  have regularNe : gradient.dot transversal ≠ 0 := fun zero => by
    rw [zero, mul_zero] at oriented
    exact oriented.2 (le_rfl)
  have denominator := Transversal.periodDenominator_pos gradient transversal first second time regularNe frameNe
  unfold periodDensity
  rw [mul_assoc, Fraction.Field.div_eq_mul_inv_direct, sign_mul,
    sign_of_pos (Fraction.Order.Field.inv_pos_direct denominator), Purelib.Data.Int.Arithmetic.mul_one,
    sign_mul, sign_of_pos oriented, Purelib.Data.Int.Arithmetic.mul_one]

end GaussMap

end Purelib.Geometry.Surfaces.Implicit
