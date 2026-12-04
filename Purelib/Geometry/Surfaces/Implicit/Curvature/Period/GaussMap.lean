module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal
public import Purelib.Data.Rat.Sign.Basic
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Gauss-map determinants of the original rational implicit jets

A normal is represented by the original gradient. The oriented sphere
area uses the alternating determinant of that representative and its
two variations. Removing the radial component of either variation
does not change this determinant.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Rat
open Fraction (Rational)
open Sign.Basic (sign sign_mul sign_of_pos)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

namespace GaussMap

/-- The oriented area numerator of a normal representative and its two parameter variations. -/
@[expose] public def areaNumerator (normal first second : Vector3 Rational) : Rational :=
  Vector3.determinant first second normal

/-- The area numerator reads the signed determinant of the two variations and the original normal. -/
public theorem areaNumerator_eq (normal first second : Vector3 Rational) :
    areaNumerator normal first second = Vector3.determinant first second normal := (rfl)

/-- Adding radial components to the two original variations preserves the signed area numerator. -/
public theorem areaNumerator_add_radial (normal first second : Vector3 Rational) (a b : Rational) :
    areaNumerator normal (first.add (normal.scale a)) (second.add (normal.scale b)) =
      areaNumerator normal first second := by
  unfold areaNumerator Vector3.add Vector3.scale Vector3.determinant
  ring1

/-- The Hessian action transforms the area numerator by the original adjugate. -/
private theorem areaNumerator_hessian (normal first second : Vector3 Rational) (ambient : Matrix3 Rational) :
    areaNumerator normal (ambient.rowMul first) (ambient.rowMul second) =
      Graph.pairing ambient.adjugate normal (first.cross second) := by
  unfold areaNumerator Vector3.determinant Graph.pairing Matrix3.rowMul Matrix3.adjugate Vector3.dot Vector3.cross
  ring1

/-- The exact Gauss-map numerator of the original gradient and the two corrected tangent directions.

The two variations are the original Hessian applied to the two spatial
directions of the implicit chart. Their normal components may be
discarded by the radial invariance of the area numerator.
-/
@[expose] public def transversalNumerator (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) : Rational :=
  areaNumerator gradient (ambient.rowMul (Transversal.tangent gradient transversal first))
    (ambient.rowMul (Transversal.tangent gradient transversal second))

/-- The transversal numerator reads the actual two corrected Hessian directions. -/
public theorem transversalNumerator_def (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) : transversalNumerator gradient transversal first second ambient =
      areaNumerator gradient (ambient.rowMul (Transversal.tangent gradient transversal first))
        (ambient.rowMul (Transversal.tangent gradient transversal second)) := (rfl)

/-- The original Gauss-map numerator is the curvature cofactor times the oriented transversal ratio. -/
public theorem transversalNumerator_eq (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) (regular : gradient.dot transversal ≠ 0) :
    transversalNumerator gradient transversal first second ambient =
      Graph.pairing ambient.adjugate gradient gradient *
        (Vector3.determinant first second transversal / gradient.dot transversal) := by
  unfold transversalNumerator
  rw [areaNumerator_hessian, Transversal.cross_tangents _ _ _ _ regular,
    Vector3.dot_comm transversal (first.cross second), Vector3.scalar_triple_product]
  unfold Graph.pairing
  rw [Vector3.dot_scale_right, Fraction.Field.mul_comm]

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
    (ambient : Matrix3 Rational) (time : Rational) (regular : 0 < gradient.dot transversal)
    (frame : 0 < Vector3.determinant first second transversal) :
    sign (periodDensity gradient transversal first second ambient time) =
      sign (transversalNumerator gradient transversal first second ambient) := by
  have denominator := Transversal.periodDenominator_pos gradient transversal first second time regular.ne' frame.ne'
  unfold periodDensity
  rw [Fraction.Field.div_eq_mul_inv_direct, sign_mul,
    sign_of_pos (Fraction.Order.Field.inv_pos_direct denominator), Purelib.Data.Int.Arithmetic.mul_one,
    sign_mul, sign_of_pos regular, Purelib.Data.Int.Arithmetic.mul_one,
    sign_mul, sign_of_pos frame, Purelib.Data.Int.Arithmetic.mul_one]

end GaussMap

end Purelib.Geometry.Surfaces.Implicit
