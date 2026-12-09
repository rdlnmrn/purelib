module

public import Purelib.Geometry.Surfaces.Implicit.Jet
public import Purelib.Geometry.Surfaces.Implicit.Jet.Transversal
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! The signed Jacobian numerator of the original rational Gauss map. -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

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

end Purelib.Geometry.Surfaces.Implicit.GaussMap
