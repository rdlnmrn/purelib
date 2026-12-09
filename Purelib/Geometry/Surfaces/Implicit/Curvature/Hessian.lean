module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Jacobian
public import Purelib.Data.Rat.Sign.Basic
-- Read the oriented area numerator on the same two corrected tangents.
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The ambient Hessian on the original corrected rational tangent directions -/

namespace Purelib.Geometry.Surfaces.Implicit.Transversal

open Purelib.Data.Rat
open Fraction (Rational)
open Sign.Basic (sign sign_mul sign_of_pos)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Geometry.Space

/-- The corrected tangent directions carry the restriction of the original symmetric ambient Hessian.

The two tangent vectors are those of the original transversal elimination.
The symmetric plane form keeps their first, mixed and second ambient pairings.
-/
public def hessianForm (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) : Gram Rational :=
  let left := tangent gradient transversal first
  let right := tangent gradient transversal second
  Gram.ofCoefficients (Graph.pairing ambient left left) (Graph.pairing ambient left right)
    (Graph.pairing ambient right right)

/-- The same original symmetric ambient matrix gives equal mixed tangent pairings in the two orders. -/
private theorem pairing_comm (ambient : Matrix3 Rational) (symmetric : ambient.IsSymmetric)
    (left right : Vector3 Rational) :
    Graph.pairing ambient left right = Graph.pairing ambient right left := by
  have tr : ambient.rt = ambient.tr := congrArg Matrix3.tr symmetric
  have ts : ambient.st = ambient.ts := congrArg Matrix3.ts symmetric
  have rs : ambient.sr = ambient.rs := congrArg Matrix3.rs symmetric
  dsimp only [Graph.pairing, Matrix3.rowMul, Vector3.dot]
  rw [tr, ts, rs]
  ring1

/-- The exact quadratic reading lifts the original two coordinates through the same pivot elimination. -/
public theorem hessianForm_quadrance (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) (symmetric : ambient.IsSymmetric) (point : Point Rational) :
    let tangent := Face.Chart.coordinates (tangent gradient transversal first)
      (tangent gradient transversal second) point
    (hessianForm gradient transversal first second ambient).quadrance point =
      Graph.pairing ambient tangent tangent := by
  let left := tangent gradient transversal first
  let right := tangent gradient transversal second
  change (hessianForm gradient transversal first second ambient).quadrance point =
    Graph.pairing ambient (Face.Chart.coordinates left right point) (Face.Chart.coordinates left right point)
  rw [hessianForm]
  dsimp only [Gram.quadrance, Gram.pairing, Gram.ofCoefficients_matrix]
  change Graph.pairing ambient left left * point.x * point.x +
    Graph.pairing ambient left right * point.x * point.y +
    Graph.pairing ambient left right * point.y * point.x +
    Graph.pairing ambient right right * point.y * point.y = _
  have components :
      Graph.pairing ambient (Face.Chart.coordinates left right point) (Face.Chart.coordinates left right point) =
        Graph.pairing ambient left left * point.x * point.x +
        Graph.pairing ambient left right * point.x * point.y +
        Graph.pairing ambient right left * point.y * point.x +
        Graph.pairing ambient right right * point.y * point.y := by
    dsimp only [Face.Chart.coordinates, Graph.pairing, Matrix3.rowMul, Vector3.dot, Vector3.add, Vector3.scale]
    ring1
  rw [components, pairing_comm ambient symmetric right left]

/-- The exact restriction determinant is the Gauss cofactor times the squared transversal ratio.

The numerator of the ratio is the oriented volume of the original frame.
The denominator is the retained directional derivative along the original
transversal. Both factors use the same chart as the original normal map.
-/
public theorem hessianForm_determinant (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) (symmetric : ambient.IsSymmetric) (regular : gradient.dot transversal ≠ 0) :
    (hessianForm gradient transversal first second ambient).determinant =
      Graph.pairing ambient.adjugate gradient gradient *
        (Vector3.determinant first second transversal / gradient.dot transversal) ^ 2 := by
  let left := tangent gradient transversal first
  let right := tangent gradient transversal second
  let ratio := Vector3.determinant first second transversal / gradient.dot transversal
  let changes := (ambient.rowMul left).cross (ambient.rowMul right)
  have restricted : (hessianForm gradient transversal first second ambient).determinant =
      changes.dot (left.cross right) := by
    rw [hessianForm, Gram.ofCoefficients_determinant]
    change Graph.pairing ambient left left * Graph.pairing ambient right right -
      Graph.pairing ambient left right * Graph.pairing ambient left right = _
    rw [Vector3.binet_cauchy]
    change _ = Graph.pairing ambient left left * Graph.pairing ambient right right -
      Graph.pairing ambient left right * Graph.pairing ambient right left
    rw [pairing_comm ambient symmetric right left]
  have normal : left.cross right = gradient.scale ratio := by
    rw [cross_tangents _ _ _ _ regular, Vector3.dot_comm transversal, Vector3.scalar_triple_product]
  calc
    _ = changes.dot (left.cross right) := restricted
    _ = ratio * GaussMap.transversalNumerator gradient transversal first second ambient := by
      rw [normal, Vector3.dot_scale_right, Vector3.scalar_triple_product,
        GaussMap.transversalNumerator, GaussMap.areaNumerator]
    _ = _ := by
      rw [GaussMap.transversalNumerator_eq _ _ _ _ _ regular]
      change ratio * (Graph.pairing ambient.adjugate gradient gradient * ratio) = _
      ring1

/-- On a regular original chart, the tangent Hessian determinant and Gauss cofactor have the same sign. -/
public theorem hessianForm_sign (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) (symmetric : ambient.IsSymmetric) (regular : gradient.dot transversal ≠ 0)
    (frame : Vector3.determinant first second transversal ≠ 0) :
    sign (hessianForm gradient transversal first second ambient).determinant =
      sign (Graph.pairing ambient.adjugate gradient gradient) := by
  have ratio : Vector3.determinant first second transversal / gradient.dot transversal ≠ 0 := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    exact Fraction.Field.mul_ne_zero_direct frame (Fraction.Field.inv_ne_zero_direct regular)
  rw [hessianForm_determinant _ _ _ _ _ symmetric regular, sign_mul,
    sign_of_pos (Fraction.Order.Arithmetic.exact_rational_sq_pos ratio), Purelib.Data.Int.Arithmetic.mul_one]

end Purelib.Geometry.Surfaces.Implicit.Transversal
