module

public import Purelib.Geometry.Triangles.Radial
public import Purelib.Geometry.Surfaces.Atlas
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # The partial rational inverse of the unit radial triangle -/

public section

namespace Purelib.Geometry.Triangles.Radial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Read radial scale and time using the scale as the time denominator.

The time coordinate has a pole at the original collapsed point. Away from
zero scale, the rational map gives the actual bounded preimage coordinates
for points in the radial triangle.
-/
@[expose] def inverse : RationalMap :=
  let scale := Sparse.add (Sparse.atom 0) (Sparse.atom 1)
  ⟨RationalFunction.ofPolynomial scale, ⟨Sparse.atom 1, scale⟩⟩

/-- Both original inverse coordinates read the radial scale and its quotient time. -/
theorem inverse_eval (query : Point Rational) :
    inverse.eval query = ⟨query.x + query.y, query.y / (query.x + query.y)⟩ := by
  apply Point.ext
  · change (RationalFunction.ofPolynomial _).eval (environment query) = _
    rw [RationalFunction.eval_ofPolynomial, Sparse.eval_add, Sparse.eval_atom, Sparse.eval_atom]
    rfl
  · change (Sparse.atom 1).eval (environment query) /
      (Sparse.add (Sparse.atom 0) (Sparse.atom 1)).eval (environment query) = _
    rw [Sparse.eval_add, Sparse.eval_atom, Sparse.eval_atom]
    rfl

/-- The inverse's time denominator is defined at precisely the nonzero original scales. -/
theorem inverse_defined (query : Point Rational) : inverse.Defined query ↔ query.x + query.y ≠ 0 := by
  change (RationalFunction.ofPolynomial (Sparse.add (Sparse.atom 0) (Sparse.atom 1))).Defined
    (environment query) ∧
      (Sparse.add (Sparse.atom 0) (Sparse.atom 1)).eval (environment query) ≠ 0 ↔ _
  rw [Sparse.eval_add, Sparse.eval_atom, Sparse.eval_atom]
  exact ⟨fun defined => defined.2, fun nonzero => ⟨RationalFunction.defined_ofPolynomial _ _, nonzero⟩⟩

/-- The radial map and its partial inverse are a chart on the nonzero-scale domains. -/
theorem chart : Chart map.eval inverse.eval
    (fun parameter => parameter.x ≠ 0) (fun query => query.x + query.y ≠ 0) where
  image_mem parameter admitted := by
    rw [eval]
    change parameter.x * (1 - parameter.y) + parameter.x * parameter.y ≠ 0
    exact (show parameter.x * (1 - parameter.y) + parameter.x * parameter.y = parameter.x by ring1).symm ▸ admitted
  coordinates_mem query admitted := by
    rw [inverse_eval]
    exact admitted
  coordinates_position parameter admitted := by
    rw [inverse_eval, eval]
    have scale : parameter.x * (1 - parameter.y) + parameter.x * parameter.y = parameter.x := by ring1
    apply Point.ext
    · exact scale
    · change parameter.x * parameter.y / (parameter.x * (1 - parameter.y) + parameter.x * parameter.y) = _
      rw [scale]
      apply Fraction.Field.mul_right_cancel_of_ne admitted
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ admitted]
      ring1
  position_coordinates query admitted := by
    rw [eval, inverse_eval]
    have cancel := Fraction.Field.div_mul_cancel_of_ne query.y (query.x + query.y) admitted
    apply Point.ext
    · change (query.x + query.y) * (1 - query.y / (query.x + query.y)) = query.x
      calc
        _ = query.x + query.y - query.y / (query.x + query.y) * (query.x + query.y) := by ring1
        _ = _ := by rw [cancel]; ring1
    · change (query.x + query.y) * (query.y / (query.x + query.y)) = query.y
      exact (Fraction.Field.mul_comm _ _).trans cancel

/-- On its admitted domain the inverse reads the original radial coordinate selector. -/
theorem inverse_coordinates (query : Point Rational) (nonzero : query.x + query.y ≠ 0) :
    inverse.eval query = coordinates query := by
  have same := coordinates_eval (inverse.eval query) (chart.coordinates_mem query nonzero)
  rw [chart.position_coordinates query nonzero] at same
  exact same.symm

end Purelib.Geometry.Triangles.Radial

end
