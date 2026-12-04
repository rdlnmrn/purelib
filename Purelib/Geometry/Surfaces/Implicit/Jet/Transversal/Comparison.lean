module

public import Purelib.Geometry.Surfaces.Implicit.Jet.Transversal
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Exact finite displacement along a rational transversal -/

namespace Purelib.Geometry.Surfaces.Implicit.Transversal

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Compare a finite displacement with the first-order corrected tangent.

The displacement splits into an original direction step, a remainder and a
clock displacement along the original transversal. Projection corrects the
remainder by that same transversal. The remaining transversal term measures
the exact gradient reading of the full displacement.
-/
public theorem displacement_sub_tangent (gradient transversal direction displacement remainder : Vector3 Rational)
    (step clock : Rational) (regular : gradient.dot transversal ≠ 0)
    (split : displacement = ((direction.scale step).add remainder).add (transversal.scale clock)) :
    displacement.sub ((tangent gradient transversal direction).scale step) =
      (tangent gradient transversal remainder).add
        (transversal.scale (gradient.dot displacement / gradient.dot transversal)) := by
  let pivot := gradient.dot transversal
  let rate := gradient.dot direction
  let residual := gradient.dot remainder
  have reading : gradient.dot displacement = step * rate + residual + clock * pivot := by
    rw [split, Vector3.dot_add_right, Vector3.dot_add_right, Vector3.dot_scale_right, Vector3.dot_scale_right]
  have scaled : gradient.dot displacement / pivot = step * (rate / pivot) + residual / pivot + clock := by
    apply Fraction.Field.mul_right_cancel_of_ne regular
    calc
      _ = gradient.dot displacement := Fraction.Field.div_mul_cancel_of_ne _ _ regular
      _ = step * rate + residual + clock * pivot := reading
      _ = step * ((rate / pivot) * pivot) + (residual / pivot) * pivot + clock * pivot := by
        rw [Fraction.Field.div_mul_cancel_of_ne _ _ regular, Fraction.Field.div_mul_cancel_of_ne _ _ regular]
      _ = _ := by ring1
  rw [scaled, tangent_eq, tangent_eq, split]
  change (((direction.scale step).add remainder).add (transversal.scale clock)).sub
      ((direction.sub (transversal.scale (rate / pivot))).scale step) =
    (remainder.sub (transversal.scale (residual / pivot))).add
      (transversal.scale (step * (rate / pivot) + residual / pivot + clock))
  apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.scale, Vector3.sub] <;> ring1

end Purelib.Geometry.Surfaces.Implicit.Transversal
