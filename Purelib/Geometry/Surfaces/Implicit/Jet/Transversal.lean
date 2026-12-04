module

public import Purelib.Geometry.Space.Face.Chart
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # The induced rational metric of an implicit transversal

The original local directions vary while the transversal clock is fixed.
Solving the differentiated implicit equation along the transversal corrects
each direction. The corrected edges determine the spatial tangent plane
and its intrinsic Gram form by exact rational operations.
-/

namespace Purelib.Geometry.Surfaces.Implicit.Transversal

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Space
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Correct a spatial direction by changing the transversal clock.

The clock's derivative is the negative directional derivative divided by
the original transversal derivative. Geometric readback requires the latter
to be nonzero.
-/
public def tangent (gradient transversal direction : Vector3 Rational) : Vector3 Rational :=
  direction.sub (transversal.scale (gradient.dot direction / gradient.dot transversal))

/-- The corrected direction uses the original direction and the exact clock slope. -/
public theorem tangent_eq (gradient transversal direction : Vector3 Rational) :
    tangent gradient transversal direction =
      direction.sub (transversal.scale (gradient.dot direction / gradient.dot transversal)) :=
  (rfl)

/-- The corrected direction annihilates the original implicit differential. -/
public theorem dot_tangent (gradient transversal direction : Vector3 Rational)
    (regular : gradient.dot transversal ≠ 0) :
    gradient.dot (tangent gradient transversal direction) = 0 := by
  have distributed : gradient.dot (tangent gradient transversal direction) =
      gradient.dot direction -
        (gradient.dot direction / gradient.dot transversal) * gradient.dot transversal := by
    unfold tangent Vector3.sub Vector3.scale Vector3.dot
    ring1
  rw [distributed, Fraction.Field.div_mul_cancel_of_ne _ _ regular, sub_self]

/-- Multiplication by the transversal derivative clears the denominators in the oriented cross product. -/
private theorem scale_cross (gradient transversal first second : Vector3 Rational)
    (regular : gradient.dot transversal ≠ 0) :
    Vector3.scale (gradient.dot transversal)
        ((tangent gradient transversal first).cross (tangent gradient transversal second)) =
      gradient.scale (transversal.dot (first.cross second)) := by
  let pivot := gradient.dot transversal
  let firstRatio := gradient.dot first / pivot
  let secondRatio := gradient.dot second / pivot
  calc
    _ = Vector3.sub
          (((first.cross second).scale pivot).sub ((first.cross transversal).scale (secondRatio * pivot)))
          ((transversal.cross second).scale (firstRatio * pivot)) := by
      change ((first.sub (transversal.scale firstRatio)).cross
        (second.sub (transversal.scale secondRatio))).scale pivot = _
      apply Vector3.ext <;> dsimp only [Vector3.scale, Vector3.sub, Vector3.cross] <;> ring1
    _ = _ := by
      change Vector3.sub
        (((first.cross second).scale pivot).sub
          ((first.cross transversal).scale ((gradient.dot second / pivot) * pivot)))
        ((transversal.cross second).scale ((gradient.dot first / pivot) * pivot)) = _
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ regular, Fraction.Field.div_mul_cancel_of_ne _ _ regular]
      unfold pivot
      apply Vector3.ext <;> dsimp only [Vector3.scale, Vector3.dot, Vector3.sub, Vector3.cross] <;> ring1

/-- The actual oriented tangent cross product equals a rational multiple of the original gradient.

The numerator is the oriented volume of the two uncorrected directions and
their transversal. The denominator is the derivative along that transversal.
-/
public theorem cross_tangents (gradient transversal first second : Vector3 Rational)
    (regular : gradient.dot transversal ≠ 0) :
    (tangent gradient transversal first).cross (tangent gradient transversal second) =
      gradient.scale (transversal.dot (first.cross second) / gradient.dot transversal) := by
  let pivot := gradient.dot transversal
  let triple := transversal.dot (first.cross second)
  have scaled : (gradient.scale (triple / pivot)).scale pivot = gradient.scale triple := by
    rw [Vector3.scale_scale, mul_comm pivot, Fraction.Field.div_mul_cancel_of_ne _ _ regular]
  have equalScales := (scale_cross gradient transversal first second regular).trans scaled.symm
  exact Vector3.ext
    (Fraction.mul_left_cancel_of_nonzero regular (congrArg Vector3.t equalScales))
    (Fraction.mul_left_cancel_of_nonzero regular (congrArg Vector3.r equalScales))
    (Fraction.mul_left_cancel_of_nonzero regular (congrArg Vector3.s equalScales))

/-- The oriented volume with the fixed transversal is preserved by the two clock corrections. -/
public theorem determinant_tangents (gradient transversal first second : Vector3 Rational) :
    Vector3.determinant (tangent gradient transversal first)
        (tangent gradient transversal second) transversal =
      Vector3.determinant first second transversal := by
  unfold tangent Vector3.determinant Vector3.sub Vector3.scale
  ring1

/-- The two corrected tangents carry the metric induced by the spatial pairing. -/
public def gram (gradient transversal first second : Vector3 Rational) : Gram Rational :=
  Face.Chart.gram (tangent gradient transversal first) (tangent gradient transversal second)

/-- The retained Gram form reads the two original corrected spatial tangents. -/
public theorem gram_eq (gradient transversal first second : Vector3 Rational) :
    gram gradient transversal first second =
      Face.Chart.gram (tangent gradient transversal first) (tangent gradient transversal second) :=
  (rfl)

/-- The exact rational area determinant of the corrected local chart.

Its factors are the square of the original oriented volume divided by the
transversal derivative, and the quadrance of the original gradient.
-/
public theorem gram_determinant (gradient transversal first second : Vector3 Rational)
    (regular : gradient.dot transversal ≠ 0) :
    (gram gradient transversal first second).determinant =
      (Vector3.determinant first second transversal / gradient.dot transversal) ^ 2 *
        gradient.quadrance := by
  unfold gram
  rw [Face.Chart.gram_determinant, cross_tangents _ _ _ _ regular, Vector3.quadrance_scale,
    Vector3.dot_comm transversal, Vector3.scalar_triple_product]

/-- A nonzero original frame volume makes the corrected tangents independent. -/
private theorem cross_tangents_ne_zero (gradient transversal first second : Vector3 Rational)
    (frame : Vector3.determinant first second transversal ≠ 0) :
    (tangent gradient transversal first).cross (tangent gradient transversal second) ≠ Vector3.zero := by
  intro vanishes
  apply frame
  rw [← determinant_tangents gradient transversal, ← Vector3.scalar_triple_product, vanishes,
    Vector3.dot_zero_left]

/-- The corrected local Gram form is positive for an original spatial frame. -/
public theorem gram_positive (gradient transversal first second : Vector3 Rational)
    (frame : Vector3.determinant first second transversal ≠ 0) :
    (gram gradient transversal first second).Positive :=
  Face.Chart.gram_positive _ _ (cross_tangents_ne_zero gradient transversal first second frame)

/-- Retain the Gram form and its positivity in the original chart owner. -/
public def chart (gradient transversal first second : Vector3 Rational)
    (frame : Vector3.determinant first second transversal ≠ 0) :
    Face.Chart (tangent gradient transversal first) (tangent gradient transversal second) :=
  Face.Chart.ofEdges _ _ (cross_tangents_ne_zero gradient transversal first second frame)

/-- The retained positive form is the induced form of the same corrected tangents. -/
public theorem chart_form (gradient transversal first second : Vector3 Rational)
    (frame : Vector3.determinant first second transversal ≠ 0) :
    (chart gradient transversal first second frame).form = gram gradient transversal first second :=
  (chart gradient transversal first second frame).form_eq

end Purelib.Geometry.Surfaces.Implicit.Transversal
