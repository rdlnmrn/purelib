module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Chord
-- The first-axis model has a literal zero second coefficient and symmetric endpoint chord.
import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Slope
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # First-axis slope chord readings compared with tagged tangent readings -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection

open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.RationalForm (value)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The actual first-axis coefficient pays the slope velocity residual and its own endpoint variation. -/
public def tangentChordAllowance (time : Rational) (first last : Point Rational) (velocityError : Rational) :
    Rational :=
  let f := (slice time).get 0
  let a := f.eval first.environment
  let b := f.eval last.environment
  Fraction.abs a * velocityError + Fraction.abs (last.x - first.x) * (Fraction.abs (a - b) / 2)

attribute [local irreducible] denominator firstGram in
/-- Retag the original first-axis velocity reading onto the same oriented endpoint chord.

The first residual measures the difference between the signed
clock-width tangent component and the actual slope displacement.
The second pays the observed coefficient variation between the two
original slope tags.
-/
public theorem abs_tangentSlice_sub_chord_le (time clockStep : Rational) (first last velocity : Point Rational)
    {velocityError : Rational}
    (paid : Fraction.abs (clockStep * velocity.x - (last.x - first.x)) ≤ velocityError) :
    Fraction.abs (clockStep * value (slice time) first velocity - chordSlice time first last) ≤
      tangentChordAllowance time first last velocityError := by
  let coefficient := (slice time).get 0
  let a := coefficient.eval first.environment
  let b := coefficient.eval last.environment
  let width := last.x - first.x
  let step := clockStep * velocity.x
  have zero : (slice time).get 1 = RationalFunction.constant 0 := by
    unfold slice
    rw [vectorOfFn_apply, ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0)]
  have sampled : value (slice time) first velocity = velocity.x * a := by
    unfold value
    rw [zero, RationalFunction.eval_constant]
    ring1
  unfold chordSlice
  rw [sampled]
  have halfNonnegative := (Field.inv_pos_direct (by decide +kernel : (0 : Rational) < 2)).le
  rw [show clockStep * (velocity.x * a) - width * ((a + b) / 2) =
      a * (step - width) + width * ((a - b) / 2) by
    have one := Fraction.Field.mul_inv_cancel (2 : Rational) (by decide +kernel)
    simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = a * (step - width * (2 * (2 : Rational)⁻¹)) + width * ((a - b) * (2 : Rational)⁻¹) := by
        unfold step
        ring1
      _ = _ := by rw [one, Fraction.Field.mul_one_direct]]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_mul_direct, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct,
    abs_of_nonnegative halfNonnegative]
  exact Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct paid
    (Arithmetic.abs_nonneg_direct a)) le_rfl

end Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection
