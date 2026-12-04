module

public import Purelib.Geometry.Rational.Plane.Turn.Direction.Order
public import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # An exact oriented transverse chart along a rational spatial edge -/

namespace Purelib.Geometry.Space.Edge

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Read three coordinates from a chosen cyclic starting axis. -/
@[expose] public def cyclic (axis : Fin 3) (vector : Vector3 Rational) : Vector3 Rational :=
  if axis = 0 then vector
  else if axis = 1 then ⟨vector.r, vector.s, vector.t⟩
  else ⟨vector.s, vector.t, vector.r⟩

/-- The two cyclic axis changes preserve the original oriented determinant. -/
private theorem determinant_cyclic (axis : Fin 3) (first middle last : Vector3 Rational) :
    Vector3.determinant (cyclic axis first) (cyclic axis middle) (cyclic axis last) =
      Vector3.determinant first middle last := by
  have slots : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide +kernel
  rcases slots axis with rfl | rfl | rfl
  · rfl
  · change Vector3.determinant ⟨first.r, first.s, first.t⟩ ⟨middle.r, middle.s, middle.t⟩
      ⟨last.r, last.s, last.t⟩ = _
    unfold Vector3.determinant
    dsimp only
    ring1
  · change Vector3.determinant ⟨first.s, first.t, first.r⟩ ⟨middle.s, middle.t, middle.r⟩
      ⟨last.s, last.t, last.r⟩ = _
    unfold Vector3.determinant
    dsimp only
    ring1

set_option genInjectivity false in
/-- A transverse chart retains one nonzero original component of its oriented edge displacement. -/
public structure Transverse (edge : Vector3 Rational) where
  /-- The first coordinate in the original cyclic order. -/
  axis : Fin 3
  /-- The original edge has nonzero displacement along that coordinate. -/
  nonzero : (cyclic axis edge).t ≠ 0

namespace Transverse

variable {edge : Vector3 Rational}

/-- Choose the first nonzero original coordinate, or retain the zero edge exception. -/
public def inspect (edge : Vector3 Rational) : Except (PLift (edge = ⟨0, 0, 0⟩)) (Transverse edge) :=
  if first : edge.t = 0 then
    if middle : edge.r = 0 then
      if last : edge.s = 0 then .error ⟨Vector3.ext first middle last⟩
      else .ok ⟨2, last⟩
    else .ok ⟨1, middle⟩
  else .ok ⟨0, first⟩

/-- Project a displacement along the original edge with its orientation preserved.

The second coordinate includes a second signed pivot factor so the
oriented determinant changes by a positive square for either edge orientation.
-/
@[expose] public def project (frame : Transverse edge) (offset : Vector3 Rational) : Pair Rational 1 :=
  let e := cyclic frame.axis edge
  let q := cyclic frame.axis offset
  ⟨e.t * q.r - e.r * q.t, e.t * (e.t * q.s - e.s * q.t)⟩

/-- The projected scalar cross product has the same sign as the original edge determinant. -/
public theorem project_cross (frame : Transverse edge) (left right : Vector3 Rational) :
    (frame.project left).re * (frame.project right).im - (frame.project left).im * (frame.project right).re =
      (cyclic frame.axis edge).t ^ 2 * Vector3.determinant edge left right := by
  rw [← determinant_cyclic frame.axis edge left right]
  unfold project Vector3.determinant
  dsimp only
  ring1

/-- A strictly positively oriented pair in the transverse chart has two nonzero rays. -/
public theorem positive_nonzero {left right : Pair Rational 1}
    (positive : 0 < left.re * right.im - left.im * right.re) : left ≠ 0 ∧ right ≠ 0 := by
  constructor
  · intro zero
    rw [zero] at positive
    change 0 < 0 * right.im - 0 * right.re at positive
    rw [zero_mul, zero_mul, sub_self] at positive
    exact positive.false
  · intro zero
    rw [zero] at positive
    change 0 < left.re * 0 - left.im * 0 at positive
    rw [mul_zero, mul_zero, sub_self] at positive
    exact positive.false

/-- A positive projected sector has positively cyclic normalized directions. -/
public theorem direction_cross_pos {left right : Pair Rational 1}
    (positive : 0 < left.re * right.im - left.im * right.re) :
    0 < Direction.cross (Direction.ofPair left (positive_nonzero positive).1)
      (Direction.ofPair right (positive_nonzero positive).2) := by
  rw [Direction.cross_ofPair]
  have scale := Arithmetic.mul_pos_direct
    (Field.inv_pos_direct (left.l1Norm_pos (positive_nonzero positive).1))
    (Field.inv_pos_direct (right.l1Norm_pos (positive_nonzero positive).2))
  rw [mul_comm right.re left.im]
  exact Arithmetic.mul_pos_direct scale positive

end Transverse

end Purelib.Geometry.Space.Edge
