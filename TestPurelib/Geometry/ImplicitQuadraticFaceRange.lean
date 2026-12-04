module

import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange.SparseQuadratic
meta import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange.SparseQuadratic
meta import Purelib.Polynomial.Multivariate.Sparse
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field

/-! # Original sparse quadratics, affine terms, and retained higher degree -/

namespace TestPurelib.Geometry.ImplicitQuadraticFaceRange

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Implicit (FaceValueRange)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Multivariate.Sparse.Quadratic

/-- The first original sparse coordinate. -/
private def x : Sparse Rational 3 := Sparse.atom 0

/-- The second original sparse coordinate. -/
private def y : Sparse Rational 3 := Sparse.atom 1

/-- An original cross term and constant with strict positive face bounds. -/
private def cross : Sparse Rational 3 := (x.mul y).add (Sparse.constant (1 / 4))

/-- An original affine equation with two nonzero linear coefficients. -/
private def affine : Sparse Rational 3 :=
  (((Sparse.constant 2).mul x).sub y).add (Sparse.constant 3)

/-- The retained cubic monomial of the rejection test. -/
private def cubic : Sparse Rational 3 := (x.mul x).mul y

/-- Two distinct original rational coordinate readings. -/
private def coordinate (axis : Fin 3) (index : Fin 3) : Rational := if axis = index then 1 else 0

/-- Both slots read original corners of a fixed unit-box tetrahedron. -/
private def unit : Box := ⟨fun _ => ⟨0, 1, by decide +kernel⟩⟩

/-- The cross contribution gives the symmetric mixed coefficient and a positive whole tetrahedron interval. -/
private def crossAccepted : Bool :=
  match Sparse.Quadratic.inspect cross with
  | .higherDegree _ => false
  | .accepted saved =>
    let range := FaceValueRange.ofSparseQuadratic saved (box := unit) (index := 1) (labels := fun _ => true)
      true ⟨0, rfl⟩
    decide (saved.coefficient (coordinate 0) (coordinate 1) = 3 / 4 ∧
      saved.coefficient (coordinate 1) (coordinate 0) = 3 / 4 ∧
      range.range.lower = 1 / 4 ∧ range.range.upper = 5 / 4)

/-- The affine part is elevated to degree two on the same original coordinate readings. -/
private def affineAccepted (input : Sparse Rational 3) : Bool :=
  match Sparse.Quadratic.inspect input with
  | .higherDegree _ => false
  | .accepted saved =>
    decide (saved.coefficient (coordinate 0) (coordinate 1) = 7 / 2 ∧
      saved.coefficient (coordinate 0) (coordinate 0) = 5)

/-- A genuine retained degree-three term is reported as the obstruction. -/
private def cubicRejected : Bool :=
  match Sparse.Quadratic.inspect cubic with
  | .accepted _ => false
  | .higherDegree _ => decide (cubic.totalDegree = 3)

#guard crossAccepted
#guard affineAccepted affine
#guard affineAccepted ((cubic.add affine).sub cubic)
#guard cubicRejected

end TestPurelib.Geometry.ImplicitQuadraticFaceRange
