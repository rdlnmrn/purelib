module

public import Purelib.LinearAlgebra.Coordinates3.Vector
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # The original sparse unit-sphere level equation -/

namespace Purelib.Geometry.Space.Sphere

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

/-- Read the ambient sphere coordinates in the polynomial's variable order. -/
@[expose] public def environment (point : Vector3 Rational) : Fin 3 → Rational :=
  Fin.cases point.t (Fin.cases point.r (Fin.cases point.s Fin.elim0))

/-- The unit sphere polynomial in the three original ambient coordinates. -/
@[expose] public def equation : Sparse Rational 3 :=
  let x : Sparse Rational 3 := Sparse.atom 0
  let y : Sparse Rational 3 := Sparse.atom 1
  let z : Sparse Rational 3 := Sparse.atom 2
  ((x.mul x).add ((y.mul y).add (z.mul z))).sub (Sparse.constant 1)

/-- The original sparse program reads the ambient quadrance minus one. -/
public theorem equation_eval (point : Fin 3 → Rational) :
    equation.eval point = (⟨point 0, point 1, point 2⟩ : Vector3 Rational).quadrance - 1 := by
  unfold equation
  simp only [Sparse.eval_sub, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_atom, Sparse.eval_constant,
    Vector3.quadrance, Vector3.dot]
  ring1

/-- A binding zeros the original polynomial exactly when its ambient point has unit quadrance. -/
public theorem equation_zero_iff (point : Fin 3 → Rational) :
    equation.eval point = 0 ↔ (⟨point 0, point 1, point 2⟩ : Vector3 Rational).quadrance = 1 := by
  rw [equation_eval]
  let quadrance := (⟨point 0, point 1, point 2⟩ : Vector3 Rational).quadrance
  change quadrance - 1 = 0 ↔ quadrance = 1
  constructor
  · intro zero
    calc
      quadrance = (quadrance - 1) + 1 := by ring1
      _ = 1 := by rw [zero, Purelib.Data.Rat.Fraction.Field.zero_add]
  · intro unit
    rewrite [unit]
    decide +kernel

/-- The displayed ambient vector lies on the checked unit level exactly at unit quadrance. -/
public theorem equation_zero_iff_unit (point : Vector3 Rational) :
    equation.eval (environment point) = 0 ↔ point.quadrance = 1 := by
  cases point
  exact equation_zero_iff _

end Purelib.Geometry.Space.Sphere
