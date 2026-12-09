module

public import Purelib.LinearAlgebra.Matrix.Rectangular
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Ring.Multiplication

/-! Additive operations on finite rectangular matrices and their vector actions. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Rectangular

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_add sumFin_neg)

variable {K : Type*} [CommRing K] {m n : Nat}

/-- Entrywise sum of two rectangles with the same original rows and columns. -/
@[expose] def add (A B : Rectangular K m n) : Rectangular K m n := ofFn fun i j => A i j + B i j

/-- Entrywise additive inverse of a rectangle. -/
@[expose] def neg (A : Rectangular K m n) : Rectangular K m n := ofFn fun i j => -A i j

/-- Applying the sum of two matrices adds their actions on the original vector. -/
theorem add_apply (A B : Rectangular K m n) (v : Vec K n) :
    (add A B).apply v = vectorOfFn (fun i => A.apply v i + B.apply v i) := by
  apply vector_ext
  intro i
  rw [vectorOfFn_apply, apply_at, apply_at, apply_at, ← sumFin_add]
  apply sumFin_congr
  intro j
  rw [add, ofFn_apply, add_mul]

/-- Applying the additive inverse of a matrix negates its original action. -/
theorem neg_apply (A : Rectangular K m n) (v : Vec K n) :
    (neg A).apply v = vectorOfFn (fun i => -A.apply v i) := by
  apply vector_ext
  intro i
  rw [vectorOfFn_apply, apply_at, apply_at, ← sumFin_neg]
  apply sumFin_congr
  intro j
  rw [neg, ofFn_apply, Purelib.Algebra.Ring.Multiplication.neg_mul]

/-- A rectangular action preserves coordinatewise vector negation. -/
theorem apply_neg (A : Rectangular K m n) (v : Vec K n) :
    A.apply (vectorOfFn fun j => -v j) = vectorOfFn (fun i => -A.apply v i) := by
  apply vector_ext
  intro i
  rw [vectorOfFn_apply, apply_at, apply_at, ← sumFin_neg]
  apply sumFin_congr
  intro j
  rw [vectorOfFn_apply, mul_neg]

end Purelib.LinearAlgebra.Matrix.Rectangular
