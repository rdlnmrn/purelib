module

public import Purelib.Data.Vector.Basic
import Mathlib.Tactic.TypeStar

open Purelib

section
@[expose] public section

/-!
# Fraction-free finite matrix inversion

Vectors and matrices are dimension-indexed structural `Vector` data, exposed
through entry lookup, and every sum is a fold over `List.ofFn`.  A scaled
inverse records both multiplication identities.  The block extension below
is division-free: a pivot and a scaled inverse of its Schur complement produce
a scaled inverse of the whole matrix.
-/

namespace Purelib.LinearAlgebra

universe u

/-- A square matrix is a structural vector of structural rows. -/
abbrev Matrix (K : Type*) (n : Nat) := Data.Vector
  (Data.Vector K n) n

namespace Matrix

section
open _root_.Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
/-- Materialize an entry function as structural square-matrix data. -/
def matrixOfFn {K : Type*} {n : Nat}
    (entries : Fin n → Fin n → K) : SquareMatrix K n :=
  Data.Vector.Basic.vectorOfFn fun row => Data.Vector.Basic.vectorOfFn (entries row)

/-- Read a materialized matrix entry as the original entry function. -/
@[simp] theorem matrixOfFn_apply {K : Type*} {n : Nat}
    (entries : Fin n → Fin n → K) (row column : Fin n) :
    SquareMatrix.matrixOfFn entries row column = entries row column := by
  rw [SquareMatrix.matrixOfFn, Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply]

end

open _root_.Purelib.LinearAlgebra renaming Matrix -> SquareMatrix in
/-- Materialize a finite square entry function when coerced to structural matrix data. -/
instance matrixOfFnCoe {K : Type*} {n : Nat} :
    Coe (Fin n → Fin n → K) (SquareMatrix K n) where
  coe := SquareMatrix.matrixOfFn

open _root_.Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
/-- Entrywise equality proves structural equality of a finite matrix. -/
theorem matrix_ext {n : Nat} {left right : SquareMatrix K
  n}
    (equal : ∀ row column, left row column = right row column) :
    left = right := by
  apply Data.Vector.Basic.vector_ext
  intro row
  apply Data.Vector.Basic.vector_ext
  exact equal row

/-- Equal structural matrices have equal entries at the supplied bounded coordinates. -/
theorem matrix_eq_at {n : Nat} {left right : SquareMatrix
  K n}
    (equal : left = right) (row column : Fin n) :
    left row column = right row column :=
  congrArg (fun matrix : SquareMatrix K n => matrix row column) equal

end Matrix

end Purelib.LinearAlgebra

end

public section

namespace Purelib.LinearAlgebra.Matrix

open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix

/-- Add two original structural square matrices component by component. -/
def add {K : Type*} [Add K] {n : Nat} (first second : SquareMatrix K n) : SquareMatrix K n :=
  matrixOfFn fun row column => first row column + second row column

/-- Each entry of the retained matrix sum is the sum of its original entries. -/
theorem add_apply {K : Type*} [Add K] {n : Nat} (first second : SquareMatrix K n) (row column : Fin n) :
    add first second row column = first row column + second row column := matrixOfFn_apply _ _ _

end Purelib.LinearAlgebra.Matrix

end

section
@[expose] public section

namespace Purelib.LinearAlgebra.Matrix

variable {n : Nat}

open _root_.Purelib.LinearAlgebra renaming Matrix -> SquareMatrix in
/-- A square structural matrix with integer entries and the supplied dimension. -/
abbrev IntegralMatrix (n : Nat) := SquareMatrix Int n

end Purelib.LinearAlgebra.Matrix

end

section
@[expose] public section

namespace Purelib.LinearAlgebra.Matrix.Bivariate
open _root_.Purelib.LinearAlgebra renaming Matrix -> SquareMatrix in
/-- A square structural matrix over the supplied coefficient type. -/
abbrev Square (K : Type*) (n : Nat) :=
  SquareMatrix K n

end Purelib.LinearAlgebra.Matrix.Bivariate

end

section
@[expose] public section

namespace Purelib.LinearAlgebra.Matrix.Basic

open _root_.Purelib.LinearAlgebra renaming Matrix -> SquareMatrix in
/-- A two-by-two structural matrix with integer entries. -/
abbrev IntegralMatrix := SquareMatrix Int
  2
end Purelib.LinearAlgebra.Matrix.Basic
end

section
@[expose] public section

namespace Purelib.Curves.Hyperelliptic.Integration.LegendreFractionalWords

namespace FoldPreparations
end FoldPreparations
end Purelib.Curves.Hyperelliptic.Integration.LegendreFractionalWords

end

section
@[expose] public section

namespace Purelib.Curves.Hyperelliptic.Integration.LegendreDenominatorAcquisition

end Purelib.Curves.Hyperelliptic.Integration.LegendreDenominatorAcquisition

end

section
@[expose] public section

namespace Purelib.Curves.Hyperelliptic.Integration.LegendreFractionalAction

end Purelib.Curves.Hyperelliptic.Integration.LegendreFractionalAction

end

section
@[expose] public section

namespace Purelib.Curves.Hyperelliptic.Integration.LegendreGaussManin

end Purelib.Curves.Hyperelliptic.Integration.LegendreGaussManin

end
