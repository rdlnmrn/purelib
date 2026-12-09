module

public import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm
public import Purelib.LinearAlgebra.Matrix.Rectangular
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Comparison
import Purelib.Algebra.FiniteSum.Gaussian

/-! Pullbacks of finite Hermitian forms along Gaussian rectangular maps. -/

public section

namespace Purelib.LinearAlgebra.Matrix

open Purelib.Data
open Gaussian.Basic (Canonical conj)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Gaussian (conj_sumFin)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Hermitian
open Vector.Dot (dot)

namespace Rectangular

/-- Conjugate transpose of a Gaussian matrix of arbitrary finite dimensions. -/
@[expose] def adjoint {m n : Nat} (A : Rectangular Canonical m n) : Rectangular Canonical n m :=
  ofFn fun i j => conj (A j i)

/-- The adjoint reads each complex conjugate at the exchanged indices. -/
theorem adjoint_at {m n : Nat} (A : Rectangular Canonical m n) (i : Fin n) (j : Fin m) :
    adjoint A i j = conj (A j i) := ofFn_apply _ _ _

/-- The rectangular and square adjoints agree when the dimensions coincide. -/
theorem adjoint_square {n : Nat} (A : SquareMatrix Canonical n) : Rectangular.adjoint A = Hermitian.adjoint A := by
  apply ext
  intro i j
  rw [adjoint_at, Hermitian.adjoint_apply]

/-- Taking two adjoints recovers the original rectangle. -/
theorem adjoint_adjoint {m n : Nat} (A : Rectangular Canonical m n) : adjoint (adjoint A) = A := by
  apply ext
  intro i j
  rw [adjoint_at, adjoint_at, Gaussian.Basic.conj_conj]

/-- The adjoint reverses a rectangular composition. -/
theorem adjoint_mul {m k n : Nat} (A : Rectangular Canonical m k) (B : Rectangular Canonical k n) :
    adjoint (mul A B) = mul (adjoint B) (adjoint A) := by
  apply ext
  intro i j
  rw [adjoint_at, mul_at, conj_sumFin, mul_at]
  apply sumFin_congr
  intro l
  rw [adjoint_at, adjoint_at, Gaussian.Basic.conj_mul, mul_comm]

/-- Moving a rectangular map from the first slot of the standard pairing to the second takes its adjoint. -/
theorem inner_apply {m n : Nat} (T : Rectangular Canonical m n) (x : Data.Vector Canonical n)
    (y : Data.Vector Canonical m) :
    dot (conjugateVector (apply T x)) y = dot (conjugateVector x) (apply (adjoint T) y) := by
  unfold dot
  calc
    _ = sumFin (fun i => sumFin (fun j => conj (x j) * (conj (T i j) * y i))) := by
      apply sumFin_congr
      intro i
      rw [conjugateVector_apply, apply_at, conj_sumFin, ← sumFin_mul_right]
      apply sumFin_congr
      intro j
      rw [Gaussian.Basic.conj_mul, mul_comm (conj (T i j)), _root_.mul_assoc]
    _ = _ := by
      rw [sumFin_swap]
      apply sumFin_congr
      intro j
      rw [conjugateVector_apply, apply_at, ← sumFin_mul_left]
      apply sumFin_congr
      intro i
      rw [adjoint_at]

end Rectangular

namespace Hermitian

/-- The pullback `T* A T` of a square form along a rectangular coordinate map. -/
@[expose] def pullback {m n : Nat} (A : SquareMatrix Canonical n) (T : Rectangular Canonical n m) :
    SquareMatrix Canonical m := Rectangular.mul (Rectangular.adjoint T) (Rectangular.mul A T)

/-- Evaluating a pulled-back form is evaluation at the image of the original vector. -/
theorem quadraticForm_pullback {m n : Nat} (A : SquareMatrix Canonical n) (T : Rectangular Canonical n m)
    (x : Data.Vector Canonical m) : quadraticForm (pullback A T) x = quadraticForm A (Rectangular.apply T x) := by
  unfold pullback quadraticForm
  rw [matrixVector_eq_rectangular, Rectangular.apply_mul, Rectangular.apply_mul, ← Rectangular.inner_apply,
    matrixVector_eq_rectangular]

/-- Pullback along any rectangular map preserves Hermitian symmetry. -/
theorem pullback_hermitian {m n : Nat} {A : SquareMatrix Canonical n} (herm : IsHermitian A)
    (T : Rectangular Canonical n m) : IsHermitian (pullback A T) := by
  apply (isHermitian_iff_adjoint _).2
  rw [← Rectangular.adjoint_square, pullback, Rectangular.adjoint_mul, Rectangular.adjoint_mul,
    Rectangular.adjoint_adjoint, Rectangular.adjoint_square A, (isHermitian_iff_adjoint A).1 herm,
    Rectangular.mul_assoc]

end Hermitian
end Purelib.LinearAlgebra.Matrix
