module

public import Purelib.LinearAlgebra.Symplectic.Lagrangian
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Chain
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! The Lagrangian graph of a piecewise polynomial Hermitian matrix path. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (identity matrixVector matrixVector_apply)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.Symplectic

/-- Lift one certified Hermitian `RawPiece n` to a `LagrangianPiece n` via the graph `(H(t), I_n)`. -/
@[expose] def ofHermitianPiece {n : Nat} (piece : RawPiece n)
    (hOrd : piece.start < piece.stop) (hHerm : CoefficientHermitian piece) : LagrangianPiece n where
  start := piece.start
  stop := piece.stop
  ordered := hOrd
  xEntries := piece.entries
  yEntries := constPolyMatrix identity
  isotropic := fun t => by
    rw [eval_constPolyMatrix]
    exact isIsotropic_ofHermitian (piece.eval_hermitian hHerm t)
  gap := 1
  gap_pos := by decide
  gap_lower := fun t _ v => by
    rw [eval_constPolyMatrix, one_mul]
    have hId : matrixVector (identity : SquareMatrix Canonical n) v = v := by
      apply Data.Vector.Basic.vector_ext; intro r
      rw [matrixVector_apply]
      have eq1 : sumFin (fun k => identity r k * v k) = sumFin (fun k => if k = r then v r else 0) := by
        apply sumFin_congr; intro k; unfold identity; rw [matrixOfFn_apply]
        by_cases h : k = r
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
      rw [eq1, sumFin_ite_eq]
    rw [hId]
    have h := add_le_add_direct
      (Norm.vector_nonnegative (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ piece.entries) v))
      (Basic.le_refl (Norm.vector v))
    rwa [zero_add] at h

/-- Head piece of the lifted Hermitian graph `LagrangianPath`. -/
@[expose] def ofHermitianHead {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) : LagrangianPiece n :=
  match chain with
  | .single hOrd hHerm => ofHermitianPiece piece hOrd hHerm
  | .cons hOrd hHerm _ _ _ => ofHermitianPiece piece hOrd hHerm

/-- Trailing pieces of the lifted Hermitian graph `LagrangianPath`. -/
@[expose] def ofHermitianTail {n : Nat} : {pieces : List (RawPiece n)} →
    Chain pieces → List (LagrangianPiece n)
  | _, .single _ _ => []
  | _, .cons _ _ _ _ rest => ofHermitianHead rest :: ofHermitianTail rest

/-- Lift any validated Hermitian `Chain (piece :: tail)` to a `LagrangianPath` via `(H(t), I_n)`. -/
@[expose] def ofHermitianChain {n : Nat} : {piece : RawPiece n} → {tail : List (RawPiece n)} →
    (chain : Chain (piece :: tail)) → LagrangianPath (ofHermitianHead chain :: ofHermitianTail chain)
  | piece, [], .single hOrd hHerm => .single (ofHermitianPiece piece hOrd hHerm)
  | piece, next :: rest, .cons hOrd hHerm hB hE tailChain =>
      .cons (ofHermitianPiece piece hOrd hHerm) (ofHermitianHead tailChain)
        (by cases tailChain <;> exact hB)
        (by
          cases tailChain with
          | single _ _ =>
              apply SquareMatrix.matrix_ext; intro r c; exact hE r c
          | cons _ _ _ _ _ =>
              apply SquareMatrix.matrix_ext; intro r c; exact hE r c)
        (by
          cases tailChain <;>
            exact (eval_constPolyMatrix identity _).trans (eval_constPolyMatrix identity _).symm)
        (ofHermitianChain tailChain)

/-- Last piece of `ofHermitianChain chain` has `xEntries = chain.lastPiece.entries` and
`yEntries = constPolyMatrix identity`. -/
theorem ofHermitianChain_lastPiece {n : Nat} : {piece : RawPiece n} → {tail : List (RawPiece n)} →
    (chain : Chain (piece :: tail)) →
    (ofHermitianChain chain).lastPiece.stop = chain.lastPiece.stop ∧
    (ofHermitianChain chain).lastPiece.xEntries = chain.lastPiece.entries ∧
    (ofHermitianChain chain).lastPiece.yEntries = constPolyMatrix identity
  | _, [], .single _ _ => ⟨rfl, rfl, rfl⟩
  | _, _ :: _, .cons _ _ _ _ rest => ofHermitianChain_lastPiece rest

/-- `ofHermitianChain` start `X` equals `piece.eval piece.start`. -/
theorem ofHermitianChain_startX {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) :
    (ofHermitianChain chain).startX = piece.eval piece.start := by
  cases chain <;> rfl

/-- `ofHermitianChain` stop `X` equals `chain.lastPiece.eval chain.lastPiece.stop`. -/
theorem ofHermitianChain_stopX {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) :
    (ofHermitianChain chain).stopX = chain.lastPiece.eval chain.lastPiece.stop := by
  have ⟨hStop, hX, _⟩ := ofHermitianChain_lastPiece chain
  unfold LagrangianPath.stopX LagrangianPiece.evalX
  rw [hStop, hX]
  rfl

end Purelib.LinearAlgebra.SpectralFlow.Maslov
