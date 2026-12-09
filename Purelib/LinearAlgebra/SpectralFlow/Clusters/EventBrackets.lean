module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Piece
public import Purelib.Polynomial.Dense.Gaussian.Conjugation.NormPolynomial
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Subdivision
public import Purelib.RootIsolation.Sturm.Count.Basic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Data.Gaussian.Norm.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite Sturm brackets for the real zero events of an original matrix piece. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_zero)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.Polynomial.Dense
open Gaussian.Conjugation
open Rational.CauchyIndex.EventPartition (Subdivision)
open Purelib.RootIsolation.Sturm.Count.Basic (cellCount2)

/-- The real polynomial retaining exactly the determinant's real zero set. -/
@[expose] def realEventPolynomial {n : Nat} (piece : RawPiece n) : Rational.Basic.CoordinatePolynomial :=
  rationalNormPolynomial piece.determinant

/-- The real event polynomial reads the exact determinant quadrance on the real axis. -/
theorem realEventPolynomial_eval {n : Nat} (piece : RawPiece n) (value : Rational) :
    (realEventPolynomial piece).eval value = normSq (scalarDeterminant n (piece.eval value)) := by
  rw [realEventPolynomial, eval_rationalNormPolynomial, piece.eval_determinant]

/-- A rational event parameter is singular for the original matrix exactly when it is a real root. -/
theorem realEventPolynomial_zero {n : Nat} (piece : RawPiece n) (value : Rational) :
    (realEventPolynomial piece).eval value = 0 ↔ scalarDeterminant n (piece.eval value) = 0 := by
  rw [realEventPolynomial_eval]
  exact normSq_eq_zero

set_option genInjectivity false in
/-- An original Sturm partition leaf and its actual endpoint or interior event reading. -/
inductive EventBracket {n : Nat} (piece : RawPiece n) (cell : Interval.Proper.Cell) where
  /-- The original matrix is singular at the lower endpoint. -/
  | lowerEvent (singular : scalarDeterminant n (piece.eval cell.interval.lower) = 0)
  /-- The original matrix is singular at the upper endpoint. -/
  | upperEvent (singular : scalarDeterminant n (piece.eval cell.interval.upper) = 0)
  /-- The cleared endpoints and doubled reduced Sturm count certify an empty interior. -/
  | empty (lower : (realEventPolynomial piece).eval cell.interval.lower ≠ 0)
      (upper : (realEventPolynomial piece).eval cell.interval.upper ≠ 0)
      (count : cellCount2 (realEventPolynomial piece) cell = 0)
  /-- The cleared endpoints and doubled reduced Sturm count certify a single interior event. -/
  | single (lower : (realEventPolynomial piece).eval cell.interval.lower ≠ 0)
      (upper : (realEventPolynomial piece).eval cell.interval.upper ≠ 0)
      (count : cellCount2 (realEventPolynomial piece) cell = 2)
  /-- The actual Sturm count requires further subdivision, while both endpoints stay nonsingular. -/
  | unresolved (lower : (realEventPolynomial piece).eval cell.interval.lower ≠ 0)
      (upper : (realEventPolynomial piece).eval cell.interval.upper ≠ 0)
      (doubled : Int) (value : doubled = cellCount2 (realEventPolynomial piece) cell)
      (nonzero : doubled ≠ 0) (nonsingle : doubled ≠ 2)

constructive_injectivity EventBracket

/-- Read the exact endpoint and Sturm result on one original cell. -/
@[expose] def EventBracket.inspect {n : Nat} (piece : RawPiece n) (cell : Interval.Proper.Cell)
    (polynomial : Rational.Basic.CoordinatePolynomial) (same : polynomial = realEventPolynomial piece) :
    EventBracket piece cell := by
  if lower : polynomial.eval cell.interval.lower = 0 then
    exact .lowerEvent ((realEventPolynomial_zero piece _).mp (same ▸ lower))
  else if upper : polynomial.eval cell.interval.upper = 0 then
    exact .upperEvent ((realEventPolynomial_zero piece _).mp (same ▸ upper))
  else
    let doubled := cellCount2 polynomial cell
    have sameCount : doubled = cellCount2 (realEventPolynomial piece) cell :=
      congrArg (fun actual => cellCount2 actual cell) same
    if none : doubled = 0 then
      exact .empty (same ▸ lower) (same ▸ upper) (sameCount.symm.trans none)
    else if one : doubled = 2 then
      exact .single (same ▸ lower) (same ▸ upper) (sameCount.symm.trans one)
    else exact .unresolved (same ▸ lower) (same ▸ upper) doubled sameCount none one

set_option genInjectivity false in
/-- The finite event subdivision of the exact determinant on its requested interval. -/
inductive EventBrackets {n : Nat} (piece : RawPiece n) (cell : Interval.Proper.Cell) (depth : Nat) where
  /-- The determinant vanishes at every real parameter. -/
  | identicallySingular (zero : (realEventPolynomial piece).isZero = true)
  /-- The actual safe cuts and the signed Sturm readings on their original leaves. -/
  | subdivided (nonzero : (realEventPolynomial piece).isZero = false)
      (tree : Subdivision (Derivative.derivative (realEventPolynomial piece)) (realEventPolynomial piece))
      (tree_eq : tree = Subdivision.build _ _ nonzero depth cell)
      (leaves : List ((leaf : Interval.Proper.Cell) × EventBracket piece leaf))
      (leaves_eq : leaves = tree.leaves.map fun leaf =>
        ⟨leaf, EventBracket.inspect piece leaf (realEventPolynomial piece) rfl⟩)

constructive_injectivity EventBrackets

/-- Compute safe cuts at a given finite depth and classify each of the resulting real-axis brackets. -/
@[expose] def EventBrackets.prepare {n : Nat} (piece : RawPiece n) (cell : Interval.Proper.Cell)
    (depth : Nat) : EventBrackets piece cell depth := by
  let polynomial := realEventPolynomial piece
  cases zero : polynomial.isZero with
  | true => exact .identicallySingular zero
  | false =>
    let tree := Subdivision.build (Derivative.derivative polynomial) polynomial zero depth cell
    let leaves : List ((leaf : Interval.Proper.Cell) × EventBracket piece leaf) :=
      tree.leaves.map fun leaf => ⟨leaf, EventBracket.inspect piece leaf polynomial rfl⟩
    exact .subdivided zero tree rfl leaves rfl

end Purelib.LinearAlgebra.SpectralFlow.Clusters

end
