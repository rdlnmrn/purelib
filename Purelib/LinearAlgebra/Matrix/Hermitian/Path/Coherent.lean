module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Piece
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner

/-! Coherent readings of the original polynomial matrix entries. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Path

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

/-- Evaluate one original entry at the supplied coherent parameter. -/
@[expose] def RawPiece.coherentEntry {n : Nat} (piece : RawPiece n) (parameter : CoherentNamed)
    (row column : Fin n) : CoherentNamed :=
  Horner.polynomialEval (piece.entries row column) parameter

/-- At an exact rational parameter the coherent entry agrees with the original matrix evaluation. -/
def RawPiece.coherentEntry_exact {n : Nat} (piece : RawPiece n) (t : Rational) (row column : Fin n) :
    Equivalence.NamedEquivalent
      (piece.coherentEntry (CoherentNamed.Coherence.exact ⟨t, 0⟩) row column).name
      (Name.Basic.Named.exact (piece.eval t row column)) := by
  simpa only [RawPiece.coherentEntry, RawPiece.eval, PolynomialMatrix.Evaluation.evalMatrix_apply] using
    Horner.polynomialEval_exact (piece.entries row column) ⟨t, 0⟩

/-- Equivalent parameter channels give equivalent readings of the same original entry. -/
def RawPiece.coherentEntry_respects {n : Nat} (piece : RawPiece n) (left right : CoherentNamed)
    (equivalent : Equivalence.NamedEquivalent left.name right.name) (row column : Fin n) :
    Equivalence.NamedEquivalent (piece.coherentEntry left row column).name
      (piece.coherentEntry right row column).name :=
  Horner.horner_respects left right (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
    equivalent (Equivalence.NamedEquivalent.refl _) (piece.entries row column).coeffs

end Purelib.LinearAlgebra.Matrix.Hermitian.Path
