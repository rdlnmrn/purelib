module

public import Purelib.LinearAlgebra.SpectralFlow.Scalar
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventBrackets.Ordered
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Piece
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Negative
import Purelib.Polynomial.Dense.Rational.Nonzero.Search.Interval
import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.LinearAlgebra.Matrix.Determinant.Laplace
import Purelib.Tactic.QuotientFreeOmega

/-! Exact scalar polynomial inventories for original one-dimensional Hermitian pieces. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Scalar

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant scalarDeterminant_one)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Roots
open Purelib.RootIsolation.Sturm.Count.Basic (sturmRootCount2)
open Purelib.Data.Rat.Sign.Basic (sign sign_of_pos sign_of_neg)
open Clusters

/-- The signed scalar polynomial is the real coefficient table of the original single entry. -/
def polynomial (piece : RawPiece 1) : CoordinatePolynomial := Gaussian.Components.realPart (piece.entries 0 0)

/-- Evaluation of the rational table reads the original scalar entry. -/
theorem polynomial_eval (piece : RawPiece 1) (x : Rational) :
    (polynomial piece).eval x = (piece.eval x 0 0).re := by
  rw [polynomial, Gaussian.Components.eval_realPart, RawPiece.eval,
    Purelib.LinearAlgebra.PolynomialMatrix.Evaluation.evalMatrix_apply]
  rfl

/-- The identity basis is a diagonalizing basis in dimension one. -/
private def scalarDiagonal (piece : RawPiece 1) (h : CoefficientHermitian piece) (x : Rational) :
    Diagonalization (piece.eval x) :=
  Diagonalization.ofDiagonal (piece.prepareAt h x).diagonalization.history
    (fun i j ne => (ne (Fin.ext (by omega0))).elim)

/-- At every parameter the scalar sign reads the computed Hermitian negative inertia. -/
theorem negative_eq (piece : RawPiece 1) (h : CoefficientHermitian piece) (x : Rational) :
    ((piece.prepareAt h x).diagonalization.signCounts.negative : Int) =
      FactorAt.negativeInertia (sign ((polynomial piece).eval x)) := by
  let d := scalarDiagonal piece h x
  have same := Diagonalization.negativeCount_eq (piece.eval_hermitian h x) (piece.prepareAt h x).diagonalization d
  rw [same, polynomial_eval]
  let v := (piece.eval x 0 0).re
  change ((if v < 0 then ⟨0, 1, 0⟩ else if 0 < v then ⟨1, 0, 0⟩ else ⟨0, 0, 1⟩ : SignCounts).negative : Int) =
    FactorAt.negativeInertia (sign v)
  rcases lt_trichotomy v 0 with neg | zero | pos
  · rw [ite_eq_left neg, sign_of_neg neg]; rfl
  · rw [zero]; rfl
  · rw [ite_eq_right (not_lt_of_ge pos.le), ite_eq_left pos, sign_of_pos pos]; rfl

/-- A rational root of the signed scalar polynomial is precisely a singular parameter of the original piece. -/
theorem polynomial_zero (piece : RawPiece 1) (h : CoefficientHermitian piece) (x : Rational) :
    (polynomial piece).eval x = 0 ↔ scalarDeterminant 1 (piece.eval x) = 0 := by
  rw [polynomial_eval, scalarDeterminant_one]
  exact ⟨fun re => Purelib.Data.Gaussian.Basic.ext re
    ((scalarDiagonal piece h x).diagonal_entry_im_zero (piece.eval_hermitian h x) 0),
    fun eq => congrArg Canonical.re eq⟩

/-- At any sufficient mesh depth the actual closed-interval coordinates, decorated with their
original signed factors, agree in order and value with the coefficient inventory. -/
theorem mesh_factors_eq (piece : RawPiece 1) (h : CoefficientHermitian piece)
    (cell : Rat.Interval.Proper.Cell) (nz : (polynomial piece).isZero = false) {d : Nat}
    (later : EventBrackets.rationalSeparationDepth piece cell ≤ d) :
    let attach := List.map fun r => (⟨r, factorAt (polynomial piece) nz r⟩ : Event (polynomial piece))
    (EventBrackets.rootCoordinates (EventBrackets.prepare piece cell d)).map attach =
      some (attach (Rational.RootCandidates.ordered (polynomial piece) cell.interval)) := by
  intro attach
  have roots (r : Rational) := (realEventPolynomial_zero piece r).trans (polynomial_zero piece h r).symm
  let p := polynomial piece
  have sample := Rational.Nonzero.Search.Interval.interiorSearchValue_spec p p.natDegree cell.proper nz le_rfl
  have norm := Basic.DensePolynomial.isZero_false_of_eval_ne (fun z => sample.1 ((roots _).mp z))
  rw [EventBrackets.rootCoordinates_eq piece cell later, norm]
  apply congrArg (fun xs => some (attach xs))
  apply Rational.RootCandidates.eq_of_ordered_mem (Rational.RootCandidates.ordered_pairwise _ _)
    (Rational.RootCandidates.ordered_pairwise _ _)
  intro x
  exact (Rational.RootCandidates.mem_ordered norm _ x).trans
    ((and_congr_right fun _ => roots x).trans (Rational.RootCandidates.mem_ordered nz _ x).symm)

/-- Compute the certified scalar analysis on the original piece domain. -/
def prepare (piece : RawPiece 1) (ordered : piece.start < piece.stop) :
    Analysis (polynomial piece) ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩ :=
  analyze (polynomial piece) ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩

/-- Constant residual sign on the open interior suffices for the matrix inertia drop with both endpoint
contributions, including algebraic tangencies where the residual Sturm count is nonzero. -/
theorem flow_with_endpoints_eq_of_constant_sign (piece : RawPiece 1) (h : CoefficientHermitian piece)
    (ordered : piece.start < piece.stop) (nz : (polynomial piece).isZero = false) {q : CoordinatePolynomial}
    (removed : Removal (polynomial piece) (Rational.RootCandidates.ordered (polynomial piece)
      ⟨piece.start, piece.stop, ordered.le⟩) q)
    (constant : ∀ x y, piece.start < x → x < piece.stop → piece.start < y → y < piece.stop →
      sign (q.eval x) = sign (q.eval y)) :
    (factorAt _ nz piece.start).initialJump + total (events _ nz ⟨piece.start, piece.stop, ordered.le⟩) +
      (factorAt _ nz piece.stop).terminalJump =
      ((piece.prepareAt h piece.start).diagonalization.signCounts.negative : Int) -
      ((piece.prepareAt h piece.stop).diagonalization.signCounts.negative : Int) := by
  let cell : Rat.Interval.Proper.Cell := ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩
  rw [total_eq_of_constant_sign nz cell removed constant, negative_eq, negative_eq,
    FactorAt.initialJump, FactorAt.terminalJump]
  dsimp only [cell]
  omega0

/-- For regular endpoints, constant open-interior residual sign gives the exact endpoint inertia drop directly. -/
theorem flow_eq_of_constant_sign (piece : RawPiece 1) (h : CoefficientHermitian piece)
    (ordered : piece.start < piece.stop)
    (lo : (polynomial piece).eval piece.start ≠ 0) (hi : (polynomial piece).eval piece.stop ≠ 0)
    {q : CoordinatePolynomial}
    (removed : Removal (polynomial piece) (Rational.RootCandidates.ordered (polynomial piece)
      ⟨piece.start, piece.stop, ordered.le⟩) q)
    (constant : ∀ x y, piece.start < x → x < piece.stop → piece.start < y → y < piece.stop →
      sign (q.eval x) = sign (q.eval y)) :
    let nz := Basic.DensePolynomial.isZero_false_of_eval_ne lo
    total (events (polynomial piece) nz ⟨piece.start, piece.stop, ordered.le⟩) =
      ((piece.prepareAt h piece.start).diagonalization.signCounts.negative : Int) -
      ((piece.prepareAt h piece.stop).diagonalization.signCounts.negative : Int) := by
  intro nz
  have result := flow_with_endpoints_eq_of_constant_sign piece h ordered nz removed constant
  rw [((factorAt _ nz _).endpoint_jumps_of_regular lo).1,
    ((factorAt _ nz _).endpoint_jumps_of_regular hi).2, Int.zero_add, Int.add_zero] at result
  exact result

/-- With a complete interior inventory, including both one-sided endpoint contributions
gives the computed matrix inertia drop even when either endpoint is singular. -/
theorem flow_with_endpoints_eq (piece : RawPiece 1) (h : CoefficientHermitian piece)
    (ordered : piece.start < piece.stop) (nz : (polynomial piece).isZero = false) {q : CoordinatePolynomial}
    (removed : Removal (polynomial piece) (Rational.RootCandidates.ordered (polynomial piece)
      ⟨piece.start, piece.stop, ordered.le⟩) q) (clear : sturmRootCount2 q piece.start piece.stop = 0) :
    (factorAt _ nz piece.start).initialJump + total (events _ nz ⟨piece.start, piece.stop, ordered.le⟩) +
      (factorAt _ nz piece.stop).terminalJump =
      ((piece.prepareAt h piece.start).diagonalization.signCounts.negative : Int) -
      ((piece.prepareAt h piece.stop).diagonalization.signCounts.negative : Int) :=
  flow_with_endpoints_eq_of_constant_sign piece h ordered nz removed
    (residual_sign_constant_of_sturm_zero nz ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩ removed clear)

/-- For regular endpoints and an empty residual count, the computed event sum is the original endpoint inertia drop. -/
theorem flow_eq (piece : RawPiece 1) (h : CoefficientHermitian piece) (ordered : piece.start < piece.stop)
    (lo : (polynomial piece).eval piece.start ≠ 0) (hi : (polynomial piece).eval piece.stop ≠ 0)
    {q : CoordinatePolynomial}
    (removed : Removal (polynomial piece) (Rational.RootCandidates.ordered (polynomial piece)
      ⟨piece.start, piece.stop, ordered.le⟩) q) (clear : sturmRootCount2 q piece.start piece.stop = 0) :
    let nz := Basic.DensePolynomial.isZero_false_of_eval_ne lo
    total (events (polynomial piece) nz ⟨piece.start, piece.stop, ordered.le⟩) =
      ((piece.prepareAt h piece.start).diagonalization.signCounts.negative : Int) -
      ((piece.prepareAt h piece.stop).diagonalization.signCounts.negative : Int) :=
  flow_eq_of_constant_sign piece h ordered lo hi removed
    (residual_sign_constant_of_sturm_zero (Basic.DensePolynomial.isZero_false_of_eval_ne lo)
      ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩ removed clear)

end Purelib.LinearAlgebra.SpectralFlow.Scalar

end
