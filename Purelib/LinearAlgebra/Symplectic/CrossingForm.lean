module

public import Purelib.LinearAlgebra.Symplectic.Lagrangian
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Chain
public import Purelib.LinearAlgebra.PolynomialMatrix.AdjointProduct
import Purelib.Polynomial.Dense.Derivative
public import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Determinant
public import Purelib.RootIsolation.Sturm.Count.Basic
public import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.GapConstancy
import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Coefficients
import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Variation
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Tactic.Ring

/-! The polynomial Hermitian crossing form of a Lagrangian frame path. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical conj)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_zero sumFin_succ
  sumFin_mul_left sumFin_mul_right sumFin_swap)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul matrixVector matrixVector_apply matrixVector_mul
  dot_vectorMatrix_matrixVector)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.Symplectic
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative (derivative eval_derivative_add eval_derivative_mul)
open Purelib.Polynomial.Dense.Gaussian.Conjugate renaming polynomial → conjPoly, eval → conjPoly_eval
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Gaussian
open Purelib.RootIsolation.Sturm.Count
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field

/-- Exact polynomial Hermitian crossing-form piece `Q(t) = Y(t)^* X(t)` for a `LagrangianPiece n`. -/
@[expose] def crossingFormPiece {n : Nat} (p : LagrangianPiece n) : RawPiece n where
  start := p.start
  stop := p.stop
  entries := polyMatMul (polyAdjoint p.yEntries) p.xEntries

/-- Pointwise evaluation of `crossingFormPiece p` at real `t` equals `Y(t)^* X(t)`. -/
theorem crossingFormPiece_eval {n : Nat} (p : LagrangianPiece n) (t : Rational) :
    (crossingFormPiece p).eval t = mul (adjoint (p.evalY t)) (p.evalX t) := by
  unfold crossingFormPiece RawPiece.eval LagrangianPiece.evalX LagrangianPiece.evalY
  rw [eval_polyMatMul, eval_polyAdjoint]

/-- Every `crossingFormPiece p` is coefficientwise Hermitian (`Q(t)^* = Q(t)` from isotropy `X^* Y = Y^* X`). -/
theorem crossingFormPiece_hermitian {n : Nat} (p : LagrangianPiece n) :
    CoefficientHermitian (crossingFormPiece p) := by
  apply RawPiece.coefficientHermitian_of_eval
  intro t
  apply (isHermitian_iff_adjoint _).mpr
  rw [crossingFormPiece_eval, adjoint_mul, adjoint_adjoint]
  exact p.isotropic t

/-- Lift any `LagrangianPath` to its validated polynomial Hermitian crossing-form `Chain`. -/
@[expose] def crossingFormChain {n : Nat} : {pieces : List (LagrangianPiece n)} →
    LagrangianPath pieces → Chain (pieces.map crossingFormPiece)
  | _, .single p => .single p.ordered (crossingFormPiece_hermitian p)
  | _, .cons p next hB hX hY rest =>
      .cons p.ordered (crossingFormPiece_hermitian p) hB
        (fun r c => by
          change ((crossingFormPiece p).eval p.stop) r c = ((crossingFormPiece next).eval next.start) r c
          rw [crossingFormPiece_eval, crossingFormPiece_eval, hX, hY])
        (crossingFormChain rest)

/-- Last piece of `crossingFormChain path` equals `crossingFormPiece path.lastPiece`. -/
theorem crossingFormChain_lastPiece {n : Nat} : {pieces : List (LagrangianPiece n)} →
    (path : LagrangianPath pieces) →
    (crossingFormChain path).lastPiece = crossingFormPiece path.lastPiece
  | _, .single _ => rfl
  | _, .cons _ _ _ _ _ rest => crossingFormChain_lastPiece rest

/-- Local Robbin–Salamon crossing-form derivative identity:
for any `u, v ∈ ker X(t₀)`, the derivative `Q'(t₀)` of `Q(t) = Y(t)^* X(t)` satisfies
`⟨u, Q'(t₀) v⟩ = ⟨Y(t₀) u, X'(t₀) v⟩ = ω((0, Y(t₀) u), (X'(t₀) v, Y'(t₀) v))`. -/
theorem crossingForm_deriv_on_kernel {n : Nat} (p : LagrangianPiece n) (t₀ : Rational)
    (u v : Data.Vector Canonical n)
    (hKerV : ∀ r : Fin n, matrixVector (p.evalX t₀) v r = 0) :
    Vector.Dot.dot (conjugateVector u)
      (matrixVector (Evaluation.evalMatrix ⟨t₀, 0⟩
        (matrixOfFn fun r c => derivative ((crossingFormPiece p).entries r c))) v) =
    Vector.Dot.dot (conjugateVector (matrixVector (p.evalY t₀) u))
      (matrixVector (Evaluation.evalMatrix ⟨t₀, 0⟩
        (matrixOfFn fun r c => derivative (p.xEntries r c))) v) := by
  have hDerivSum : ∀ {k : Nat} (f : Fin k → DensePolynomial Canonical),
      (derivative (Algebra.polySumFin f)).eval ⟨t₀, 0⟩ =
        sumFin (fun i => (derivative (f i)).eval ⟨t₀, 0⟩) := by
    intro k f
    induction k with
    | zero => rfl
    | succ m ih =>
        change (derivative (f 0 + Algebra.polySumFin (fun i => f i.succ))).eval ⟨t₀, 0⟩ = _
        rw [eval_derivative_add, ih, sumFin_succ]
  have hDerivEntry (r c : Fin n) :
      (derivative ((crossingFormPiece p).entries r c)).eval ⟨t₀, 0⟩ =
        sumFin (fun k : Fin n =>
          (derivative (polyAdjoint p.yEntries r k)).eval ⟨t₀, 0⟩ * (p.xEntries k c).eval ⟨t₀, 0⟩ +
          (polyAdjoint p.yEntries r k).eval ⟨t₀, 0⟩ * (derivative (p.xEntries k c)).eval ⟨t₀, 0⟩) := by
    unfold crossingFormPiece polyMatMul
    rw [matrixOfFn_apply, hDerivSum]
    apply sumFin_congr; intro k
    exact eval_derivative_mul _ _ (⟨t₀, 0⟩ : Canonical)
  have hAdjEval (r k : Fin n) : (polyAdjoint p.yEntries r k).eval ⟨t₀, 0⟩ = adjoint (p.evalY t₀) r k := by
    have h := congrArg (fun M : SquareMatrix Canonical n => M r k) (eval_polyAdjoint p.yEntries t₀)
    rw [Evaluation.evalMatrix_apply] at h
    exact h
  have hVecDeriv (r : Fin n) :
      matrixVector (Evaluation.evalMatrix ⟨t₀, 0⟩
        (matrixOfFn fun i j => derivative ((crossingFormPiece p).entries i j))) v r =
      matrixVector (mul (adjoint (p.evalY t₀))
        (Evaluation.evalMatrix ⟨t₀, 0⟩ (matrixOfFn fun i j => derivative (p.xEntries i j)))) v r := by
    rw [matrixVector_apply, matrixVector_apply]
    have hSplit : sumFin (fun c : Fin n =>
        Evaluation.evalMatrix ⟨t₀, 0⟩
          (matrixOfFn fun i j => derivative ((crossingFormPiece p).entries i j)) r c * v c) =
        sumFin (fun c : Fin n =>
          (sumFin fun k : Fin n =>
            (derivative (polyAdjoint p.yEntries r k)).eval ⟨t₀, 0⟩ * (p.evalX t₀ k c)) * v c) +
        sumFin (fun c : Fin n =>
          (sumFin fun k : Fin n =>
            adjoint (p.evalY t₀) r k * (derivative (p.xEntries k c)).eval ⟨t₀, 0⟩) * v c) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro c
      rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, hDerivEntry, sumFin_add, add_mul]
      congr 1
      · congr 1
        apply sumFin_congr; intro k
        congr 1
        exact (Evaluation.evalMatrix_apply ⟨t₀, 0⟩ p.xEntries k c).symm
      · congr 1
        apply sumFin_congr; intro k; rw [hAdjEval]
    rw [hSplit]
    have hFirstZero : sumFin (fun c : Fin n =>
        (sumFin fun k : Fin n =>
          (derivative (polyAdjoint p.yEntries r k)).eval ⟨t₀, 0⟩ * (p.evalX t₀ k c)) * v c) = 0 := by
      have h1 : sumFin (fun c : Fin n =>
          (sumFin fun k : Fin n =>
            (derivative (polyAdjoint p.yEntries r k)).eval ⟨t₀, 0⟩ * (p.evalX t₀ k c)) * v c) =
          sumFin (fun c : Fin n => sumFin fun k : Fin n =>
            (derivative (polyAdjoint p.yEntries r k)).eval ⟨t₀, 0⟩ * (p.evalX t₀ k c * v c)) := by
        apply sumFin_congr; intro c
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro k; ring1
      have hSwap : sumFin (fun c : Fin n =>
          (sumFin fun k : Fin n =>
            (derivative (polyAdjoint p.yEntries r k)).eval ⟨t₀, 0⟩ * (p.evalX t₀ k c)) * v c) =
          sumFin (fun k : Fin n =>
            (derivative (polyAdjoint p.yEntries r k)).eval ⟨t₀, 0⟩ * matrixVector (p.evalX t₀) v k) := by
        rw [h1, sumFin_swap]
        apply sumFin_congr; intro k
        rw [matrixVector_apply, ← sumFin_mul_left]
      rw [hSwap]
      exact (sumFin_congr (fun k => by rw [hKerV k, mul_zero])).trans sumFin_zero
    rw [hFirstZero, zero_add]
    apply sumFin_congr; intro c
    congr 1
    rw [SquareMatrix.Multiplication.mul_apply]
    apply sumFin_congr; intro k
    rw [Evaluation.evalMatrix_apply, matrixOfFn_apply]
  have hVecEq : matrixVector (Evaluation.evalMatrix ⟨t₀, 0⟩
      (matrixOfFn fun i j => derivative ((crossingFormPiece p).entries i j))) v =
      matrixVector (mul (adjoint (p.evalY t₀))
        (Evaluation.evalMatrix ⟨t₀, 0⟩ (matrixOfFn fun i j => derivative (p.xEntries i j)))) v :=
    Data.Vector.Basic.vector_ext hVecDeriv
  rw [hVecEq, matrixVector_mul, ← dot_vectorMatrix_matrixVector, ← conjugateVector_matrixVector]

/-- Polynomial Gram matrix of the vertical block. Its determinant detects vertical chart failure. -/
@[expose] def yGramPiece {n : Nat} (p : LagrangianPiece n) : RawPiece n where
  start := p.start
  stop := p.stop
  entries := polyMatMul (polyAdjoint p.yEntries) p.yEntries

/-- Evaluation of the vertical Gram piece commutes with its adjoint product. -/
theorem yGramPiece_eval {n : Nat} (p : LagrangianPiece n) (t : Rational) :
    (yGramPiece p).eval t = gram (p.evalY t) := by
  unfold yGramPiece RawPiece.eval gram LagrangianPiece.evalY
  rw [eval_polyMatMul, eval_polyAdjoint]

/-- The vertical Gram polynomial is coefficientwise Hermitian. -/
theorem yGramPiece_hermitian {n : Nat} (p : LagrangianPiece n) : CoefficientHermitian (yGramPiece p) := by
  apply RawPiece.coefficientHermitian_of_eval
  intro t
  apply (isHermitian_iff_adjoint _).mpr
  rw [yGramPiece_eval, gram, adjoint_mul, adjoint_adjoint]

/-- The real Gram determinant records both coordinates of the vertical determinant. -/
theorem detPoly_yGramPiece_eval {n : Nat} (p : LagrangianPiece n) (t : Rational) :
    (Algebraic.detPoly (yGramPiece p)).eval t =
      Gaussian.Norm.Basic.normSq (scalarDeterminant n (p.evalY t)) := by
  rw [Algebraic.detPoly_eval, yGramPiece_eval, scalarDeterminant_gram_re]

/-- On a regular vertical chart a crossing occurs exactly where the horizontal block is singular. -/
theorem crossingForm_det_zero_iff {n : Nat} (p : LagrangianPiece n) (t : Rational)
    (regular : scalarDeterminant n (p.evalY t) ≠ 0) :
    (Algebraic.detPoly (crossingFormPiece p)).eval t = 0 ↔ scalarDeterminant n (p.evalX t) = 0 := by
  refine (Algebraic.detPoly_zero_iff _ (crossingFormPiece_hermitian p) t).trans ?_
  rw [crossingFormPiece_eval, scalarDeterminant_mul, scalarDeterminant_adjoint]
  exact ⟨fun zero => by
    by_cases hx : scalarDeterminant n (p.evalX t) = 0
    · exact hx
    · exact (Canonical.mul_ne_zero (Canonical.conj_ne_zero regular) hx zero).elim,
    fun zero => by rw [zero, mul_zero]⟩

/-- Sturm clearance for the vertical block on the entire closed parameter interval. -/
@[expose] def VerticalSturmClear {n : Nat} (p : LagrangianPiece n) : Prop :=
  let d := Algebraic.detPoly (yGramPiece p)
  (d.eval p.start ≠ 0 ∨ d.eval p.stop ≠ 0) ∧
    Basic.cellCount2 d ⟨⟨p.start, p.stop, p.ordered.le⟩, p.ordered⟩ = 0

/-- Sturm clearance guarantees nonsingularity of the vertical block at every parameter in the closed interval. -/
theorem vertical_det_ne_zero_of_sturm_clear {n : Nat} (p : LagrangianPiece n) (clear : VerticalSturmClear p)
    {t : Rational} (inside : p.start ≤ t ∧ t ≤ p.stop) :
    scalarDeterminant n (p.evalY t) ≠ 0 := by
  obtain ⟨_, _, bound⟩ := Algebraic.inverse_bound_of_det_clear (yGramPiece p)
    ⟨⟨p.start, p.stop, p.ordered.le⟩, p.ordered⟩ clear.1 clear.2
  intro zero
  have ne := (bound t inside).1
  rw [yGramPiece_eval, gram, scalarDeterminant_mul, zero, mul_zero] at ne
  exact ne rfl

/-- A zero Sturm count for the Gram determinant yields one positive vertical action gap on the piece. -/
theorem vertical_actionGap_of_sturm_clear {n : Nat} (p : LagrangianPiece n) (clear : VerticalSturmClear p) :
    ∃ g : Rational, 0 < g ∧ ∀ t, p.start ≤ t ∧ t ≤ p.stop → ∀ v : Data.Vector Canonical n,
      g * Norm.vector v ≤ Norm.vector (matrixVector (p.evalY t) v) := by
  obtain ⟨M, hM, bound⟩ := Algebraic.inverse_bound_of_det_clear (yGramPiece p)
    ⟨⟨p.start, p.stop, p.ordered.le⟩, p.ordered⟩ clear.1 clear.2
  let box := parameterBox p.start p.stop p.ordered.le
  let b := sumFin fun i => sumFin fun j => denseEvalNormBound (polyAdjoint p.yEntries i j) box
  let scale := max 1 ((n : Rational) * b)
  have positive : 0 < M * scale := mul_pos_direct hM
    ((by decide : (0 : Rational) < 1).trans_le (Rat.Fraction.Order.Basic.le_max_left _ _))
  refine ⟨(M * scale)⁻¹, inv_pos_direct positive, fun t inside v => ?_⟩
  have inBox : box.Contains (⟨t, 0⟩ : Canonical) := ⟨inside.1, inside.2, le_rfl, le_rfl⟩
  have adjBound : Norm.matrix (adjoint (p.evalY t)) ≤ b := by
    change Norm.matrix (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p.yEntries)) ≤ b
    rw [← eval_polyAdjoint]
    apply Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le
    intro i
    apply Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le
    intro j
    rw [Evaluation.evalMatrix_apply]
    exact normSq_eval_le_denseEvalNormBound _ inBox
  let w := matrixVector (p.evalY t) v
  have action := Norm.matrixVector_le (adjoint (p.evalY t)) w
  have scaleBound := (mul_le_mul_of_nonneg_left_direct adjBound
    (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n))).trans (Rat.Fraction.Order.Basic.le_max_right 1 _)
  have upper := action.trans (mul_le_mul_of_nonneg_right_direct scaleBound (Norm.vector_nonnegative w))
  have lower := (bound t inside).2 v
  rw [yGramPiece_eval, gram, matrixVector_mul] at lower
  have both := lower.trans (mul_le_mul_of_nonneg_left_direct upper hM.le)
  rw [← mul_assoc] at both
  have result := mul_le_mul_of_nonneg_left_direct both (inv_pos_direct positive).le
  rwa [← mul_assoc, Rat.Fraction.Field.inv_mul_cancel _ positive.ne', one_mul] at result

/-- One vertical gap works on every piece of a path whose Gram determinants pass the Sturm test. -/
theorem path_vertical_actionGap_of_sturm_clear {n : Nat}
    {pieces : List (LagrangianPiece n)} (_path : LagrangianPath pieces)
    (clear : ∀ q ∈ pieces, VerticalSturmClear q) :
    ∃ g : Rational, 0 < g ∧ ∀ q ∈ pieces, ∀ t, q.start ≤ t ∧ t ≤ q.stop → ∀ v : Data.Vector Canonical n,
      g * Norm.vector v ≤ Norm.vector (matrixVector (q.evalY t) v) := by
  clear _path
  induction pieces with
  | nil => exact ⟨1, by decide, fun _ member => nomatch member⟩
  | cons p rest ih =>
    obtain ⟨a, aPos, aGap⟩ := vertical_actionGap_of_sturm_clear p (clear p (.head rest))
    obtain ⟨b, bPos, bGap⟩ := ih (fun q hq => clear q (.tail p hq))
    refine ⟨min a b, Rat.Fraction.Order.Basic.lt_min aPos bPos, fun q member t inside v => ?_⟩
    cases member with
    | head => exact (mul_le_mul_of_nonneg_right_direct (Rat.Fraction.Order.Basic.min_le_left a b)
        (Norm.vector_nonnegative v)).trans (aGap t inside v)
    | tail _ hq => exact (mul_le_mul_of_nonneg_right_direct (Rat.Fraction.Order.Basic.min_le_right a b)
        (Norm.vector_nonnegative v)).trans (bGap q hq t inside v)

end Purelib.LinearAlgebra.SpectralFlow.Maslov
