module

public import Purelib.Polynomial.Winding.Path
public import Purelib.LinearAlgebra.SpectralFlow.Suspension.Bounds
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Prepare
public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Gap
public import Purelib.LinearAlgebra.PolynomialMatrix.Determinant
public import Purelib.LinearAlgebra.PolynomialMatrix.Evaluation
public import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Affine
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Tactic.Ring

/-! Independent complex rectangular suspension loop `det (H(t) + i s I)` and reduction to the unit-box affine loop. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Suspension

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical conj)
open Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative weight_le_sum)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector scaleIdentity scaleIdentity_apply)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization (EndpointClear)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Components (realPart imagPart eval_realPart eval_imagPart)
open Purelib.Polynomial.Dense.Gaussian.Extensionality (gaussian_normalized_eq_of_eval_eq)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Purelib.Polynomial.Dense.Rational.Substitution.Affine (subst_eval)
open Purelib.Polynomial.Winding.Path

/-! ## Polynomial matrix edges and suspension loop -/

/-- Add a constant scalar multiple of the identity to a polynomial matrix (`M(t) + z I`). -/
@[expose] def shiftPolyMatrix {n : Nat} (M : PolyMatrix n) (z : Canonical) : PolyMatrix n :=
  matrixOfFn fun r c => if r = c then M r c + DensePolynomial.constant z else M r c

/-- Evaluating `shiftPolyMatrix M ⟨0, s⟩` at `⟨t, 0⟩` gives `shifted (evalMatrix ⟨t, 0⟩ M) ⟨0, -s⟩`. -/
theorem eval_shiftPolyMatrix {n : Nat} (M : PolyMatrix n) (s t : Rational) :
    Evaluation.evalMatrix ⟨t, 0⟩ (shiftPolyMatrix M ⟨0, s⟩) =
      shifted (Evaluation.evalMatrix ⟨t, 0⟩ M) ⟨0, -s⟩ := by
  apply SquareMatrix.matrix_ext
  intro r c
  unfold shiftPolyMatrix shifted
  rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, SquareMatrix.add_apply,
    Evaluation.evalMatrix_apply, scaleIdentity_apply]
  by_cases h : r = c
  · rw [ite_eq_left h, ite_eq_left h, DensePolynomial.eval_add, DensePolynomial.eval_constant]
    apply Gaussian.Basic.ext
    · change ((M r c).eval ⟨t, 0⟩).re + 0 = ((M r c).eval ⟨t, 0⟩).re + (-0)
      ring1
    · change ((M r c).eval ⟨t, 0⟩).im + s = ((M r c).eval ⟨t, 0⟩).im + (-(-s))
      ring1
  · rw [ite_eq_right h, ite_eq_right h, add_zero]

/-- Scaled vertical polynomial matrix `σ ↦ H + i (h σ) I`. -/
@[expose] def scaledVerticalPolyMatrix {n : Nat} (H : SquareMatrix Canonical n) (h : Rational) : PolyMatrix n :=
  matrixOfFn fun r c =>
    if r = c then ⟨[⟨0, h⟩, H r c]⟩ else DensePolynomial.constant (H r c)

/-- Constant Hermitian matrix shifted along the imaginary axis `s ↦ H + i s I`. -/
@[expose] def verticalPolyMatrix {n : Nat} (H : SquareMatrix Canonical n) : PolyMatrix n :=
  scaledVerticalPolyMatrix H 1

/-- Evaluating `scaledVerticalPolyMatrix H h` at `⟨σ, 0⟩` gives `shifted H ⟨0, -(h * σ)⟩`. -/
theorem eval_scaledVerticalPolyMatrix {n : Nat} (H : SquareMatrix Canonical n) (h σ : Rational) :
    Evaluation.evalMatrix ⟨σ, 0⟩ (scaledVerticalPolyMatrix H h) = shifted H ⟨0, -(h * σ)⟩ := by
  apply SquareMatrix.matrix_ext
  intro r c
  unfold scaledVerticalPolyMatrix shifted
  rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, SquareMatrix.add_apply, scaleIdentity_apply]
  by_cases hrc : r = c
  · rw [ite_eq_left hrc, ite_eq_left hrc]
    change (0 * (⟨σ, 0⟩ : Canonical) + ⟨0, h⟩) * ⟨σ, 0⟩ + H r c = H r c + -(⟨0, -(h * σ)⟩ : Canonical)
    apply Gaussian.Basic.ext
    · change ((0 * σ - 0 * 0 + 0) * σ - (0 * 0 + 0 * σ + h) * 0) + (H r c).re = (H r c).re + (-0)
      ring1
    · change ((0 * σ - 0 * 0 + 0) * 0 + (0 * 0 + 0 * σ + h) * σ) + (H r c).im = (H r c).im + (-(-(h * σ)))
      ring1
  · rw [ite_eq_right hrc, ite_eq_right hrc, DensePolynomial.eval_constant, add_zero]

/-- Evaluating `verticalPolyMatrix H` at `⟨s, 0⟩` gives `shifted H ⟨0, -s⟩`. -/
theorem eval_verticalPolyMatrix {n : Nat} (H : SquareMatrix Canonical n) (s : Rational) :
    Evaluation.evalMatrix ⟨s, 0⟩ (verticalPolyMatrix H) = shifted H ⟨0, -s⟩ := by
  unfold verticalPolyMatrix
  rw [eval_scaledVerticalPolyMatrix, one_mul]

/-- Build a `ClearEdge` from a polynomial matrix whose determinant has a positive quadrance lower bound. -/
def detClearEdge {n : Nat} (M : PolyMatrix n) (lo hi : Rational) (proper : lo < hi) (fwd : Bool)
    (bound : Rational) (boundPos : 0 < bound)
    (lower : ∀ t : Rational, lo ≤ t ∧ t ≤ hi →
      bound ≤ normSq (scalarDeterminant n (Evaluation.evalMatrix ⟨t, 0⟩ M))) : ClearEdge where
  realPart := realPart (Determinant.determinant n M)
  imagPart := imagPart (Determinant.determinant n M)
  lower := lo
  upper := hi
  proper := proper
  forward := fwd
  clearance :=
    { bound := bound
      positive := boundPos
      lower := fun t inside => by
        have hEval := Determinant.eval_determinant (⟨t, 0⟩ : Canonical) n M
        have hReal := eval_realPart (Determinant.determinant n M) t
        have hImag := eval_imagPart (Determinant.determinant n M) t
        change bound ≤
          (realPart (Determinant.determinant n M)).eval t ^ 2 +
            (imagPart (Determinant.determinant n M)).eval t ^ 2
        rw [hReal, hImag]
        change bound ≤
          ((Determinant.determinant n M).eval ⟨t, 0⟩).re ^ 2 +
            ((Determinant.determinant n M).eval ⟨t, 0⟩).im ^ 2
        have eqNorm : ((Determinant.determinant n M).eval ⟨t, 0⟩).re ^ 2 +
            ((Determinant.determinant n M).eval ⟨t, 0⟩).im ^ 2 =
            normSq (scalarDeterminant n (Evaluation.evalMatrix ⟨t, 0⟩ M)) := by
          rw [hEval, Gaussian.Norm.Basic.normSq_eq_canonical]
          unfold Evaluation.evalMatrix
          change _ = _ * _ + _ * _
          ring1
        rw [eqNorm]
        exact lower t inside }

/-- Left parameter endpoint of `detClearEdge`. -/
theorem detClearEdge_lower {n : Nat} (M : PolyMatrix n) (lo hi : Rational) (proper : lo < hi) (fwd : Bool)
    (bound : Rational) (boundPos : 0 < bound) (lower : _) :
    (detClearEdge M lo hi proper fwd bound boundPos lower).lower = lo := by
  unfold detClearEdge; rfl

/-- Right parameter endpoint of `detClearEdge`. -/
theorem detClearEdge_upper {n : Nat} (M : PolyMatrix n) (lo hi : Rational) (proper : lo < hi) (fwd : Bool)
    (bound : Rational) (boundPos : 0 < bound) (lower : _) :
    (detClearEdge M lo hi proper fwd bound boundPos lower).upper = hi := by
  unfold detClearEdge; rfl

/-- Direction flag of `detClearEdge`. -/
theorem detClearEdge_forward {n : Nat} (M : PolyMatrix n) (lo hi : Rational) (proper : lo < hi) (fwd : Bool)
    (bound : Rational) (boundPos : 0 < bound) (lower : _) :
    (detClearEdge M lo hi proper fwd bound boundPos lower).forward = fwd := by
  unfold detClearEdge; rfl

/-- Real coordinate polynomial of `detClearEdge`. -/
theorem detClearEdge_realPart {n : Nat} (M : PolyMatrix n) (lo hi : Rational) (proper : lo < hi) (fwd : Bool)
    (bound : Rational) (boundPos : 0 < bound) (lower : _) :
    (detClearEdge M lo hi proper fwd bound boundPos lower).realPart = realPart (Determinant.determinant n M) := by
  unfold detClearEdge; rfl

/-- Imaginary coordinate polynomial of `detClearEdge`. -/
theorem detClearEdge_imagPart {n : Nat} (M : PolyMatrix n) (lo hi : Rational) (proper : lo < hi) (fwd : Bool)
    (bound : Rational) (boundPos : 0 < bound) (lower : _) :
    (detClearEdge M lo hi proper fwd bound boundPos lower).imagPart = imagPart (Determinant.determinant n M) := by
  unfold detClearEdge; rfl

/-- Evaluation of `detClearEdge` at any rational `t` equals `det (evalMatrix ⟨t, 0⟩ M)`. -/
theorem detClearEdge_evalAt {n : Nat} (M : PolyMatrix n) (lo hi : Rational) (proper : lo < hi) (fwd : Bool)
    (bound : Rational) (boundPos : 0 < bound) (lower : _) (t : Rational) :
    (detClearEdge M lo hi proper fwd bound boundPos lower).evalAt t =
      scalarDeterminant n (Evaluation.evalMatrix ⟨t, 0⟩ M) := by
  unfold detClearEdge ClearEdge.evalAt
  dsimp only
  rw [eval_realPart, eval_imagPart]
  exact Determinant.eval_determinant (⟨t, 0⟩ : Canonical) n M

/-- Horizontal suspension edge `t ↦ det (P(t) + i s I)` along one Hermitian piece at nonzero height `s`. -/
def pieceHorizontalEdge {n : Nat} (piece : RawPiece n) (hOrd : piece.start < piece.stop)
    (hHerm : CoefficientHermitian piece) (s : Rational) (sNe : s ≠ 0) (fwd : Bool) : ClearEdge :=
  detClearEdge (shiftPolyMatrix piece.entries ⟨0, s⟩) piece.start piece.stop hOrd fwd
    ((s ^ 2) ^ n) (pow_pos_direct (exact_rational_sq_pos sNe) n)
    (fun t _ => by
      rw [eval_shiftPolyMatrix]
      exact horizontal_det_lower (piece.eval_hermitian hHerm t) s)

/-- Lower endpoint of `pieceHorizontalEdge`. -/
theorem pieceHorizontalEdge_lower {n : Nat} (piece : RawPiece n) (hOrd : piece.start < piece.stop)
    (hHerm : CoefficientHermitian piece) (s : Rational) (sNe : s ≠ 0) (fwd : Bool) :
    (pieceHorizontalEdge piece hOrd hHerm s sNe fwd).lower = piece.start := by
  unfold pieceHorizontalEdge detClearEdge; rfl

/-- Upper endpoint of `pieceHorizontalEdge`. -/
theorem pieceHorizontalEdge_upper {n : Nat} (piece : RawPiece n) (hOrd : piece.start < piece.stop)
    (hHerm : CoefficientHermitian piece) (s : Rational) (sNe : s ≠ 0) (fwd : Bool) :
    (pieceHorizontalEdge piece hOrd hHerm s sNe fwd).upper = piece.stop := by
  unfold pieceHorizontalEdge detClearEdge; rfl

/-- Direction flag of `pieceHorizontalEdge`. -/
theorem pieceHorizontalEdge_forward {n : Nat} (piece : RawPiece n) (hOrd : piece.start < piece.stop)
    (hHerm : CoefficientHermitian piece) (s : Rational) (sNe : s ≠ 0) (fwd : Bool) :
    (pieceHorizontalEdge piece hOrd hHerm s sNe fwd).forward = fwd := by
  unfold pieceHorizontalEdge detClearEdge; rfl

/-- Real coordinate polynomial of `pieceHorizontalEdge`. -/
theorem pieceHorizontalEdge_realPart {n : Nat} (piece : RawPiece n) (hOrd : piece.start < piece.stop)
    (hHerm : CoefficientHermitian piece) (s : Rational) (sNe : s ≠ 0) (fwd : Bool) :
    (pieceHorizontalEdge piece hOrd hHerm s sNe fwd).realPart =
      realPart (Determinant.determinant n (shiftPolyMatrix piece.entries ⟨0, s⟩)) := by
  unfold pieceHorizontalEdge detClearEdge; rfl

/-- Imaginary coordinate polynomial of `pieceHorizontalEdge`. -/
theorem pieceHorizontalEdge_imagPart {n : Nat} (piece : RawPiece n) (hOrd : piece.start < piece.stop)
    (hHerm : CoefficientHermitian piece) (s : Rational) (sNe : s ≠ 0) (fwd : Bool) :
    (pieceHorizontalEdge piece hOrd hHerm s sNe fwd).imagPart =
      imagPart (Determinant.determinant n (shiftPolyMatrix piece.entries ⟨0, s⟩)) := by
  unfold pieceHorizontalEdge detClearEdge; rfl

/-- Evaluation of `pieceHorizontalEdge` at `t` equals `det (shifted (piece.eval t) ⟨0, -s⟩)`. -/
theorem pieceHorizontalEdge_evalAt {n : Nat} (piece : RawPiece n) (hOrd : piece.start < piece.stop)
    (hHerm : CoefficientHermitian piece) (s : Rational) (sNe : s ≠ 0) (fwd : Bool) (t : Rational) :
    (pieceHorizontalEdge piece hOrd hHerm s sNe fwd).evalAt t =
      scalarDeterminant n (shifted (piece.eval t) ⟨0, -s⟩) := by
  unfold pieceHorizontalEdge
  rw [detClearEdge_evalAt, eval_shiftPolyMatrix]
  rfl

/-- Vertical cap edge `s ↦ det (H + i s I)` on `[-ε, ε]` cleared by the action gap `g > 0`. -/
def verticalCapEdge {n : Nat} (H : SquareMatrix Canonical n) (hHerm : IsHermitian H)
    (g : Rational) (gPos : 0 < g)
    (gap : ∀ v : Data.Vector Canonical n, g * Norm.vector v ≤ Norm.vector (matrixVector H v))
    (ε : Rational) (εPos : 0 < ε) (fwd : Bool) : ClearEdge :=
  detClearEdge (verticalPolyMatrix H) (-ε) ε
    (by
      have negLt : -ε < 0 := by
        have h := neg_lt_neg_direct εPos
        rwa [_root_.neg_zero] at h
      exact negLt.trans εPos)
    fwd (g ^ n) (pow_pos_direct gPos n)
    (fun s _ => by
      rw [eval_verticalPolyMatrix]
      exact verticalCap_det_lower hHerm gPos gap s)

/-- Lower endpoint of `verticalCapEdge`. -/
theorem verticalCapEdge_lower {n : Nat} (H : SquareMatrix Canonical n) (hHerm : IsHermitian H)
    (g : Rational) (gPos : 0 < g) (gap : _) (ε : Rational) (εPos : 0 < ε) (fwd : Bool) :
    (verticalCapEdge H hHerm g gPos gap ε εPos fwd).lower = -ε := by
  unfold verticalCapEdge detClearEdge; rfl

/-- Upper endpoint of `verticalCapEdge`. -/
theorem verticalCapEdge_upper {n : Nat} (H : SquareMatrix Canonical n) (hHerm : IsHermitian H)
    (g : Rational) (gPos : 0 < g) (gap : _) (ε : Rational) (εPos : 0 < ε) (fwd : Bool) :
    (verticalCapEdge H hHerm g gPos gap ε εPos fwd).upper = ε := by
  unfold verticalCapEdge detClearEdge; rfl

/-- Direction flag of `verticalCapEdge`. -/
theorem verticalCapEdge_forward {n : Nat} (H : SquareMatrix Canonical n) (hHerm : IsHermitian H)
    (g : Rational) (gPos : 0 < g) (gap : _) (ε : Rational) (εPos : 0 < ε) (fwd : Bool) :
    (verticalCapEdge H hHerm g gPos gap ε εPos fwd).forward = fwd := by
  unfold verticalCapEdge detClearEdge; rfl

/-- Evaluation of `verticalCapEdge` at `s` equals `det (shifted H ⟨0, -s⟩)`. -/
theorem verticalCapEdge_evalAt {n : Nat} (H : SquareMatrix Canonical n) (hHerm : IsHermitian H)
    (g : Rational) (gPos : 0 < g)
    (gap : ∀ v : Data.Vector Canonical n, g * Norm.vector v ≤ Norm.vector (matrixVector H v))
    (ε : Rational) (εPos : 0 < ε) (fwd : Bool) (s : Rational) :
    (verticalCapEdge H hHerm g gPos gap ε εPos fwd).evalAt s =
      scalarDeterminant n (shifted H ⟨0, -s⟩) := by
  unfold verticalCapEdge
  rw [detClearEdge_evalAt, eval_verticalPolyMatrix]

/-- Bottom horizontal chain (`s = -ε`, forward) along a checked Hermitian piece chain. -/
def bottomChain {n : Nat} (s : Rational) (sNe : s ≠ 0) :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → (chain : Chain (piece :: tail)) →
    ClearChain
      (scalarDeterminant n (shifted (piece.eval piece.start) ⟨0, -s⟩))
      (scalarDeterminant n (shifted (chain.lastPiece.eval chain.lastPiece.stop) ⟨0, -s⟩))
  | piece, [], .single hOrd hHerm =>
      let edge := pieceHorizontalEdge piece hOrd hHerm s sNe true
      have hStart : edge.startVal = scalarDeterminant n (shifted (piece.eval piece.start) ⟨0, -s⟩) := by
        change edge.evalAt piece.start = _
        exact pieceHorizontalEdge_evalAt piece hOrd hHerm s sNe true piece.start
      have hStop : edge.stopVal = scalarDeterminant n (shifted (piece.eval piece.stop) ⟨0, -s⟩) := by
        change edge.evalAt piece.stop = _
        exact pieceHorizontalEdge_evalAt piece hOrd hHerm s sNe true piece.stop
      .cons edge hStart (ClearChain.transportStop hStop (.nil edge.stopVal))
  | piece, next :: rest, .cons hOrd hHerm _ hEntries tailChain =>
      let edge := pieceHorizontalEdge piece hOrd hHerm s sNe true
      have hStart : edge.startVal = scalarDeterminant n (shifted (piece.eval piece.start) ⟨0, -s⟩) := by
        change edge.evalAt piece.start = _
        exact pieceHorizontalEdge_evalAt piece hOrd hHerm s sNe true piece.start
      have hJoin : scalarDeterminant n (shifted (next.eval next.start) ⟨0, -s⟩) = edge.stopVal := by
        change _ = edge.evalAt piece.stop
        rw [pieceHorizontalEdge_evalAt]
        apply congrArg (scalarDeterminant n)
        apply congrArg (fun M => shifted M ⟨0, -s⟩)
        exact SquareMatrix.matrix_ext (fun r c => (hEntries r c).symm)
      .cons edge hStart (ClearChain.transportStart hJoin (bottomChain s sNe tailChain))

/-- Top horizontal chain (`s = +ε`, backward) along a checked Hermitian piece chain. -/
def topChain {n : Nat} (s : Rational) (sNe : s ≠ 0) :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → (chain : Chain (piece :: tail)) →
    ClearChain
      (scalarDeterminant n (shifted (chain.lastPiece.eval chain.lastPiece.stop) ⟨0, -s⟩))
      (scalarDeterminant n (shifted (piece.eval piece.start) ⟨0, -s⟩)) :=
  fun chain => (bottomChain s sNe chain).reverse

/-- Raw index of a single-piece `bottomChain` equals its single `pieceHorizontalEdge` raw index. -/
theorem bottomChain_single_rawIndex {n : Nat} (s : Rational) (sNe : s ≠ 0)
    {piece : RawPiece n} (hOrd : piece.start < piece.stop) (hHerm : CoefficientHermitian piece) :
    (bottomChain s sNe (Chain.single hOrd hHerm)).rawIndex =
      (pieceHorizontalEdge piece hOrd hHerm s sNe true).rawIndex := by
  have hStop : (pieceHorizontalEdge piece hOrd hHerm s sNe true).stopVal =
      scalarDeterminant n (shifted (piece.eval piece.stop) ⟨0, -s⟩) := by
    change (pieceHorizontalEdge piece hOrd hHerm s sNe true).evalAt piece.stop = _
    exact pieceHorizontalEdge_evalAt piece hOrd hHerm s sNe true piece.stop
  change (pieceHorizontalEdge piece hOrd hHerm s sNe true).rawIndex +
    (ClearChain.transportStop hStop
      (ClearChain.nil (pieceHorizontalEdge piece hOrd hHerm s sNe true).stopVal)).rawIndex = _
  rw [ClearChain.rawIndex_transportStop_eq]
  change _ + 0 = _
  ring1

/-- Raw index of a multi-piece `bottomChain` splits into its head edge plus its tail chain. -/
theorem bottomChain_cons_rawIndex {n : Nat} (s : Rational) (sNe : s ≠ 0)
    {piece next : RawPiece n} {rest : List (RawPiece n)}
    (hOrd : piece.start < piece.stop) (hHerm : CoefficientHermitian piece)
    (hBounds : piece.stop = next.start)
    (hEntries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c)
    (tailChain : Chain (next :: rest)) :
    (bottomChain s sNe (Chain.cons hOrd hHerm hBounds hEntries tailChain)).rawIndex =
      (pieceHorizontalEdge piece hOrd hHerm s sNe true).rawIndex +
        (bottomChain s sNe tailChain).rawIndex := by
  have hJoin : scalarDeterminant n (shifted (next.eval next.start) ⟨0, -s⟩) =
      (pieceHorizontalEdge piece hOrd hHerm s sNe true).stopVal := by
    change _ = (pieceHorizontalEdge piece hOrd hHerm s sNe true).evalAt piece.stop
    rw [pieceHorizontalEdge_evalAt]
    apply congrArg (scalarDeterminant n)
    apply congrArg (fun M => shifted M ⟨0, -s⟩)
    exact SquareMatrix.matrix_ext (fun r c => (hEntries r c).symm)
  change (pieceHorizontalEdge piece hOrd hHerm s sNe true).rawIndex +
    (ClearChain.transportStart hJoin (bottomChain s sNe tailChain)).rawIndex = _
  rw [ClearChain.rawIndex_transportStart]

/-- Independent complex rectangular suspension loop `γ_H = det (H(t) + i s I)` on `∂([a, b] × [-ε, ε])`.

Constructed directly from the Hermitian piece chain, endpoint action gaps, and suspension height `ε > 0`,
independently of any crossing inventory or spectral flow count. -/
def suspensionLoop {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v))
    (ε : Rational) (εPos : 0 < ε) : ClosedLoop :=
  let hA := piece.eval_hermitian chain.headHermitian piece.start
  let hB := chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop
  let negENe : -ε ≠ 0 := by
    intro h
    have h0 : ε = 0 := by
      have := congrArg Neg.neg h
      rwa [neg_neg, _root_.neg_zero] at this
    exact εPos.ne.symm h0
  let bot := bottomChain (-ε) negENe chain
  let rightEdge := verticalCapEdge (chain.lastPiece.eval chain.lastPiece.stop) hB gB gBPos gapB ε εPos true
  let top := topChain ε εPos.ne.symm chain
  let leftEdge := verticalCapEdge (piece.eval piece.start) hA gA gAPos gapA ε εPos false
  have hRightStart : rightEdge.startVal =
      scalarDeterminant n (shifted (chain.lastPiece.eval chain.lastPiece.stop) ⟨0, -(-ε)⟩) := by
    change rightEdge.evalAt (-ε) = _
    exact verticalCapEdge_evalAt _ hB gB gBPos gapB ε εPos true (-ε)
  have hRightStop : scalarDeterminant n (shifted (chain.lastPiece.eval chain.lastPiece.stop) ⟨0, -ε⟩) =
      rightEdge.stopVal := by
    change _ = rightEdge.evalAt ε
    exact (verticalCapEdge_evalAt _ hB gB gBPos gapB ε εPos true ε).symm
  have hLeftStart : leftEdge.startVal =
      scalarDeterminant n (shifted (piece.eval piece.start) ⟨0, -ε⟩) := by
    change leftEdge.evalAt ε = _
    exact verticalCapEdge_evalAt _ hA gA gAPos gapA ε εPos false ε
  have hLeftStop : leftEdge.stopVal =
      scalarDeterminant n (shifted (piece.eval piece.start) ⟨0, -(-ε)⟩) := by
    change leftEdge.evalAt (-ε) = _
    exact verticalCapEdge_evalAt _ hA gA gAPos gapA ε εPos false (-ε)
  let leftChain : ClearChain
      (scalarDeterminant n (shifted (piece.eval piece.start) ⟨0, -ε⟩))
      (scalarDeterminant n (shifted (piece.eval piece.start) ⟨0, -(-ε)⟩)) :=
    .cons leftEdge hLeftStart (ClearChain.transportStop hLeftStop (.nil leftEdge.stopVal))
  let rightAndTop : ClearChain
      (scalarDeterminant n (shifted (chain.lastPiece.eval chain.lastPiece.stop) ⟨0, -(-ε)⟩))
      (scalarDeterminant n (shifted (piece.eval piece.start) ⟨0, -(-ε)⟩)) :=
    .cons rightEdge hRightStart (ClearChain.transportStart hRightStop (top.append leftChain))
  ⟨scalarDeterminant n (shifted (piece.eval piece.start) ⟨0, -(-ε)⟩), bot.append rightAndTop⟩

/-- Suspension loop built directly from retained `EndpointClear` certificates. -/
def suspensionLoopOfClear {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    {startDiag : Diagonalization (piece.eval piece.start)}
    {endDiag : Diagonalization (chain.lastPiece.eval chain.lastPiece.stop)}
    (startClear : EndpointClear startDiag) (endClear : EndpointClear endDiag)
    (ε : Rational) (εPos : 0 < ε) : ClosedLoop :=
  suspensionLoop chain
    startClear.inverse.actionGap endClear.inverse.actionGap
    startClear.inverse.actionGap_pos endClear.inverse.actionGap_pos
    startClear.inverse.actionGap_lower endClear.inverse.actionGap_lower
    ε εPos

/-- Independent integer winding number of the rectangular suspension loop `γ_H`. -/
def suspensionWinding {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v))
    (ε : Rational) (εPos : 0 < ε) : Int :=
  (suspensionLoop chain gA gB gAPos gBPos gapA gapB ε εPos).winding

/-- `suspensionWinding` is the integer winding of `suspensionLoop`. -/
theorem suspensionWinding_eq_winding {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v))
    (ε : Rational) (εPos : 0 < ε) :
    suspensionWinding chain gA gB gAPos gBPos gapA gapB ε εPos =
      (suspensionLoop chain gA gB gAPos gBPos gapA gapB ε εPos).winding := by
  unfold suspensionWinding; rfl

/-- Suspension winding number built from retained `EndpointClear` certificates. -/
def suspensionWindingOfClear {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    {startDiag : Diagonalization (piece.eval piece.start)}
    {endDiag : Diagonalization (chain.lastPiece.eval chain.lastPiece.stop)}
    (startClear : EndpointClear startDiag) (endClear : EndpointClear endDiag)
    (ε : Rational) (εPos : 0 < ε) : Int :=
  (suspensionLoopOfClear chain startClear endClear ε εPos).winding

/-- `suspensionWindingOfClear` agrees definitionally with `suspensionWinding` using the retained action gaps. -/
theorem suspensionWindingOfClear_eq {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    {startDiag : Diagonalization (piece.eval piece.start)}
    {endDiag : Diagonalization (chain.lastPiece.eval chain.lastPiece.stop)}
    (startClear : EndpointClear startDiag) (endClear : EndpointClear endDiag)
    (ε : Rational) (εPos : 0 < ε) :
    suspensionWindingOfClear chain startClear endClear ε εPos =
      suspensionWinding chain startClear.inverse.actionGap endClear.inverse.actionGap
        startClear.inverse.actionGap_pos endClear.inverse.actionGap_pos
        startClear.inverse.actionGap_lower endClear.inverse.actionGap_lower ε εPos := by
  unfold suspensionWindingOfClear suspensionWinding suspensionLoopOfClear
  rfl

/-- Exact raw-winding formula for `suspensionLoop` as bottom + right - top + left. -/
theorem suspensionLoop_rawWinding {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v))
    (ε : Rational) (εPos : 0 < ε) :
    (suspensionLoop chain gA gB gAPos gBPos gapA gapB ε εPos).rawWinding =
      (bottomChain (-ε) (by
        intro h; have h0 : ε = 0 := by have := congrArg Neg.neg h; rwa [neg_neg, _root_.neg_zero] at this
        exact εPos.ne.symm h0) chain).rawIndex +
      (verticalCapEdge (chain.lastPiece.eval chain.lastPiece.stop)
        (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)
        gB gBPos gapB ε εPos true).rawIndex -
      (bottomChain ε εPos.ne.symm chain).rawIndex +
      (verticalCapEdge (piece.eval piece.start)
        (piece.eval_hermitian chain.headHermitian piece.start)
        gA gAPos gapA ε εPos false).rawIndex := by
  unfold suspensionLoop ClosedLoop.rawWinding
  dsimp only
  rw [ClearChain.rawIndex_append]
  change _ + (_ + (ClearChain.transportStart _ _).rawIndex) = _
  rw [ClearChain.rawIndex_transportStart, ClearChain.rawIndex_append]
  unfold topChain
  rw [ClearChain.rawIndex_reverse]
  change _ + (_ + (-_ + (_ + (ClearChain.transportStop _ _).rawIndex))) = _
  rw [ClearChain.rawIndex_transportStop_eq]
  change _ + (_ + (-_ + (_ + 0))) = _
  ring1

/-- The chain's start time is strictly less than its final stop time. -/
theorem chain_start_lt_stop {n : Nat} : {piece : RawPiece n} → {tail : List (RawPiece n)} →
    (chain : Chain (piece :: tail)) → piece.start < chain.lastPiece.stop
  | _, [], .single hOrd _ => hOrd
  | _, _ :: _, .cons hOrd _ hBounds _ rest =>
      (hOrd.trans_eq hBounds).trans (chain_start_lt_stop rest)

/-! ## Unit-box affine suspension loop and height invariance -/

/-- Affine polynomial matrix interpolating `A` at `a` and `B` at `b`. -/
@[expose] def affinePolyMatrix {n : Nat} (A B : SquareMatrix Canonical n)
    (a b : Rational) : PolyMatrix n :=
  let invBA : Canonical := ⟨(b - a)⁻¹, 0⟩
  matrixOfFn fun r c =>
    let slope := invBA * (B r c - A r c)
    ⟨[slope, A r c - ⟨a, 0⟩ * slope]⟩

/-- Evaluating `affinePolyMatrix A B a b` at real `t` gives `A + ((t - a)/(b - a)) (B - A)`. -/
theorem eval_affinePolyMatrix {n : Nat} (A B : SquareMatrix Canonical n)
    {a b : Rational} (t : Rational) (r c : Fin n) :
    Evaluation.evalMatrix ⟨t, 0⟩ (affinePolyMatrix A B a b) r c =
      A r c + ⟨(t - a) * (b - a)⁻¹, 0⟩ * (B r c - A r c) := by
  unfold affinePolyMatrix
  rw [Evaluation.evalMatrix_apply, matrixOfFn_apply]
  change (0 * (⟨t, 0⟩ : Canonical) + ⟨(b - a)⁻¹, 0⟩ * (B r c - A r c)) * ⟨t, 0⟩ +
    (A r c - ⟨a, 0⟩ * (⟨(b - a)⁻¹, 0⟩ * (B r c - A r c))) = _
  have hDiff : (⟨t, 0⟩ : Canonical) - ⟨a, 0⟩ = ⟨t - a, 0⟩ := by
    apply Gaussian.Basic.ext <;> [rfl; exact (sub_self 0).symm]
  have hProd : (⟨(t - a) * (b - a)⁻¹, 0⟩ : Canonical) = ⟨t - a, 0⟩ * ⟨(b - a)⁻¹, 0⟩ := by
    apply Gaussian.Basic.ext
    · change (t - a) * (b - a)⁻¹ = (t - a) * (b - a)⁻¹ - 0 * 0; ring1
    · change (0 : Rational) = (t - a) * 0 + 0 * (b - a)⁻¹; ring1
  rw [hProd, ← hDiff]
  ring1

/-- `affinePolyMatrix A B a b` evaluates to `A` at `a`. -/
theorem eval_affinePolyMatrix_start {n : Nat} (A B : SquareMatrix Canonical n) (a b : Rational) :
    Evaluation.evalMatrix ⟨a, 0⟩ (affinePolyMatrix A B a b) = A := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [eval_affinePolyMatrix]
  have h0 : (a - a) * (b - a)⁻¹ = 0 := by rw [sub_self, zero_mul]
  rw [h0]
  change A r c + 0 * (B r c - A r c) = A r c
  ring1

/-- `affinePolyMatrix A B a b` evaluates to `B` at `b` when `a < b`. -/
theorem eval_affinePolyMatrix_stop {n : Nat} (A B : SquareMatrix Canonical n) {a b : Rational} (hLt : a < b) :
    Evaluation.evalMatrix ⟨b, 0⟩ (affinePolyMatrix A B a b) = B := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [eval_affinePolyMatrix]
  have hNe : b - a ≠ 0 := (sub_pos_direct hLt).ne.symm
  rw [Rat.Fraction.Field.mul_inv_cancel (b - a) hNe]
  change A r c + 1 * (B r c - A r c) = B r c
  ring1

/-- `affinePolyMatrix A B a b` is coefficientwise Hermitian whenever `A` and `B` are Hermitian. -/
theorem affinePolyMatrix_hermitian {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (a b lo hi : Rational) :
    CoefficientHermitian ⟨lo, hi, affinePolyMatrix A B a b⟩ := by
  intro r c
  dsimp only [affinePolyMatrix]
  rw [matrixOfFn_apply, matrixOfFn_apply]
  have hInv : conj (⟨(b - a)⁻¹, 0⟩ : Canonical) = ⟨(b - a)⁻¹, 0⟩ := by
    apply Gaussian.Basic.ext <;> [rfl; exact neg_zero]
  have hA0 : conj (⟨a, 0⟩ : Canonical) = ⟨a, 0⟩ := by
    apply Gaussian.Basic.ext <;> [rfl; exact neg_zero]
  have eq1 : (⟨(b - a)⁻¹, 0⟩ : Canonical) * (B r c - A r c) =
      conj ((⟨(b - a)⁻¹, 0⟩ : Canonical) * (B c r - A c r)) := by
    rw [Gaussian.Basic.conj_mul, hInv, conjSub, ← hB r c, ← hA r c]
  have eq2 : A r c - (⟨a, 0⟩ : Canonical) * ((⟨(b - a)⁻¹, 0⟩ : Canonical) * (B r c - A r c)) =
      conj (A c r - (⟨a, 0⟩ : Canonical) * ((⟨(b - a)⁻¹, 0⟩ : Canonical) * (B c r - A c r))) := by
    rw [conjSub, Gaussian.Basic.conj_mul, hA0, ← hA r c, ← eq1]
  have polyEq : (⟨[(⟨(b - a)⁻¹, 0⟩ : Canonical) * (B r c - A r c),
      A r c - (⟨a, 0⟩ : Canonical) * ((⟨(b - a)⁻¹, 0⟩ : Canonical) * (B r c - A r c))]⟩ :
      DensePolynomial Canonical) =
      Conjugate.polynomial
        ⟨[(⟨(b - a)⁻¹, 0⟩ : Canonical) * (B c r - A c r),
          A c r - (⟨a, 0⟩ : Canonical) * ((⟨(b - a)⁻¹, 0⟩ : Canonical) * (B c r - A c r))]⟩ := by
    change DensePolynomial.mk _ = DensePolynomial.mk [conj _, conj _]
    rw [← eq1, ← eq2]
  rw [polyEq]

/-- Unit-box affine polynomial matrix `τ ↦ (1 - τ) A + τ B` on `[0, 1]`. -/
@[expose] def unitAffinePolyMatrix {n : Nat} (A B : SquareMatrix Canonical n) : PolyMatrix n :=
  matrixOfFn fun r c => ⟨[B r c - A r c, A r c]⟩

/-- Evaluating `unitAffinePolyMatrix A B` at `⟨τ, 0⟩` gives `A + τ (B - A)`. -/
theorem eval_unitAffinePolyMatrix {n : Nat} (A B : SquareMatrix Canonical n) (τ : Rational) (r c : Fin n) :
    Evaluation.evalMatrix ⟨τ, 0⟩ (unitAffinePolyMatrix A B) r c =
      A r c + ⟨τ, 0⟩ * (B r c - A r c) := by
  unfold unitAffinePolyMatrix
  rw [Evaluation.evalMatrix_apply, matrixOfFn_apply]
  change (0 * (⟨τ, 0⟩ : Canonical) + (B r c - A r c)) * ⟨τ, 0⟩ + A r c = _
  ring1

/-- `unitAffinePolyMatrix A B` evaluates to a Hermitian matrix at every real `τ`. -/
theorem eval_unitAffinePolyMatrix_hermitian {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (τ : Rational) :
    IsHermitian (Evaluation.evalMatrix ⟨τ, 0⟩ (unitAffinePolyMatrix A B)) := by
  intro r c
  rw [eval_unitAffinePolyMatrix, eval_unitAffinePolyMatrix,
    Gaussian.Basic.conj_add, Gaussian.Basic.conj_mul, conjSub, ← hA r c, ← hB r c]
  have hT : conj (⟨τ, 0⟩ : Canonical) = ⟨τ, 0⟩ := by
    apply Gaussian.Basic.ext <;> [rfl; exact neg_zero]
  rw [hT]

/-- Bottom edge of `scaledAffineLoop`. -/
@[expose] def scaledAffineBotEdge {n : Nat} (A B : SquareMatrix Canonical n)
    (hA : IsHermitian A) (hB : IsHermitian B) (h : Rational) (hPos : 0 < h) : ClearEdge :=
  detClearEdge (shiftPolyMatrix (unitAffinePolyMatrix A B) ⟨0, -h⟩)
    0 1 (by decide) true ((h ^ 2) ^ n) (pow_pos_direct (exact_rational_sq_pos hPos.ne.symm) n)
    (fun τ _ => by
      rw [eval_shiftPolyMatrix]
      have hSq : ((-h) ^ 2) ^ n = (h ^ 2) ^ n := by rw [show (-h) ^ 2 = h ^ 2 by ring1]
      rw [← hSq]
      exact horizontal_det_lower (eval_unitAffinePolyMatrix_hermitian hA hB τ) (-h))

/-- Right vertical edge of `scaledAffineLoop`. -/
@[expose] def scaledAffineRightEdge {n : Nat} (B : SquareMatrix Canonical n) (hB : IsHermitian B)
    (gB : Rational) (gBPos : 0 < gB)
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector B v)) (h : Rational) : ClearEdge :=
  detClearEdge (scaledVerticalPolyMatrix B h) (-1) 1 (by decide) true (gB ^ n) (pow_pos_direct gBPos n)
    (fun σ _ => by rw [eval_scaledVerticalPolyMatrix]; exact verticalCap_det_lower hB gBPos gapB (h * σ))

/-- Top edge of `scaledAffineLoop`. -/
@[expose] def scaledAffineTopEdge {n : Nat} (A B : SquareMatrix Canonical n)
    (hA : IsHermitian A) (hB : IsHermitian B) (h : Rational) (hPos : 0 < h) : ClearEdge :=
  detClearEdge (shiftPolyMatrix (unitAffinePolyMatrix A B) ⟨0, h⟩)
    0 1 (by decide) false ((h ^ 2) ^ n) (pow_pos_direct (exact_rational_sq_pos hPos.ne.symm) n)
    (fun τ _ => by
      rw [eval_shiftPolyMatrix]
      exact horizontal_det_lower (eval_unitAffinePolyMatrix_hermitian hA hB τ) h)

/-- Left vertical edge of `scaledAffineLoop`. -/
@[expose] def scaledAffineLeftEdge {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (gA : Rational) (gAPos : 0 < gA)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector A v)) (h : Rational) : ClearEdge :=
  detClearEdge (scaledVerticalPolyMatrix A h) (-1) 1 (by decide) false (gA ^ n) (pow_pos_direct gAPos n)
    (fun σ _ => by rw [eval_scaledVerticalPolyMatrix]; exact verticalCap_det_lower hA gAPos gapA (h * σ))

/-- Unit-box affine suspension loop on `∂([0, 1] × [-1, 1])` connecting `A` and `B` at height `h > 0`. -/
@[expose] def scaledAffineLoop {n : Nat} (A B : SquareMatrix Canonical n)
    (hA : IsHermitian A) (hB : IsHermitian B)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector A v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector B v))
    (h : Rational) (hPos : 0 < h) : ClosedLoop :=
  let botEdge := scaledAffineBotEdge A B hA hB h hPos
  let rightEdge := scaledAffineRightEdge B hB gB gBPos gapB h
  let topEdge := scaledAffineTopEdge A B hA hB h hPos
  let leftEdge := scaledAffineLeftEdge A hA gA gAPos gapA h
  have evalAt0 : Evaluation.evalMatrix ⟨0, 0⟩ (unitAffinePolyMatrix A B) = A := by
    apply SquareMatrix.matrix_ext; intro r c; rw [eval_unitAffinePolyMatrix]; change A r c + 0 * _ = A r c; ring1
  have evalAt1 : Evaluation.evalMatrix ⟨1, 0⟩ (unitAffinePolyMatrix A B) = B := by
    apply SquareMatrix.matrix_ext; intro r c; rw [eval_unitAffinePolyMatrix]; change A r c + 1 * _ = B r c; ring1
  have h1 : botEdge.startVal = scalarDeterminant n (shifted A ⟨0, h⟩) := by
    change botEdge.evalAt 0 = _
    unfold botEdge scaledAffineBotEdge
    rw [detClearEdge_evalAt, eval_shiftPolyMatrix, evalAt0, neg_neg]
  have h2 : rightEdge.startVal = botEdge.stopVal := by
    change rightEdge.evalAt (-1) = botEdge.evalAt 1
    unfold rightEdge scaledAffineRightEdge botEdge scaledAffineBotEdge
    rw [detClearEdge_evalAt, eval_scaledVerticalPolyMatrix, detClearEdge_evalAt, eval_shiftPolyMatrix, evalAt1]
    rw [show -(h * -1) = -(-h) by ring1]
  have h3 : topEdge.startVal = rightEdge.stopVal := by
    change topEdge.evalAt 1 = rightEdge.evalAt 1
    unfold topEdge scaledAffineTopEdge rightEdge scaledAffineRightEdge
    rw [detClearEdge_evalAt, eval_shiftPolyMatrix, evalAt1, detClearEdge_evalAt, eval_scaledVerticalPolyMatrix]
    rw [show -(h * 1) = -h by ring1]
  have h4 : leftEdge.startVal = topEdge.stopVal := by
    change leftEdge.evalAt 1 = topEdge.evalAt 0
    unfold leftEdge scaledAffineLeftEdge topEdge scaledAffineTopEdge
    rw [detClearEdge_evalAt, eval_scaledVerticalPolyMatrix, detClearEdge_evalAt, eval_shiftPolyMatrix, evalAt0]
    rw [show -(h * 1) = -h by ring1]
  have h5 : leftEdge.stopVal = scalarDeterminant n (shifted A ⟨0, h⟩) := by
    change leftEdge.evalAt (-1) = _
    unfold leftEdge scaledAffineLeftEdge
    rw [detClearEdge_evalAt, eval_scaledVerticalPolyMatrix]
    rw [show -(h * -1) = h by ring1]
  ClosedLoop.rect4 (scalarDeterminant n (shifted A ⟨0, h⟩)) botEdge rightEdge topEdge leftEdge h1 h2 h3 h4 h5

/-- Standard unit-box affine suspension loop on `∂([0, 1] × [-1, 1])` (`h = 1`). -/
@[expose] def affineLoop {n : Nat} (A B : SquareMatrix Canonical n)
    (hA : IsHermitian A) (hB : IsHermitian B)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector A v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector B v)) : ClosedLoop :=
  scaledAffineLoop A B hA hB gA gB gAPos gBPos gapA gapB 1 (by decide)

/-- Synchronize any two `scaledAffineLoop` instances via `SyncChains.rect4`. -/
@[expose] def syncScaledAffineLoop {n : Nat}
    (A1 B1 A2 B2 : SquareMatrix Canonical n)
    (hA1 : IsHermitian A1) (hB1 : IsHermitian B1) (hA2 : IsHermitian A2) (hB2 : IsHermitian B2)
    (gA1 gB1 gA2 gB2 : Rational) (gA1Pos : 0 < gA1) (gB1Pos : 0 < gB1)
    (gA2Pos : 0 < gA2) (gB2Pos : 0 < gB2)
    (gapA1 : _) (gapB1 : _) (gapA2 : _) (gapB2 : _)
    (h1 h2 : Rational) (h1Pos : 0 < h1) (h2Pos : 0 < h2) :
    SyncChains
      (scaledAffineLoop A1 B1 hA1 hB1 gA1 gB1 gA1Pos gB1Pos gapA1 gapB1 h1 h1Pos).chain
      (scaledAffineLoop A2 B2 hA2 hB2 gA2 gB2 gA2Pos gB2Pos gapA2 gapB2 h2 h2Pos).chain :=
  SyncChains.rect4
    ⟨detClearEdge_lower _ _ _ _ _ _ _ _ |>.trans (detClearEdge_lower _ _ _ _ _ _ _ _).symm,
      detClearEdge_upper _ _ _ _ _ _ _ _ |>.trans (detClearEdge_upper _ _ _ _ _ _ _ _).symm,
      detClearEdge_forward _ _ _ _ _ _ _ _ |>.trans (detClearEdge_forward _ _ _ _ _ _ _ _).symm⟩
    ⟨detClearEdge_lower _ _ _ _ _ _ _ _ |>.trans (detClearEdge_lower _ _ _ _ _ _ _ _).symm,
      detClearEdge_upper _ _ _ _ _ _ _ _ |>.trans (detClearEdge_upper _ _ _ _ _ _ _ _).symm,
      detClearEdge_forward _ _ _ _ _ _ _ _ |>.trans (detClearEdge_forward _ _ _ _ _ _ _ _).symm⟩
    ⟨detClearEdge_lower _ _ _ _ _ _ _ _ |>.trans (detClearEdge_lower _ _ _ _ _ _ _ _).symm,
      detClearEdge_upper _ _ _ _ _ _ _ _ |>.trans (detClearEdge_upper _ _ _ _ _ _ _ _).symm,
      detClearEdge_forward _ _ _ _ _ _ _ _ |>.trans (detClearEdge_forward _ _ _ _ _ _ _ _).symm⟩
    ⟨detClearEdge_lower _ _ _ _ _ _ _ _ |>.trans (detClearEdge_lower _ _ _ _ _ _ _ _).symm,
      detClearEdge_upper _ _ _ _ _ _ _ _ |>.trans (detClearEdge_upper _ _ _ _ _ _ _ _).symm,
      detClearEdge_forward _ _ _ _ _ _ _ _ |>.trans (detClearEdge_forward _ _ _ _ _ _ _ _).symm⟩

/-- Clamp a rational parameter to `[0, 1]`. -/
private def clampUnit (u : Rational) : Rational := max 0 (min 1 u)

private theorem clampUnit_mem (u : Rational) : (0 : Rational) ≤ clampUnit u ∧ clampUnit u ≤ 1 := by
  unfold clampUnit
  exact ⟨Basic.le_max_left 0 (min 1 u), Basic.max_le (by decide : (0 : Rational) ≤ 1) (Basic.min_le_left 1 u)⟩

private theorem clampUnit_eq_self {u : Rational} (hu : (0 : Rational) ≤ u ∧ u ≤ 1) :
    clampUnit u = u := by
  unfold clampUnit
  rw [Basic.min_eq_right hu.2, Basic.max_eq_right hu.1]

/-- Height invariance: `scaledAffineLoop` at any height `ε > 0` has the same winding as `affineLoop` (`h = 1`). -/
theorem scaledAffineLoop_winding_eq_affineLoop {n : Nat} (A B : SquareMatrix Canonical n)
    (hA : IsHermitian A) (hB : IsHermitian B)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector A v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector B v))
    (ε : Rational) (εPos : 0 < ε) :
    (scaledAffineLoop A B hA hB gA gB gAPos gBPos gapA gapB ε εPos).winding =
      (affineLoop A B hA hB gA gB gAPos gBPos gapA gapB).winding := by
  let hMin : Rational := min ε 1
  have hMinPos : 0 < hMin := by
    unfold hMin
    cases Basic.le_total ε 1 with
    | inl h => rw [Basic.min_eq_left h]; exact εPos
    | inr h => rw [Basic.min_eq_right h]; exact (by decide : (0 : Rational) < 1)
  let hMax : Rational := ε + 1
  have hMaxPos : 0 < hMax := addPos εPos (by decide : (0 : Rational) < 1)
  have hRange (u : Rational) (hU : (0 : Rational) ≤ u ∧ u ≤ 1) :
      hMin ≤ (1 - u) * ε + u ∧ (1 - u) * ε + u ≤ hMax := by
    have oneSubNonneg : 0 ≤ 1 - u := sub_nonneg_direct hU.2
    constructor
    · have h1 : (1 - u) * hMin ≤ (1 - u) * ε :=
        mul_le_mul_of_nonneg_left_direct (Basic.min_le_left ε 1) oneSubNonneg
      have h2 : u * hMin ≤ u * 1 :=
        mul_le_mul_of_nonneg_left_direct (Basic.min_le_right ε 1) hU.1
      exact (by ring1 : hMin = (1 - u) * hMin + u * hMin).trans_le ((add_le_add_direct h1 h2).trans_eq (by ring1))
    · have oneSubLe1 : 1 - u ≤ 1 := by
        have h := add_le_add_direct (Basic.le_refl (1 - u)) hU.1
        rw [add_zero] at h; exact h.trans_eq (by ring1)
      have h1 : (1 - u) * ε ≤ ε := by
        have h := mul_le_mul_of_nonneg_right_direct oneSubLe1 εPos.le
        rwa [one_mul] at h
      exact add_le_add_direct h1 hU.2
  let hOf (u : Rational) : Rational := (1 - clampUnit u) * ε + clampUnit u
  have hOfPos (u : Rational) : 0 < hOf u :=
    hMinPos.trans_le (hRange (clampUnit u) (clampUnit_mem u)).1
  let family (u : Rational) : ClosedLoop :=
    scaledAffineLoop A B hA hB gA gB gAPos gBPos gapA gapB (hOf u) (hOfPos u)
  let sync (u1 u2 : Rational) : SyncChains (family u1).chain (family u2).chain :=
    syncScaledAffineLoop A B A B hA hB hA hB gA gB gA gB gAPos gBPos gAPos gBPos
      gapA gapB gapA gapB (hOf u1) (hOf u2) (hOfPos u1) (hOfPos u2)
  let floorH : Rational := (hMin ^ 2) ^ n
  let floorA : Rational := gA ^ n
  let floorB : Rational := gB ^ n
  let floor : Rational := min floorH (min floorA floorB)
  have floorPos : 0 < floor := by
    have pH : 0 < floorH := pow_pos_direct (exact_rational_sq_pos hMinPos.ne.symm) n
    have pA : 0 < floorA := pow_pos_direct gAPos n
    have pB : 0 < floorB := pow_pos_direct gBPos n
    have pAB : 0 < min floorA floorB := by
      cases Basic.le_total floorA floorB with
      | inl h => rw [Basic.min_eq_left h]; exact pA
      | inr h => rw [Basic.min_eq_right h]; exact pB
    unfold floor
    cases Basic.le_total floorH (min floorA floorB) with
    | inl h => rw [Basic.min_eq_left h]; exact pH
    | inr h => rw [Basic.min_eq_right h]; exact pAB
  let matBound : Rational := Norm.matrix A + Norm.matrix B
  have matBoundNonneg : 0 ≤ matBound := addNonneg (Norm.matrix_nonnegative A) (Norm.matrix_nonnegative B)
  let entryBound : Rational := 4 * matBound + 2 * hMax ^ 2
  have entryBoundNonneg : 0 ≤ entryBound :=
    addNonneg (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) matBoundNonneg)
      (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (sq_nonneg_direct hMax))
  let lip : Rational := detDiffBound n entryBound * (1 - ε) ^ 2
  have lipNonneg : 0 ≤ lip := mul_nonneg_direct (detDiffBound_nonneg n entryBoundNonneg) (sq_nonneg_direct (1 - ε))
  have matEntryLe (M : SquareMatrix Canonical n) (r c : Fin n) : normSq (M r c) ≤ Norm.matrix M :=
    (Norm.coordinate_le_vector (M r) c).trans
      (weight_le_sum (fun i => Norm.vector (M i)) (fun i => Norm.vector_nonnegative (M i)) r)
  have entryBoundAt (M : SquareMatrix Canonical n) (hM : ∀ r c, normSq (M r c) ≤ 2 * matBound)
      (s : Rational) (hS : s ^ 2 ≤ hMax ^ 2) (r c : Fin n) :
      normSq (shifted M ⟨0, -s⟩ r c) ≤ entryBound := by
    unfold shifted
    rw [SquareMatrix.add_apply, scaleIdentity_apply]
    by_cases hrc : r = c
    · rw [ite_eq_left hrc]
      have h2 := normSq_add_le_two (M r c) (-(⟨0, -s⟩ : Canonical))
      have hNegS : normSq (-(⟨0, -s⟩ : Canonical)) = s ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        change (-0) * (-0) + (-(-s)) * (-(-s)) = s ^ 2; ring1
      rw [hNegS] at h2
      have h3 := add_le_add_direct
        (mul_le_mul_of_nonneg_left_direct (hM r c) (by decide : (0 : Rational) ≤ 2))
        (mul_le_mul_of_nonneg_left_direct hS (by decide : (0 : Rational) ≤ 2))
      exact (h2.trans h3).trans_eq (by unfold entryBound; ring1)
    · rw [ite_eq_right hrc, add_zero]
      have h0 : 2 * matBound ≤ entryBound := by
        unfold entryBound
        have h1 : 0 ≤ 2 * matBound + 2 * hMax ^ 2 :=
          addNonneg (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) matBoundNonneg)
            (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (sq_nonneg_direct hMax))
        have h2 := add_le_add_direct (Basic.le_refl (2 * matBound)) h1
        rw [add_zero] at h2; exact h2.trans_eq (by ring1)
      exact (hM r c).trans h0
  have affEntryBound (τ : Rational) (hτ : (0 : Rational) ≤ τ ∧ τ ≤ 1) (r c : Fin n) :
      normSq (Evaluation.evalMatrix ⟨τ, 0⟩ (unitAffinePolyMatrix A B) r c) ≤ 2 * matBound := by
    rw [eval_unitAffinePolyMatrix]
    have eq1 : A r c + (⟨τ, 0⟩ : Canonical) * (B r c - A r c) =
        ⟨1 - τ, 0⟩ * A r c + ⟨τ, 0⟩ * B r c := by
      have hSub : (⟨1 - τ, 0⟩ : Canonical) = 1 - ⟨τ, 0⟩ := by
        apply Gaussian.Basic.ext <;> [rfl; exact (sub_self 0).symm]
      rw [hSub]; ring1
    rw [eq1]
    have h2 := normSq_add_le_two (⟨1 - τ, 0⟩ * A r c) (⟨τ, 0⟩ * B r c)
    have hOneSubSq : normSq (⟨1 - τ, 0⟩ : Canonical) ≤ 1 := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      have hNonneg : 0 ≤ 1 - τ := sub_nonneg_direct hτ.2
      have hLe1 : 1 - τ ≤ 1 := by
        have h := add_le_add_direct (Basic.le_refl (1 - τ)) hτ.1
        rw [add_zero] at h; exact h.trans_eq (by ring1)
      change (1 - τ) * (1 - τ) + 0 * 0 ≤ 1
      rw [mul_zero, add_zero]
      exact (mul_le_mul_direct hLe1 hLe1 hNonneg (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1)
    have hTauSq : normSq (⟨τ, 0⟩ : Canonical) ≤ 1 := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      change τ * τ + 0 * 0 ≤ 1
      rw [mul_zero, add_zero]
      exact (mul_le_mul_direct hτ.2 hτ.2 hτ.1 (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1)
    have hA1 : normSq (⟨1 - τ, 0⟩ * A r c) ≤ Norm.matrix A := by
      rw [Gaussian.Norm.Basic.normSq_mul]
      exact (mul_le_mul_direct hOneSubSq (matEntryLe A r c) (Gaussian.Norm.Basic.normSq_nonneg _)
        (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul _)
    have hB1 : normSq (⟨τ, 0⟩ * B r c) ≤ Norm.matrix B := by
      rw [Gaussian.Norm.Basic.normSq_mul]
      exact (mul_le_mul_direct hTauSq (matEntryLe B r c) (Gaussian.Norm.Basic.normSq_nonneg _)
        (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul _)
    exact (h2.trans (add_le_add_direct
      (mul_le_mul_of_nonneg_left_direct hA1 (by decide : (0 : Rational) ≤ 2))
      (mul_le_mul_of_nonneg_left_direct hB1 (by decide : (0 : Rational) ≤ 2)))).trans_eq (by unfold matBound; ring1)
  have shiftDiff (M : SquareMatrix Canonical n) (s1 s2 : Rational) (r c : Fin n) :
      normSq (shifted M ⟨0, -s2⟩ r c - shifted M ⟨0, -s1⟩ r c) ≤ (s2 - s1) ^ 2 := by
    unfold shifted
    rw [SquareMatrix.add_apply, SquareMatrix.add_apply, scaleIdentity_apply, scaleIdentity_apply]
    by_cases hrc : r = c
    · rw [ite_eq_left hrc, ite_eq_left hrc]
      have hSub : (M r c + -(⟨0, -s2⟩ : Canonical)) - (M r c + -(⟨0, -s1⟩ : Canonical)) = ⟨0, s2 - s1⟩ := by
        apply Gaussian.Basic.ext
        · change ((M r c).re + (-0)) - ((M r c).re + (-0)) = 0; ring1
        · change ((M r c).im + (-(-s2))) - ((M r c).im + (-(-s1))) = s2 - s1; ring1
      rw [hSub, Gaussian.Norm.Basic.normSq_eq_canonical]
      have hEq : (0 : Rational) * 0 + (s2 - s1) * (s2 - s1) = (s2 - s1) ^ 2 := by ring1
      exact hEq.le
    · rw [ite_eq_right hrc, ite_eq_right hrc, add_zero, sub_self, Gaussian.Norm.Basic.normSq_zero]
      exact sq_nonneg_direct (s2 - s1)
  have hDeform := ClosedLoop.uniform_deformation_winding family sync floor lip floorPos lipNonneg (by
    intro u1 u2 hu1 hu2 hStep
    have h1Eq : hOf u1 = (1 - u1) * ε + u1 := by unfold hOf; rw [clampUnit_eq_self hu1]
    have h2Eq : hOf u2 = (1 - u2) * ε + u2 := by unfold hOf; rw [clampUnit_eq_self hu2]
    have h1Range : hMin ≤ hOf u1 ∧ hOf u1 ≤ hMax := by rw [h1Eq]; exact hRange u1 hu1
    have h2Range : hMin ≤ hOf u2 ∧ hOf u2 ≤ hMax := by rw [h2Eq]; exact hRange u2 hu2
    have h1Sq : (hOf u1) ^ 2 ≤ hMax ^ 2 := by
      rw [pow_two, pow_two]; exact mul_le_mul_direct h1Range.2 h1Range.2 (hMinPos.le.trans h1Range.1) hMaxPos.le
    have h2Sq : (hOf u2) ^ 2 ≤ hMax ^ 2 := by
      rw [pow_two, pow_two]; exact mul_le_mul_direct h2Range.2 h2Range.2 (hMinPos.le.trans h2Range.1) hMaxPos.le
    have hDiffSq : (hOf u2 - hOf u1) ^ 2 = (1 - ε) ^ 2 * (u2 - u1) ^ 2 := by rw [h1Eq, h2Eq]; ring1
    have h1Lower : floor ≤ ((hOf u1) ^ 2) ^ n := by
      have hMinSq : hMin ^ 2 ≤ (hOf u1) ^ 2 := by
        rw [pow_two, pow_two]; exact mul_le_mul_direct h1Range.1 h1Range.1 hMinPos.le (hMinPos.le.trans h1Range.1)
      exact (Basic.min_le_left floorH (min floorA floorB)).trans (pow_le_pow_direct (sq_nonneg_direct hMin) hMinSq n)
    have hStepVal : detDiffBound n entryBound * (hOf u2 - hOf u1) ^ 2 < floor := by
      rw [hDiffSq]
      exact (by unfold lip; ring1 : detDiffBound n entryBound * ((1 - ε) ^ 2 * (u2 - u1) ^ 2) =
        lip * (u2 - u1) ^ 2).trans_lt hStep
    have hAEntry : ∀ r c, normSq (A r c) ≤ 2 * matBound := fun r c => by
      have h2 : Norm.matrix A ≤ matBound := by
        unfold matBound; have := add_le_add_direct (Basic.le_refl (Norm.matrix A)) (Norm.matrix_nonnegative B)
        rwa [add_zero] at this
      have h3 : matBound ≤ 2 * matBound := by
        have := add_le_add_direct (Basic.le_refl matBound) matBoundNonneg
        rw [add_zero] at this; exact this.trans_eq (by ring1)
      exact ((matEntryLe A r c).trans h2).trans h3
    have hBEntry : ∀ r c, normSq (B r c) ≤ 2 * matBound := fun r c => by
      have h2 : Norm.matrix B ≤ matBound := by
        unfold matBound; have := add_le_add_direct (Norm.matrix_nonnegative A) (Basic.le_refl (Norm.matrix B))
        rwa [zero_add] at this
      have h3 : matBound ≤ 2 * matBound := by
        have := add_le_add_direct (Basic.le_refl matBound) matBoundNonneg
        rw [add_zero] at this; exact this.trans_eq (by ring1)
      exact ((matEntryLe B r c).trans h2).trans h3
    have sigSqLe : ∀ σ : Rational, (-1 : Rational) ≤ σ ∧ σ ≤ 1 → σ ^ 2 ≤ 1 := by
      intro σ hσ
      cases Basic.le_total 0 σ with
      | inl h0 =>
          rw [pow_two]; exact (mul_le_mul_direct hσ.2 hσ.2 h0 (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1)
      | inr h0 =>
          have hn : 0 ≤ -σ := by have := neg_le_neg_direct h0; rwa [_root_.neg_zero] at this
          have hl : -σ ≤ 1 := by have := neg_le_neg_direct hσ.1; rwa [neg_neg] at this
          exact (by ring1 : σ ^ 2 = (-σ) * (-σ)).trans_le
            ((mul_le_mul_direct hl hl hn (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1))
    apply SyncChains.normDom_rect4
    · intro τ hτ
      unfold scaledAffineBotEdge
      rw [detClearEdge_evalAt, detClearEdge_evalAt, eval_shiftPolyMatrix, eval_shiftPolyMatrix]
      have hDiff := scalarDeterminant_diff_normSq_le n _ _ entryBoundNonneg (sq_nonneg_direct (hOf u2 - hOf u1))
        (entryBoundAt _ (affEntryBound τ hτ) (-hOf u1) (by rw [show (-hOf u1) ^ 2 = (hOf u1) ^ 2 by ring1]; exact h1Sq))
        (entryBoundAt _ (affEntryBound τ hτ) (-hOf u2) (by rw [show (-hOf u2) ^ 2 = (hOf u2) ^ 2 by ring1]; exact h2Sq))
        (fun r c => by
          have h := shiftDiff (Evaluation.evalMatrix ⟨τ, 0⟩ (unitAffinePolyMatrix A B)) (-hOf u1) (-hOf u2) r c
          rwa [show (-hOf u2 - -hOf u1) ^ 2 = (hOf u2 - hOf u1) ^ 2 by ring1] at h)
      have hLow : floor ≤ normSq (scalarDeterminant n
          (shifted (Evaluation.evalMatrix ⟨τ, 0⟩ (unitAffinePolyMatrix A B)) ⟨0, -(-hOf u1)⟩)) :=
        h1Lower.trans (by
          have h := horizontal_det_lower (eval_unitAffinePolyMatrix_hermitian hA hB τ) (-hOf u1)
          rwa [show ((-hOf u1) ^ 2) ^ n = ((hOf u1) ^ 2) ^ n by rw [show (-hOf u1) ^ 2 = (hOf u1) ^ 2 by ring1]] at h)
      exact (hDiff.trans_lt hStepVal).trans_le hLow
    · intro σ hσ
      unfold scaledAffineRightEdge
      rw [detClearEdge_evalAt, detClearEdge_evalAt, eval_scaledVerticalPolyMatrix, eval_scaledVerticalPolyMatrix]
      have hSigSq := sigSqLe σ hσ
      have h1Sig : (hOf u1 * σ) ^ 2 ≤ hMax ^ 2 := by
        rw [show (hOf u1 * σ) ^ 2 = (hOf u1) ^ 2 * σ ^ 2 by ring1]
        exact (mul_le_mul_direct h1Sq hSigSq (sq_nonneg_direct σ) (sq_nonneg_direct hMax)).trans_eq (mul_one _)
      have h2Sig : (hOf u2 * σ) ^ 2 ≤ hMax ^ 2 := by
        rw [show (hOf u2 * σ) ^ 2 = (hOf u2) ^ 2 * σ ^ 2 by ring1]
        exact (mul_le_mul_direct h2Sq hSigSq (sq_nonneg_direct σ) (sq_nonneg_direct hMax)).trans_eq (mul_one _)
      have hDiff := scalarDeterminant_diff_normSq_le n _ _ entryBoundNonneg (sq_nonneg_direct (hOf u2 - hOf u1))
        (entryBoundAt B hBEntry (hOf u1 * σ) h1Sig) (entryBoundAt B hBEntry (hOf u2 * σ) h2Sig)
        (fun r c => by
          have h := shiftDiff B (hOf u1 * σ) (hOf u2 * σ) r c
          rw [show (hOf u2 * σ - hOf u1 * σ) ^ 2 = (hOf u2 - hOf u1) ^ 2 * σ ^ 2 by ring1] at h
          exact h.trans ((mul_le_mul_of_nonneg_left_direct hSigSq
            (sq_nonneg_direct (hOf u2 - hOf u1))).trans_eq (mul_one _)))
      have hLow : floor ≤ normSq (scalarDeterminant n (shifted B ⟨0, -(hOf u1 * σ)⟩)) :=
        ((Basic.min_le_right floorH (min floorA floorB)).trans (Basic.min_le_right floorA floorB)).trans
          (verticalCap_det_lower hB gBPos gapB (hOf u1 * σ))
      exact (hDiff.trans_lt hStepVal).trans_le hLow
    · intro τ hτ
      unfold scaledAffineTopEdge
      rw [detClearEdge_evalAt, detClearEdge_evalAt, eval_shiftPolyMatrix, eval_shiftPolyMatrix]
      have hDiff := scalarDeterminant_diff_normSq_le n _ _ entryBoundNonneg (sq_nonneg_direct (hOf u2 - hOf u1))
        (entryBoundAt _ (affEntryBound τ hτ) (hOf u1) h1Sq) (entryBoundAt _ (affEntryBound τ hτ) (hOf u2) h2Sq)
        (shiftDiff (Evaluation.evalMatrix ⟨τ, 0⟩ (unitAffinePolyMatrix A B)) (hOf u1) (hOf u2))
      have hLow : floor ≤ normSq (scalarDeterminant n
          (shifted (Evaluation.evalMatrix ⟨τ, 0⟩ (unitAffinePolyMatrix A B)) ⟨0, -(hOf u1)⟩)) :=
        h1Lower.trans (horizontal_det_lower (eval_unitAffinePolyMatrix_hermitian hA hB τ) (hOf u1))
      exact (hDiff.trans_lt hStepVal).trans_le hLow
    · intro σ hσ
      unfold scaledAffineLeftEdge
      rw [detClearEdge_evalAt, detClearEdge_evalAt, eval_scaledVerticalPolyMatrix, eval_scaledVerticalPolyMatrix]
      have hSigSq := sigSqLe σ hσ
      have h1Sig : (hOf u1 * σ) ^ 2 ≤ hMax ^ 2 := by
        rw [show (hOf u1 * σ) ^ 2 = (hOf u1) ^ 2 * σ ^ 2 by ring1]
        exact (mul_le_mul_direct h1Sq hSigSq (sq_nonneg_direct σ) (sq_nonneg_direct hMax)).trans_eq (mul_one _)
      have h2Sig : (hOf u2 * σ) ^ 2 ≤ hMax ^ 2 := by
        rw [show (hOf u2 * σ) ^ 2 = (hOf u2) ^ 2 * σ ^ 2 by ring1]
        exact (mul_le_mul_direct h2Sq hSigSq (sq_nonneg_direct σ) (sq_nonneg_direct hMax)).trans_eq (mul_one _)
      have hDiff := scalarDeterminant_diff_normSq_le n _ _ entryBoundNonneg (sq_nonneg_direct (hOf u2 - hOf u1))
        (entryBoundAt A hAEntry (hOf u1 * σ) h1Sig) (entryBoundAt A hAEntry (hOf u2 * σ) h2Sig)
        (fun r c => by
          have h := shiftDiff A (hOf u1 * σ) (hOf u2 * σ) r c
          rw [show (hOf u2 * σ - hOf u1 * σ) ^ 2 = (hOf u2 - hOf u1) ^ 2 * σ ^ 2 by ring1] at h
          exact h.trans ((mul_le_mul_of_nonneg_left_direct hSigSq
            (sq_nonneg_direct (hOf u2 - hOf u1))).trans_eq (mul_one _)))
      have hLow : floor ≤ normSq (scalarDeterminant n (shifted A ⟨0, -(hOf u1 * σ)⟩)) :=
        ((Basic.min_le_right floorH (min floorA floorB)).trans (Basic.min_le_left floorA floorB)).trans
          (verticalCap_det_lower hA gAPos gapA (hOf u1 * σ))
      exact (hDiff.trans_lt hStepVal).trans_le hLow)
  have hOf0 : hOf 0 = ε := by
    unfold hOf; rw [clampUnit_eq_self ⟨Basic.le_refl 0, by decide⟩]; ring1
  have hOf1 : hOf 1 = 1 := by
    unfold hOf; rw [clampUnit_eq_self ⟨by decide, Basic.le_refl 1⟩]; ring1
  have h0Eq : (family 0).winding = (scaledAffineLoop A B hA hB gA gB gAPos gBPos gapA gapB ε εPos).winding := by
    apply ClosedLoop.evalEq_winding
      (syncScaledAffineLoop A B A B hA hB hA hB gA gB gA gB gAPos gBPos gAPos gBPos
        gapA gapB gapA gapB (hOf 0) ε (hOfPos 0) εPos)
    unfold syncScaledAffineLoop
    apply SyncChains.evalEq_rect4
    · intro t; unfold scaledAffineBotEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
        detClearEdge_imagPart, detClearEdge_imagPart, hOf0]; exact ⟨rfl, rfl⟩
    · intro t; unfold scaledAffineRightEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
        detClearEdge_imagPart, detClearEdge_imagPart, hOf0]; exact ⟨rfl, rfl⟩
    · intro t; unfold scaledAffineTopEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
        detClearEdge_imagPart, detClearEdge_imagPart, hOf0]; exact ⟨rfl, rfl⟩
    · intro t; unfold scaledAffineLeftEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
        detClearEdge_imagPart, detClearEdge_imagPart, hOf0]; exact ⟨rfl, rfl⟩
  have h1Eq : (family 1).winding = (affineLoop A B hA hB gA gB gAPos gBPos gapA gapB).winding := by
    apply ClosedLoop.evalEq_winding
      (syncScaledAffineLoop A B A B hA hB hA hB gA gB gA gB gAPos gBPos gAPos gBPos
        gapA gapB gapA gapB (hOf 1) 1 (hOfPos 1) (by decide))
    unfold syncScaledAffineLoop
    apply SyncChains.evalEq_rect4
    · intro t; unfold scaledAffineBotEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
        detClearEdge_imagPart, detClearEdge_imagPart, hOf1]; exact ⟨rfl, rfl⟩
    · intro t; unfold scaledAffineRightEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
        detClearEdge_imagPart, detClearEdge_imagPart, hOf1]; exact ⟨rfl, rfl⟩
    · intro t; unfold scaledAffineTopEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
        detClearEdge_imagPart, detClearEdge_imagPart, hOf1]; exact ⟨rfl, rfl⟩
    · intro t; unfold scaledAffineLeftEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
        detClearEdge_imagPart, detClearEdge_imagPart, hOf1]; exact ⟨rfl, rfl⟩
  exact h0Eq.symm.trans (hDeform.symm.trans h1Eq)

/-! ## Piecewise linear homotopy from `suspensionLoop` to `affineLoop` -/

/-- Linearly blend a Hermitian piece with the affine interpolant `affinePolyMatrix A B a b` at parameter `u`. -/
@[expose] def blendPiece {n : Nat} (piece : RawPiece n) (A B : SquareMatrix Canonical n)
    (a b u : Rational) : RawPiece n where
  start := piece.start
  stop := piece.stop
  entries := matrixOfFn fun r c =>
    DensePolynomial.scale (⟨1 - u, 0⟩ : Canonical) (piece.entries r c) +
      DensePolynomial.scale (⟨u, 0⟩ : Canonical) (affinePolyMatrix A B a b r c)

/-- Evaluating `blendPiece` at real `t` gives `(1 - u) P(t) + u H_aff(t)`. -/
theorem eval_blendPiece {n : Nat} (piece : RawPiece n) (A B : SquareMatrix Canonical n)
    (a b u t : Rational) (r c : Fin n) :
    (blendPiece piece A B a b u).eval t r c =
      ⟨1 - u, 0⟩ * piece.eval t r c +
        ⟨u, 0⟩ * Evaluation.evalMatrix ⟨t, 0⟩ (affinePolyMatrix A B a b) r c := by
  unfold blendPiece RawPiece.eval
  rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, DensePolynomial.eval_add,
    DensePolynomial.eval_scale, DensePolynomial.eval_scale,
    Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]

/-- Blending a Hermitian piece with the Hermitian affine matrix remains coefficientwise Hermitian. -/
theorem blendPiece_hermitian {n : Nat} (piece : RawPiece n) (hHerm : CoefficientHermitian piece)
    {A B : SquareMatrix Canonical n} (hA : IsHermitian A) (hB : IsHermitian B)
    (a b u : Rational) :
    CoefficientHermitian (blendPiece piece A B a b u) := by
  intro r c
  have hAff := affinePolyMatrix_hermitian hA hB a b piece.start piece.stop r c
  have h1 := hHerm r c
  apply gaussian_normalized_eq_of_eval_eq (DensePolynomial.normalize_normalize _)
    (DensePolynomial.normalize_normalize _)
  intro z
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize]
  unfold blendPiece
  dsimp only
  rw [matrixOfFn_apply, matrixOfFn_apply]
  have hConjReal (x : Rational) : conj (⟨x, 0⟩ : Canonical) = ⟨x, 0⟩ := by
    apply Gaussian.Basic.ext <;> [rfl; exact neg_zero]
  rw [Conjugate.eval, DensePolynomial.eval_add, DensePolynomial.eval_add,
    DensePolynomial.eval_scale, DensePolynomial.eval_scale,
    DensePolynomial.eval_scale, DensePolynomial.eval_scale]
  change _ = conj (_ + _)
  rw [Gaussian.Basic.conj_add, Gaussian.Basic.conj_mul, Gaussian.Basic.conj_mul, hConjReal, hConjReal]
  have hP : (piece.entries r c).eval z = conj ((piece.entries c r).eval (conj z)) := by
    have := congrArg (fun p : DensePolynomial Canonical => p.eval z) h1
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, Conjugate.eval] at this
    exact this
  have hQ : (affinePolyMatrix A B a b r c).eval z =
      conj ((affinePolyMatrix A B a b c r).eval (conj z)) := by
    have := congrArg (fun p : DensePolynomial Canonical => p.eval z) hAff
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, Conjugate.eval] at this
    exact this
  rw [hP, hQ]
  rfl

/-- Blend every piece of a checked chain with `affinePolyMatrix A B a b` at parameter `u`. -/
@[expose] def blendChainPieces {n : Nat} (A B : SquareMatrix Canonical n) (a b u : Rational) :
    List (RawPiece n) → List (RawPiece n)
  | [] => []
  | p :: ps => blendPiece p A B a b u :: blendChainPieces A B a b u ps

/-- Blending preserves a checked chain when `A` and `B` are Hermitian. -/
def blendChain {n : Nat} (A B : SquareMatrix Canonical n)
    (hA : IsHermitian A) (hB : IsHermitian B) (a b u : Rational) :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → (chain : Chain (piece :: tail)) →
    Chain (blendPiece piece A B a b u :: blendChainPieces A B a b u tail)
  | piece, [], .single hOrd hHerm =>
      .single hOrd (blendPiece_hermitian piece hHerm hA hB a b u)
  | piece, next :: rest, .cons hOrd hHerm hBounds hEntries tailChain =>
      .cons hOrd (blendPiece_hermitian piece hHerm hA hB a b u) hBounds
        (fun r c => by
          change (blendPiece piece A B a b u).eval piece.stop r c =
            (blendPiece next A B a b u).eval next.start r c
          rw [eval_blendPiece, eval_blendPiece, hEntries r c, hBounds])
        (blendChain A B hA hB a b u tailChain)

/-- The last piece of `blendChain` is the blended last piece of `chain`. -/
theorem blendChain_lastPiece {n : Nat} (A B : SquareMatrix Canonical n)
    (hA : IsHermitian A) (hB : IsHermitian B) (a b u : Rational) :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → (chain : Chain (piece :: tail)) →
    (blendChain A B hA hB a b u chain).lastPiece = blendPiece chain.lastPiece A B a b u
  | _, [], .single _ _ => rfl
  | _, _ :: _, .cons _ _ _ _ rest => blendChain_lastPiece A B hA hB a b u rest

/-- Maximum entry quadrance bound across all pieces of a chain (and the affine matrix). -/
private def chainEntryBound {n : Nat} (A B : SquareMatrix Canonical n) (a b : Rational) :
    List (RawPiece n) → Rational
  | [] => 0
  | p :: ps =>
      sumFin (fun r : Fin n => sumFin (fun c : Fin n =>
        polyNormBoundOn (p.entries r c) p.start p.stop +
          polyNormBoundOn (affinePolyMatrix A B a b r c) p.start p.stop)) +
        chainEntryBound A B a b ps

private theorem chainEntryBound_nonneg {n : Nat} (A B : SquareMatrix Canonical n) (a b : Rational) :
    ∀ ps : List (RawPiece n), 0 ≤ chainEntryBound A B a b ps
  | [] => Basic.le_refl 0
  | _ :: ps =>
      addNonneg
        (weight_sum_nonnegative _ (fun _ => weight_sum_nonnegative _ (fun _ =>
          addNonneg (polyNormBoundOn_nonneg _ _ _) (polyNormBoundOn_nonneg _ _ _))))
        (chainEntryBound_nonneg A B a b ps)

/-- Two piece lists share the same parameter mesh when piece bounds match pairwise. -/
@[expose] def SameMesh {n : Nat} : List (RawPiece n) → List (RawPiece n) → Prop
  | [], [] => True
  | p1 :: r1, p2 :: r2 => p1.start = p2.start ∧ p1.stop = p2.stop ∧ SameMesh r1 r2
  | _, _ => False

/-- Blending preserves the parameter mesh of a piece list. -/
theorem sameMesh_blend {n : Nat} (A B : SquareMatrix Canonical n) (a b u1 u2 : Rational) :
    ∀ ps : List (RawPiece n), SameMesh (blendChainPieces A B a b u1 ps) (blendChainPieces A B a b u2 ps)
  | [] => True.intro
  | _ :: rest => ⟨rfl, rfl, sameMesh_blend A B a b u1 u2 rest⟩

/-- Synchronize two bottom chains on matching parameter meshes (without unfolding Hermitian proofs). -/
def syncBottomChain {n : Nat} (s : Rational) (sNe : s ≠ 0) :
    {p1 p2 : RawPiece n} → {t1 t2 : List (RawPiece n)} →
    (c1 : Chain (p1 :: t1)) → (c2 : Chain (p2 :: t2)) →
    SameMesh (p1 :: t1) (p2 :: t2) →
    SyncChains (bottomChain s sNe c1) (bottomChain s sNe c2)
  | _, _, [], [], .single hO1 hH1, .single hO2 hH2, ⟨hStart, hStop, _⟩ =>
      .cons
        ((pieceHorizontalEdge_lower _ hO1 hH1 s sNe true).trans
          (hStart.trans (pieceHorizontalEdge_lower _ hO2 hH2 s sNe true).symm))
        ((pieceHorizontalEdge_upper _ hO1 hH1 s sNe true).trans
          (hStop.trans (pieceHorizontalEdge_upper _ hO2 hH2 s sNe true).symm))
        ((pieceHorizontalEdge_forward _ hO1 hH1 s sNe true).trans
          (pieceHorizontalEdge_forward _ hO2 hH2 s sNe true).symm)
        (SyncChains.castStop _ _ (.nil _ _))
  | _, _, _ :: _, _ :: _, .cons hO1 hH1 _ _ r1, .cons hO2 hH2 _ _ r2, ⟨hStart, hStop, hRest⟩ =>
      .cons
        ((pieceHorizontalEdge_lower _ hO1 hH1 s sNe true).trans
          (hStart.trans (pieceHorizontalEdge_lower _ hO2 hH2 s sNe true).symm))
        ((pieceHorizontalEdge_upper _ hO1 hH1 s sNe true).trans
          (hStop.trans (pieceHorizontalEdge_upper _ hO2 hH2 s sNe true).symm))
        ((pieceHorizontalEdge_forward _ hO1 hH1 s sNe true).trans
          (pieceHorizontalEdge_forward _ hO2 hH2 s sNe true).symm)
        (SyncChains.castStart _ _ (syncBottomChain s sNe r1 r2 hRest))
  | _, _, [], _ :: _, .single _ _, .cons _ _ _ _ _, ⟨_, _, hFalse⟩ => False.elim hFalse
  | _, _, _ :: _, [], .cons _ _ _ _ _, .single _ _, ⟨_, _, hFalse⟩ => False.elim hFalse

/-- Synchronize two suspension loops on matching parameter meshes and common height `ε > 0`. -/
def syncSuspensionLoop {n : Nat}
    {p1 p2 : RawPiece n} {t1 t2 : List (RawPiece n)}
    (c1 : Chain (p1 :: t1)) (c2 : Chain (p2 :: t2))
    (mesh : SameMesh (p1 :: t1) (p2 :: t2))
    (gA1 gB1 gA2 gB2 : Rational) (gA1Pos : 0 < gA1) (gB1Pos : 0 < gB1)
    (gA2Pos : 0 < gA2) (gB2Pos : 0 < gB2)
    (gapA1 : _) (gapB1 : _) (gapA2 : _) (gapB2 : _)
    (ε : Rational) (εPos : 0 < ε) :
    SyncChains
      (suspensionLoop c1 gA1 gB1 gA1Pos gB1Pos gapA1 gapB1 ε εPos).chain
      (suspensionLoop c2 gA2 gB2 gA2Pos gB2Pos gapA2 gapB2 ε εPos).chain :=
  let negENe : -ε ≠ 0 := by
    intro h; have h0 : ε = 0 := by have := congrArg Neg.neg h; rwa [neg_neg, _root_.neg_zero] at this
    exact εPos.ne.symm h0
  (syncBottomChain (-ε) negENe c1 c2 mesh).append
    (.cons
      ((verticalCapEdge_lower _ _ _ _ _ _ _ _).trans (verticalCapEdge_lower _ _ _ _ _ _ _ _).symm)
      ((verticalCapEdge_upper _ _ _ _ _ _ _ _).trans (verticalCapEdge_upper _ _ _ _ _ _ _ _).symm)
      ((verticalCapEdge_forward _ _ _ _ _ _ _ _).trans (verticalCapEdge_forward _ _ _ _ _ _ _ _).symm)
      (SyncChains.castStart _ _
        ((syncBottomChain ε εPos.ne.symm c1 c2 mesh).reverse.append
          (.cons
            ((verticalCapEdge_lower _ _ _ _ _ _ _ _).trans (verticalCapEdge_lower _ _ _ _ _ _ _ _).symm)
            ((verticalCapEdge_upper _ _ _ _ _ _ _ _).trans (verticalCapEdge_upper _ _ _ _ _ _ _ _).symm)
            ((verticalCapEdge_forward _ _ _ _ _ _ _ _).trans (verticalCapEdge_forward _ _ _ _ _ _ _ _).symm)
            (SyncChains.castStop _ _ (.nil _ _))))))

/-- Pointwise norm-dominance along `syncBottomChain` follows from piece-by-piece determinant dominance. -/
theorem normDom_syncBottomChain {n : Nat} (s : Rational) (sNe : s ≠ 0) :
    {p1 p2 : RawPiece n} → {t1 t2 : List (RawPiece n)} →
    (c1 : Chain (p1 :: t1)) → (c2 : Chain (p2 :: t2)) →
    (mesh : SameMesh (p1 :: t1) (p2 :: t2)) →
    (pieceDom : ∀ (q1 q2 : RawPiece n), (q1, q2) ∈ (p1 :: t1).zip (p2 :: t2) →
      ∀ t : Rational, q1.start ≤ t ∧ t ≤ q1.stop →
        normSq (scalarDeterminant n (shifted (q2.eval t) ⟨0, -s⟩) -
          scalarDeterminant n (shifted (q1.eval t) ⟨0, -s⟩)) <
        normSq (scalarDeterminant n (shifted (q1.eval t) ⟨0, -s⟩))) →
    (syncBottomChain s sNe c1 c2 mesh).NormDom
  | p1, p2, [], [], .single hO1 hH1, .single hO2 hH2, ⟨hStart, hStop, _⟩, pieceDom => by
      refine ⟨?_, SyncChains.normDom_castStop _ _ (.nil _ _) True.intro⟩
      intro t ht
      rw [pieceHorizontalEdge_lower, pieceHorizontalEdge_upper] at ht
      rw [pieceHorizontalEdge_evalAt, pieceHorizontalEdge_evalAt]
      exact pieceDom p1 p2 List.mem_cons_self t ht
  | p1, p2, n1 :: r1, n2 :: r2, .cons hO1 hH1 _ _ t1, .cons hO2 hH2 _ _ t2, ⟨hStart, hStop, hRest⟩, pieceDom => by
      refine ⟨?_, SyncChains.normDom_castStart _ _ _
        (normDom_syncBottomChain s sNe t1 t2 hRest (fun q1 q2 hMem =>
          pieceDom q1 q2 (List.mem_cons_of_mem _ hMem)))⟩
      intro t ht
      rw [pieceHorizontalEdge_lower, pieceHorizontalEdge_upper] at ht
      rw [pieceHorizontalEdge_evalAt, pieceHorizontalEdge_evalAt]
      exact pieceDom p1 p2 (List.mem_cons_self) t ht
  | _, _, [], _ :: _, .single _ _, .cons _ _ _ _ _, ⟨_, _, hFalse⟩, _ => False.elim hFalse
  | _, _, _ :: _, [], .cons _ _ _ _ _, .single _ _, ⟨_, _, hFalse⟩, _ => False.elim hFalse

/-- Raw index of `bottomChain` for an affine chain collapses to a single edge on `[a, b]` by `cauchyIndex2_add`. -/
private theorem bottomChain_affine_rawIndex {n : Nat} (A B : SquareMatrix Canonical n)
    (hA : IsHermitian A) (hB : IsHermitian B) (a b s : Rational) (sNe : s ≠ 0) :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → (chain : Chain (piece :: tail)) →
    (bottomChain s sNe (blendChain A B hA hB a b 1 chain)).rawIndex =
      Basic.Sturm.cauchyIndex2
        (realPart (Determinant.determinant n (shiftPolyMatrix (affinePolyMatrix A B a b) ⟨0, s⟩)))
        (imagPart (Determinant.determinant n (shiftPolyMatrix (affinePolyMatrix A B a b) ⟨0, s⟩)))
        piece.start chain.lastPiece.stop
  | piece, [], .single hOrd hHerm => by
      have blendOrder : (blendPiece piece A B a b 1).start < (blendPiece piece A B a b 1).stop := hOrd
      have blendHermitian := blendPiece_hermitian piece hHerm hA hB a b 1
      let edge := pieceHorizontalEdge (blendPiece piece A B a b 1) blendOrder blendHermitian s sNe true
      have stop : edge.stopVal =
          scalarDeterminant n (shifted ((blendPiece piece A B a b 1).eval piece.stop) ⟨0, -s⟩) :=
        pieceHorizontalEdge_evalAt _ blendOrder blendHermitian s sNe true piece.stop
      change edge.rawIndex + (ClearChain.transportStop stop (.nil edge.stopVal)).rawIndex = _
      rw [ClearChain.rawIndex_transportStop_eq]
      change (pieceHorizontalEdge (blendPiece piece A B a b 1) blendOrder _ s sNe true).rawIndex + 0 = _
      rw [add_zero]
      unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
      rw [pieceHorizontalEdge_forward, ite_eq_left rfl, ite_eq_left rfl,
        pieceHorizontalEdge_lower, pieceHorizontalEdge_upper,
        pieceHorizontalEdge_realPart, pieceHorizontalEdge_imagPart]
      apply Basic.cauchyIndex2_eq_of_eval_eq
      · intro t
        rw [eval_realPart, eval_realPart, Determinant.eval_determinant, Determinant.eval_determinant]
        change (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).re =
          (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).re
        rw [eval_shiftPolyMatrix, eval_shiftPolyMatrix]
        apply congrArg Canonical.re; apply congrArg (scalarDeterminant n)
        apply congrArg (fun M => shifted M ⟨0, -s⟩); apply SquareMatrix.matrix_ext; intro r c
        change (blendPiece piece A B a b 1).eval t r c = _
        rw [eval_blendPiece, sub_self]
        change 0 * _ + 1 * _ = _; ring1
      · intro t
        rw [eval_imagPart, eval_imagPart, Determinant.eval_determinant, Determinant.eval_determinant]
        change (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).im =
          (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).im
        rw [eval_shiftPolyMatrix, eval_shiftPolyMatrix]
        apply congrArg Canonical.im; apply congrArg (scalarDeterminant n)
        apply congrArg (fun M => shifted M ⟨0, -s⟩); apply SquareMatrix.matrix_ext; intro r c
        change (blendPiece piece A B a b 1).eval t r c = _
        rw [eval_blendPiece, sub_self]
        change 0 * _ + 1 * _ = _; ring1
  | piece, next :: rest, .cons hOrd hHerm hBounds hEntries tailChain => by
      have blendOrder : (blendPiece piece A B a b 1).start < (blendPiece piece A B a b 1).stop := hOrd
      have ih := bottomChain_affine_rawIndex A B hA hB a b s sNe tailChain
      change (pieceHorizontalEdge (blendPiece piece A B a b 1) blendOrder _ s sNe true).rawIndex +
        (ClearChain.transportStart _ (bottomChain s sNe (blendChain A B hA hB a b 1 tailChain))).rawIndex = _
      rw [ClearChain.rawIndex_transportStart, ih]
      have headEq : (pieceHorizontalEdge (blendPiece piece A B a b 1) blendOrder
          (blendPiece_hermitian piece hHerm hA hB a b 1) s sNe true).rawIndex =
          Basic.Sturm.cauchyIndex2
            (realPart (Determinant.determinant n (shiftPolyMatrix (affinePolyMatrix A B a b) ⟨0, s⟩)))
            (imagPart (Determinant.determinant n (shiftPolyMatrix (affinePolyMatrix A B a b) ⟨0, s⟩)))
            piece.start piece.stop := by
        unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
        rw [pieceHorizontalEdge_forward, ite_eq_left rfl, ite_eq_left rfl,
          pieceHorizontalEdge_lower, pieceHorizontalEdge_upper,
          pieceHorizontalEdge_realPart, pieceHorizontalEdge_imagPart]
        apply Basic.cauchyIndex2_eq_of_eval_eq
        · intro t
          rw [eval_realPart, eval_realPart, Determinant.eval_determinant, Determinant.eval_determinant]
          change (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).re =
            (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).re
          rw [eval_shiftPolyMatrix, eval_shiftPolyMatrix]
          apply congrArg Canonical.re; apply congrArg (scalarDeterminant n)
          apply congrArg (fun M => shifted M ⟨0, -s⟩); apply SquareMatrix.matrix_ext; intro r c
          change (blendPiece piece A B a b 1).eval t r c = _
          rw [eval_blendPiece, sub_self]
          change 0 * _ + 1 * _ = _; ring1
        · intro t
          rw [eval_imagPart, eval_imagPart, Determinant.eval_determinant, Determinant.eval_determinant]
          change (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).im =
            (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).im
          rw [eval_shiftPolyMatrix, eval_shiftPolyMatrix]
          apply congrArg Canonical.im; apply congrArg (scalarDeterminant n)
          apply congrArg (fun M => shifted M ⟨0, -s⟩); apply SquareMatrix.matrix_ext; intro r c
          change (blendPiece piece A B a b 1).eval t r c = _
          rw [eval_blendPiece, sub_self]
          change 0 * _ + 1 * _ = _; ring1
      rw [headEq, ← hBounds]
      exact (Basic.cauchyIndex2_add _ _ piece.start piece.stop tailChain.lastPiece.stop).symm

/-- Membership in zipped blended piece lists recovers the original Hermitian piece and its bound. -/
private theorem zipBlendMem {n : Nat} (A B : SquareMatrix Canonical n) (a b B0 u1 u2 : Rational) :
    {p : RawPiece n} → {ps : List (RawPiece n)} →
    (ch : Chain (p :: ps)) → chainEntryBound A B a b (p :: ps) ≤ B0 →
    ∀ (q1 q2 : RawPiece n),
      (q1, q2) ∈ (blendChainPieces A B a b u1 (p :: ps)).zip (blendChainPieces A B a b u2 (p :: ps)) →
      ∃ (q : RawPiece n), CoefficientHermitian q ∧
        q1 = blendPiece q A B a b u1 ∧ q2 = blendPiece q A B a b u2 ∧
        sumFin (fun r : Fin n => sumFin (fun c : Fin n =>
          polyNormBoundOn (q.entries r c) q.start q.stop +
            polyNormBoundOn (affinePolyMatrix A B a b r c) q.start q.stop)) ≤ B0
  | q, [], .single _ hQ, hBound, _, _, hMem => by
      cases hMem with
      | head =>
          refine ⟨q, hQ, rfl, rfl, ?_⟩
          unfold chainEntryBound at hBound
          change _ + 0 ≤ B0 at hBound
          rwa [add_zero] at hBound
      | tail _ hEmpty => cases hEmpty
  | q, next :: rest, .cons _ hQ _ _ tailCh, hBound, q1, q2, hMem => by
      cases hMem with
      | head =>
          refine ⟨q, hQ, rfl, rfl, ?_⟩
          unfold chainEntryBound at hBound
          have h1 := add_le_add_direct
            (Basic.le_refl (sumFin fun r : Fin n => sumFin fun c : Fin n =>
              polyNormBoundOn (q.entries r c) q.start q.stop +
                polyNormBoundOn (affinePolyMatrix A B a b r c) q.start q.stop))
            (chainEntryBound_nonneg A B a b (next :: rest))
          rw [add_zero] at h1; exact h1.trans hBound
      | tail _ hTailMem =>
          have hTailBound : chainEntryBound A B a b (next :: rest) ≤ B0 := by
            unfold chainEntryBound at hBound
            have h1 := add_le_add_direct
              (weight_sum_nonnegative
                (fun r : Fin n => sumFin fun c : Fin n =>
                  polyNormBoundOn (q.entries r c) q.start q.stop +
                    polyNormBoundOn (affinePolyMatrix A B a b r c) q.start q.stop)
                (fun r => weight_sum_nonnegative
                  (fun c : Fin n =>
                    polyNormBoundOn (q.entries r c) q.start q.stop +
                      polyNormBoundOn (affinePolyMatrix A B a b r c) q.start q.stop)
                  (fun c => addNonneg (polyNormBoundOn_nonneg _ _ _) (polyNormBoundOn_nonneg _ _ _))))
              (Basic.le_refl (chainEntryBound A B a b (next :: rest)))
            rw [zero_add] at h1; exact h1.trans hBound
          exact zipBlendMem A B a b B0 u1 u2 tailCh hTailBound q1 q2 hTailMem

/-- Blending at `u = 0` preserves the raw Cauchy index of `bottomChain`. -/
private theorem bottomChain_blend0_rawIndex {n : Nat} (A B : SquareMatrix Canonical n)
    (hA : IsHermitian A) (hB : IsHermitian B) (a b s : Rational) (sNe : s ≠ 0) :
    {p : RawPiece n} → {ps : List (RawPiece n)} → (ch : Chain (p :: ps)) →
    (bottomChain s sNe (blendChain A B hA hB a b 0 ch)).rawIndex = (bottomChain s sNe ch).rawIndex
  | q, [], .single hOrd hQ => by
      have blendOrder : (blendPiece q A B a b 0).start < (blendPiece q A B a b 0).stop := hOrd
      have blendHermitian := blendPiece_hermitian q hQ hA hB a b 0
      let blended := pieceHorizontalEdge (blendPiece q A B a b 0) blendOrder blendHermitian s sNe true
      have stop : blended.stopVal =
          scalarDeterminant n (shifted ((blendPiece q A B a b 0).eval q.stop) ⟨0, -s⟩) :=
        pieceHorizontalEdge_evalAt _ blendOrder blendHermitian s sNe true q.stop
      let original := pieceHorizontalEdge q hOrd hQ s sNe true
      have originalStop : original.stopVal = scalarDeterminant n (shifted (q.eval q.stop) ⟨0, -s⟩) :=
        pieceHorizontalEdge_evalAt q hOrd hQ s sNe true q.stop
      change blended.rawIndex + (ClearChain.transportStop stop (.nil blended.stopVal)).rawIndex =
        original.rawIndex + (ClearChain.transportStop originalStop (.nil original.stopVal)).rawIndex
      rw [ClearChain.rawIndex_transportStop_eq, ClearChain.rawIndex_transportStop_eq]
      change (pieceHorizontalEdge (blendPiece q A B a b 0) blendOrder _ s sNe true).rawIndex + 0 =
        (pieceHorizontalEdge q hOrd hQ s sNe true).rawIndex + 0
      rw [add_zero, add_zero]
      unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
      rw [pieceHorizontalEdge_forward, pieceHorizontalEdge_forward, ite_eq_left rfl, ite_eq_left rfl,
        pieceHorizontalEdge_lower, pieceHorizontalEdge_upper,
        pieceHorizontalEdge_lower, pieceHorizontalEdge_upper,
        pieceHorizontalEdge_realPart, pieceHorizontalEdge_imagPart,
        pieceHorizontalEdge_realPart, pieceHorizontalEdge_imagPart]
      apply Basic.cauchyIndex2_eq_of_eval_eq
      · intro t
        rw [eval_realPart, eval_realPart, Determinant.eval_determinant, Determinant.eval_determinant]
        change (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).re =
          (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).re
        rw [eval_shiftPolyMatrix, eval_shiftPolyMatrix]
        apply congrArg Canonical.re; apply congrArg (scalarDeterminant n)
        apply congrArg (fun M => shifted M ⟨0, -s⟩); apply SquareMatrix.matrix_ext; intro r c
        change (blendPiece q A B a b 0).eval t r c = q.eval t r c
        rw [eval_blendPiece, show (1 : Rational) - 0 = 1 by decide]
        change 1 * _ + 0 * _ = _; ring1
      · intro t
        rw [eval_imagPart, eval_imagPart, Determinant.eval_determinant, Determinant.eval_determinant]
        change (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).im =
          (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).im
        rw [eval_shiftPolyMatrix, eval_shiftPolyMatrix]
        apply congrArg Canonical.im; apply congrArg (scalarDeterminant n)
        apply congrArg (fun M => shifted M ⟨0, -s⟩); apply SquareMatrix.matrix_ext; intro r c
        change (blendPiece q A B a b 0).eval t r c = q.eval t r c
        rw [eval_blendPiece, show (1 : Rational) - 0 = 1 by decide]
        change 1 * _ + 0 * _ = _; ring1
  | q, next :: rest, .cons hOrd hQ _ _ tailCh => by
      have blendOrder : (blendPiece q A B a b 0).start < (blendPiece q A B a b 0).stop := hOrd
      change (pieceHorizontalEdge (blendPiece q A B a b 0) blendOrder _ s sNe true).rawIndex +
        (ClearChain.transportStart _ (bottomChain s sNe (blendChain A B hA hB a b 0 tailCh))).rawIndex =
        (pieceHorizontalEdge q hOrd hQ s sNe true).rawIndex +
        (ClearChain.transportStart _ (bottomChain s sNe tailCh)).rawIndex
      rw [ClearChain.rawIndex_transportStart, ClearChain.rawIndex_transportStart,
        bottomChain_blend0_rawIndex A B hA hB a b s sNe tailCh]
      apply congrArg (fun v : Int => v + (bottomChain s sNe tailCh).rawIndex)
      unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
      rw [pieceHorizontalEdge_forward, pieceHorizontalEdge_forward, ite_eq_left rfl, ite_eq_left rfl,
        pieceHorizontalEdge_lower, pieceHorizontalEdge_upper,
        pieceHorizontalEdge_lower, pieceHorizontalEdge_upper,
        pieceHorizontalEdge_realPart, pieceHorizontalEdge_imagPart,
        pieceHorizontalEdge_realPart, pieceHorizontalEdge_imagPart]
      apply Basic.cauchyIndex2_eq_of_eval_eq
      · intro t
        rw [eval_realPart, eval_realPart, Determinant.eval_determinant, Determinant.eval_determinant]
        change (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).re =
          (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).re
        rw [eval_shiftPolyMatrix, eval_shiftPolyMatrix]
        apply congrArg Canonical.re; apply congrArg (scalarDeterminant n)
        apply congrArg (fun M => shifted M ⟨0, -s⟩); apply SquareMatrix.matrix_ext; intro r c
        change (blendPiece q A B a b 0).eval t r c = q.eval t r c
        rw [eval_blendPiece, show (1 : Rational) - 0 = 1 by decide]
        change 1 * _ + 0 * _ = _; ring1
      · intro t
        rw [eval_imagPart, eval_imagPart, Determinant.eval_determinant, Determinant.eval_determinant]
        change (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).im =
          (scalarDeterminant n (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) _)).im
        rw [eval_shiftPolyMatrix, eval_shiftPolyMatrix]
        apply congrArg Canonical.im; apply congrArg (scalarDeterminant n)
        apply congrArg (fun M => shifted M ⟨0, -s⟩); apply SquareMatrix.matrix_ext; intro r c
        change (blendPiece q A B a b 0).eval t r c = q.eval t r c
        rw [eval_blendPiece, show (1 : Rational) - 0 = 1 by decide]
        change 1 * _ + 0 * _ = _; ring1

/-- Single-piece norm-dominance bound for the linear blend homotopy `blendPiece q A B a b u`. -/
private theorem blendPiece_normDom {n : Nat} (A B : SquareMatrix Canonical n)
    (hA : IsHermitian A) (hB : IsHermitian B) (a b ε B0 : Rational) (B0Nonneg : 0 ≤ B0)
    (u1 u2 s : Rational) (sSq : s ^ 2 = ε ^ 2)
    (hu1 : (0 : Rational) ≤ u1 ∧ u1 ≤ 1) (hu2 : (0 : Rational) ≤ u2 ∧ u2 ≤ 1)
    (hStep : detDiffBound n (4 * B0 + 2 * ε ^ 2) * (2 * B0) * (u2 - u1) ^ 2 < (ε ^ 2) ^ n)
    (q : RawPiece n) (hQ : CoefficientHermitian q)
    (hQBound : sumFin (fun r : Fin n => sumFin (fun c : Fin n =>
      polyNormBoundOn (q.entries r c) q.start q.stop +
        polyNormBoundOn (affinePolyMatrix A B a b r c) q.start q.stop)) ≤ B0)
    (t : Rational) (ht : q.start ≤ t ∧ t ≤ q.stop) :
    normSq (scalarDeterminant n (shifted ((blendPiece q A B a b u2).eval t) ⟨0, -s⟩) -
      scalarDeterminant n (shifted ((blendPiece q A B a b u1).eval t) ⟨0, -s⟩)) <
    normSq (scalarDeterminant n (shifted ((blendPiece q A B a b u1).eval t) ⟨0, -s⟩)) := by
  let entryBound : Rational := 4 * B0 + 2 * ε ^ 2
  have entryBoundNonneg : 0 ≤ entryBound :=
    addNonneg (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) B0Nonneg)
      (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (sq_nonneg_direct ε))
  have entryPairLe (r c : Fin n) :
      normSq (q.eval t r c) + normSq (Evaluation.evalMatrix ⟨t, 0⟩ (affinePolyMatrix A B a b) r c) ≤ B0 := by
    unfold RawPiece.eval
    rw [Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
    have h1 := eval_normSq_le_polyNormBoundOn (q.entries r c) ht.1 ht.2
    have h2 := eval_normSq_le_polyNormBoundOn (affinePolyMatrix A B a b r c) ht.1 ht.2
    have hRow := weight_le_sum
      (fun c' : Fin n => polyNormBoundOn (q.entries r c') q.start q.stop +
        polyNormBoundOn (affinePolyMatrix A B a b r c') q.start q.stop)
      (fun c' => addNonneg (polyNormBoundOn_nonneg _ _ _) (polyNormBoundOn_nonneg _ _ _)) c
    have hMat := weight_le_sum
      (fun r' : Fin n => sumFin fun c' : Fin n =>
        polyNormBoundOn (q.entries r' c') q.start q.stop +
          polyNormBoundOn (affinePolyMatrix A B a b r' c') q.start q.stop)
      (fun r' => weight_sum_nonnegative _ (fun c' =>
        addNonneg (polyNormBoundOn_nonneg _ _ _) (polyNormBoundOn_nonneg _ _ _))) r
    exact ((add_le_add_direct h1 h2).trans hRow).trans (hMat.trans hQBound)
  have shiftedEntryBound (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) (r c : Fin n) :
      normSq (shifted ((blendPiece q A B a b u).eval t) ⟨0, -s⟩ r c) ≤ entryBound := by
    have hBlend : normSq ((blendPiece q A B a b u).eval t r c) ≤ 2 * B0 := by
      rw [eval_blendPiece]
      have h2 := normSq_add_le_two (⟨1 - u, 0⟩ * q.eval t r c)
        (⟨u, 0⟩ * Evaluation.evalMatrix ⟨t, 0⟩ (affinePolyMatrix A B a b) r c)
      have h1u : normSq (⟨1 - u, 0⟩ : Canonical) ≤ 1 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        have hLe1 : 1 - u ≤ 1 := by
          have h := add_le_add_direct (Basic.le_refl (1 - u)) hu.1
          rw [add_zero] at h; exact h.trans_eq (by ring1)
        change (1 - u) * (1 - u) + 0 * 0 ≤ 1
        rw [mul_zero, add_zero]
        exact (mul_le_mul_direct hLe1 hLe1
          (sub_nonneg_direct hu.2) (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1)
      have huSq : normSq (⟨u, 0⟩ : Canonical) ≤ 1 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        change u * u + 0 * 0 ≤ 1
        rw [mul_zero, add_zero]
        exact (mul_le_mul_direct hu.2 hu.2 hu.1 (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1)
      have t1 : normSq (⟨1 - u, 0⟩ * q.eval t r c) ≤ normSq (q.eval t r c) := by
        rw [Gaussian.Norm.Basic.normSq_mul]
        exact (mul_le_mul_of_nonneg_right_direct h1u (Gaussian.Norm.Basic.normSq_nonneg _)).trans_eq (one_mul _)
      have t2 : normSq (⟨u, 0⟩ * Evaluation.evalMatrix ⟨t, 0⟩ (affinePolyMatrix A B a b) r c) ≤
          normSq (Evaluation.evalMatrix ⟨t, 0⟩ (affinePolyMatrix A B a b) r c) := by
        rw [Gaussian.Norm.Basic.normSq_mul]
        exact (mul_le_mul_of_nonneg_right_direct huSq (Gaussian.Norm.Basic.normSq_nonneg _)).trans_eq (one_mul _)
      have hSum := add_le_add_direct
        (mul_le_mul_of_nonneg_left_direct t1 (by decide : (0 : Rational) ≤ 2))
        (mul_le_mul_of_nonneg_left_direct t2 (by decide : (0 : Rational) ≤ 2))
      have hLe := mul_le_mul_of_nonneg_left_direct (entryPairLe r c) (by decide : (0 : Rational) ≤ 2)
      exact (h2.trans hSum).trans ((by ring1 : 2 * normSq _ + 2 * normSq _ = 2 * (_ + _)).trans_le hLe)
    unfold shifted
    rw [SquareMatrix.add_apply, scaleIdentity_apply]
    by_cases hrc : r = c
    · rw [ite_eq_left hrc]
      have h2 := normSq_add_le_two ((blendPiece q A B a b u).eval t r c) (-(⟨0, -s⟩ : Canonical))
      have hS : normSq (-(⟨0, -s⟩ : Canonical)) = ε ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical, ← sSq]
        change (-0) * (-0) + (-(-s)) * (-(-s)) = s ^ 2; ring1
      rw [hS] at h2
      exact (h2.trans (add_le_add_direct
        (mul_le_mul_of_nonneg_left_direct hBlend (by decide : (0 : Rational) ≤ 2))
        (Basic.le_refl (2 * ε ^ 2)))).trans_eq (by unfold entryBound; ring1)
    · rw [ite_eq_right hrc, add_zero]
      have hLe : 2 * B0 ≤ entryBound := by
        unfold entryBound
        have hExtra : 0 ≤ 2 * B0 + 2 * ε ^ 2 :=
          addNonneg (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) B0Nonneg)
            (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (sq_nonneg_direct ε))
        have h := add_le_add_direct (Basic.le_refl (2 * B0)) hExtra
        rw [add_zero] at h; exact h.trans_eq (by ring1)
      exact hBlend.trans hLe
  have shiftedDiff (r c : Fin n) :
      normSq (shifted ((blendPiece q A B a b u2).eval t) ⟨0, -s⟩ r c -
        shifted ((blendPiece q A B a b u1).eval t) ⟨0, -s⟩ r c) ≤
        (2 * B0) * (u2 - u1) ^ 2 := by
    unfold shifted
    rw [SquareMatrix.add_apply, SquareMatrix.add_apply]
    have cancelShift :
        ((blendPiece q A B a b u2).eval t r c + scaleIdentity (-(⟨0, -s⟩ : Canonical)) r c) -
        ((blendPiece q A B a b u1).eval t r c + scaleIdentity (-(⟨0, -s⟩ : Canonical)) r c) =
        ⟨u2 - u1, 0⟩ * (Evaluation.evalMatrix ⟨t, 0⟩ (affinePolyMatrix A B a b) r c - q.eval t r c) := by
      rw [eval_blendPiece, eval_blendPiece]
      have hU1 : (⟨1 - u1, 0⟩ : Canonical) = 1 - ⟨u1, 0⟩ := by
        apply Gaussian.Basic.ext <;> [rfl; exact (sub_self 0).symm]
      have hU2 : (⟨1 - u2, 0⟩ : Canonical) = 1 - ⟨u2, 0⟩ := by
        apply Gaussian.Basic.ext <;> [rfl; exact (sub_self 0).symm]
      have hUD : (⟨u2 - u1, 0⟩ : Canonical) = ⟨u2, 0⟩ - ⟨u1, 0⟩ := by
        apply Gaussian.Basic.ext <;> [rfl; exact (sub_self 0).symm]
      rw [hU1, hU2, hUD]; ring1
    rw [cancelShift, Gaussian.Norm.Basic.normSq_mul]
    have hDU : normSq (⟨u2 - u1, 0⟩ : Canonical) = (u2 - u1) ^ 2 := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      change (u2 - u1) * (u2 - u1) + 0 * 0 = (u2 - u1) ^ 2; ring1
    rw [hDU]
    have hSub : normSq (Evaluation.evalMatrix ⟨t, 0⟩ (affinePolyMatrix A B a b) r c - q.eval t r c) ≤ 2 * B0 := by
      rw [show Evaluation.evalMatrix ⟨t, 0⟩ (affinePolyMatrix A B a b) r c - q.eval t r c =
          Evaluation.evalMatrix ⟨t, 0⟩ (affinePolyMatrix A B a b) r c + (-q.eval t r c) by ring1]
      have h2 := normSq_add_le_two (Evaluation.evalMatrix ⟨t, 0⟩ (affinePolyMatrix A B a b) r c) (-q.eval t r c)
      have hNeg : normSq (-q.eval t r c) = normSq (q.eval t r c) := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
        change (-_) * (-_) + (-_) * (-_) = _ * _ + _ * _; ring1
      rw [hNeg] at h2
      exact h2.trans ((by ring1 : 2 * normSq _ + 2 * normSq _ = 2 * (normSq _ + normSq _)).trans_le
        (mul_le_mul_of_nonneg_left_direct (entryPairLe r c) (by decide : (0 : Rational) ≤ 2)))
    exact (mul_le_mul_of_nonneg_left_direct hSub (sq_nonneg_direct (u2 - u1))).trans_eq (by ring1)
  have hDet := scalarDeterminant_diff_normSq_le n _ _ entryBoundNonneg
    (mul_nonneg_direct (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) B0Nonneg) (sq_nonneg_direct (u2 - u1)))
    (shiftedEntryBound u1 hu1) (shiftedEntryBound u2 hu2) shiftedDiff
  have hDetLt : normSq (scalarDeterminant n (shifted ((blendPiece q A B a b u2).eval t) ⟨0, -s⟩) -
      scalarDeterminant n (shifted ((blendPiece q A B a b u1).eval t) ⟨0, -s⟩)) < (ε ^ 2) ^ n :=
    (hDet.trans_eq (by unfold entryBound; ring1)).trans_lt hStep
  have hLow : (ε ^ 2) ^ n ≤ normSq (scalarDeterminant n (shifted ((blendPiece q A B a b u1).eval t) ⟨0, -s⟩)) := by
    have h := horizontal_det_lower ((blendPiece q A B a b u1).eval_hermitian
      (blendPiece_hermitian q hQ hA hB a b u1) t) s
    rwa [sSq] at h
  exact hDetLt.trans_le hLow

/-- Main loop-reduction theorem: `suspensionWinding` of any checked chain equals the winding of the unit-box
affine loop `affineLoop (H(a)) (H(b))`. -/
theorem suspensionWinding_eq_affineWinding {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v))
    (ε : Rational) (εPos : 0 < ε) :
    suspensionWinding chain gA gB gAPos gBPos gapA gapB ε εPos =
      (affineLoop (piece.eval piece.start) (chain.lastPiece.eval chain.lastPiece.stop)
        (piece.eval_hermitian chain.headHermitian piece.start)
        (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)
        gA gB gAPos gBPos gapA gapB).winding := by
  let A := piece.eval piece.start
  let B := chain.lastPiece.eval chain.lastPiece.stop
  let a := piece.start
  let b := chain.lastPiece.stop
  have hAB : a < b := chain_start_lt_stop chain
  have hA : IsHermitian A := piece.eval_hermitian chain.headHermitian piece.start
  have hB : IsHermitian B := chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop
  have startFixed (u : Rational) : (blendPiece piece A B a b u).eval (blendPiece piece A B a b u).start = A := by
    apply SquareMatrix.matrix_ext; intro r c
    change (blendPiece piece A B a b u).eval a r c = A r c
    rw [eval_blendPiece, eval_affinePolyMatrix_start]
    change (⟨1 - u, 0⟩ : Canonical) * A r c + ⟨u, 0⟩ * A r c = A r c
    have hSum : (⟨1 - u, 0⟩ : Canonical) + ⟨u, 0⟩ = 1 := by
      apply Gaussian.Basic.ext
      · change (1 - u) + u = 1; ring1
      · change (0 : Rational) + 0 = 0; ring1
    calc
      (⟨1 - u, 0⟩ : Canonical) * A r c + ⟨u, 0⟩ * A r c = ((⟨1 - u, 0⟩ : Canonical) + ⟨u, 0⟩) * A r c := by ring1
      _ = 1 * A r c := by rw [hSum]
      _ = A r c := one_mul _
  have stopFixed (u : Rational) :
      (blendChain A B hA hB a b u chain).lastPiece.eval (blendChain A B hA hB a b u chain).lastPiece.stop = B := by
    rw [blendChain_lastPiece]
    apply SquareMatrix.matrix_ext; intro r c
    change (blendPiece chain.lastPiece A B a b u).eval b r c = B r c
    rw [eval_blendPiece, eval_affinePolyMatrix_stop A B hAB]
    change (⟨1 - u, 0⟩ : Canonical) * B r c + ⟨u, 0⟩ * B r c = B r c
    have hSum : (⟨1 - u, 0⟩ : Canonical) + ⟨u, 0⟩ = 1 := by
      apply Gaussian.Basic.ext
      · change (1 - u) + u = 1; ring1
      · change (0 : Rational) + 0 = 0; ring1
    calc
      (⟨1 - u, 0⟩ : Canonical) * B r c + ⟨u, 0⟩ * B r c = ((⟨1 - u, 0⟩ : Canonical) + ⟨u, 0⟩) * B r c := by ring1
      _ = 1 * B r c := by rw [hSum]
      _ = B r c := one_mul _
  let family (u : Rational) : ClosedLoop :=
    suspensionLoop (blendChain A B hA hB a b u chain) gA gB gAPos gBPos
      (fun v => by rw [startFixed u]; exact gapA v)
      (fun v => by rw [stopFixed u]; exact gapB v)
      ε εPos
  have negENe : -ε ≠ 0 := by
    intro h; have h0 : ε = 0 := by have := congrArg Neg.neg h; rwa [neg_neg, _root_.neg_zero] at this
    exact εPos.ne.symm h0
  let sync (u1 u2 : Rational) : SyncChains (family u1).chain (family u2).chain :=
    syncSuspensionLoop
      (blendChain A B hA hB a b u1 chain) (blendChain A B hA hB a b u2 chain)
      (sameMesh_blend A B a b u1 u2 (piece :: tail))
      gA gB gA gB gAPos gBPos gAPos gBPos
      (fun v => by rw [startFixed u1]; exact gapA v)
      (fun v => by rw [stopFixed u1]; exact gapB v)
      (fun v => by rw [startFixed u2]; exact gapA v)
      (fun v => by rw [stopFixed u2]; exact gapB v)
      ε εPos
  let B0 : Rational := chainEntryBound A B a b (piece :: tail)
  have B0Nonneg : 0 ≤ B0 := chainEntryBound_nonneg A B a b (piece :: tail)
  let entryBound : Rational := 4 * B0 + 2 * ε ^ 2
  have entryBoundNonneg : 0 ≤ entryBound :=
    addNonneg (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) B0Nonneg)
      (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (sq_nonneg_direct ε))
  let floor : Rational := (ε ^ 2) ^ n
  have floorPos : 0 < floor := pow_pos_direct (exact_rational_sq_pos εPos.ne.symm) n
  let lip : Rational := detDiffBound n entryBound * (2 * B0)
  have lipNonneg : 0 ≤ lip :=
    mul_nonneg_direct (detDiffBound_nonneg n entryBoundNonneg)
      (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) B0Nonneg)
  have hStep1 : (family 1).winding = (family 0).winding :=
    ClosedLoop.uniform_deformation_winding family sync floor lip floorPos lipNonneg (by
      intro u1 u2 hu1 hu2 hStep
      dsimp only [sync]
      unfold syncSuspensionLoop
      apply SyncChains.normDom_append
      · apply normDom_syncBottomChain
        intro q1 q2 hMem t ht
        obtain ⟨q, hQ, rfl, rfl, hQBound⟩ := zipBlendMem A B a b B0 u1 u2 chain (Basic.le_refl B0) q1 q2 hMem
        exact blendPiece_normDom A B hA hB a b ε B0 B0Nonneg u1 u2 (-ε) (by ring1) hu1 hu2 hStep q hQ hQBound t ht
      · constructor
        · intro s _
          rw [verticalCapEdge_evalAt, verticalCapEdge_evalAt, stopFixed u1, stopFixed u2, sub_self,
            Gaussian.Norm.Basic.normSq_zero]
          exact (pow_pos_direct gBPos n).trans_le (verticalCap_det_lower hB gBPos gapB s)
        · apply SyncChains.normDom_castStart
          apply SyncChains.normDom_append
          · apply SyncChains.normDom_reverse
            apply normDom_syncBottomChain
            intro q1 q2 hMem t ht
            obtain ⟨q, hQ, rfl, rfl, hQBound⟩ := zipBlendMem A B a b B0 u1 u2 chain (Basic.le_refl B0) q1 q2 hMem
            exact blendPiece_normDom A B hA hB a b ε B0 B0Nonneg u1 u2 ε rfl hu1 hu2 hStep q hQ hQBound t ht
          · constructor
            · intro s _
              rw [verticalCapEdge_evalAt, verticalCapEdge_evalAt, startFixed u1, startFixed u2, sub_self,
                Gaussian.Norm.Basic.normSq_zero]
              exact (pow_pos_direct gAPos n).trans_le (verticalCap_det_lower hA gAPos gapA s)
            · exact SyncChains.normDom_castStop _ _ (.nil _ _) True.intro)
  have hFam0 : (family 0).winding = suspensionWinding chain gA gB gAPos gBPos gapA gapB ε εPos := by
    apply ClosedLoop.winding_eq_of_rawWinding_eq
    unfold family
    rw [suspensionLoop_rawWinding, suspensionLoop_rawWinding]
    have capEq : ∀ (M1 M2 : SquareMatrix Canonical n) (hM1 : IsHermitian M1) (hM2 : IsHermitian M2)
        (g : Rational) (gPos : 0 < g) (gap1 : _) (gap2 : _) (fwd : Bool), M1 = M2 →
        (verticalCapEdge M1 hM1 g gPos gap1 ε εPos fwd).rawIndex =
          (verticalCapEdge M2 hM2 g gPos gap2 ε εPos fwd).rawIndex := by
      intro M1 M2 hM1 hM2 g gPos gap1 gap2 fwd hEq; subst hEq; rfl
    rw [bottomChain_blend0_rawIndex A B hA hB a b (-ε) negENe chain,
      bottomChain_blend0_rawIndex A B hA hB a b ε εPos.ne.symm chain,
      capEq _ B _ hB gB gBPos _ gapB true (stopFixed 0),
      capEq _ A _ hA gA gAPos _ gapA false (startFixed 0)]
  have hFam1 : (family 1).winding =
      (scaledAffineLoop A B hA hB gA gB gAPos gBPos gapA gapB ε εPos).winding := by
    apply ClosedLoop.winding_eq_of_rawWinding_eq
    unfold family
    rw [suspensionLoop_rawWinding, bottomChain_affine_rawIndex A B hA hB a b (-ε) negENe chain,
      bottomChain_affine_rawIndex A B hA hB a b ε εPos.ne.symm chain]
    unfold scaledAffineLoop
    rw [ClosedLoop.rect4_rawWinding]
    have hSlopeNe : b - a ≠ 0 := (sub_pos_direct hAB).ne.symm
    have horizAffine (s : Rational) :
        Basic.Sturm.cauchyIndex2
          (realPart (Determinant.determinant n (shiftPolyMatrix (affinePolyMatrix A B a b) ⟨0, s⟩)))
          (imagPart (Determinant.determinant n (shiftPolyMatrix (affinePolyMatrix A B a b) ⟨0, s⟩)))
          a b =
        Basic.Sturm.cauchyIndex2
          (realPart (Determinant.determinant n (shiftPolyMatrix (unitAffinePolyMatrix A B) ⟨0, s⟩)))
          (imagPart (Determinant.determinant n (shiftPolyMatrix (unitAffinePolyMatrix A B) ⟨0, s⟩)))
          0 1 := by
      have hAff := Affine.cauchyIndex2_affine
        (realPart (Determinant.determinant n (shiftPolyMatrix (affinePolyMatrix A B a b) ⟨0, s⟩)))
        (imagPart (Determinant.determinant n (shiftPolyMatrix (affinePolyMatrix A B a b) ⟨0, s⟩)))
        a (b - a) 0 1 hSlopeNe
      rw [show a + (b - a) * 0 = a by ring1, show a + (b - a) * 1 = b by ring1] at hAff
      rw [← hAff]
      apply Basic.cauchyIndex2_eq_of_eval_eq
      · intro τ
        rw [subst_eval, eval_realPart, eval_realPart, Determinant.eval_determinant, Determinant.eval_determinant]
        change (scalarDeterminant n (Evaluation.evalMatrix (⟨a + (b - a) * τ, 0⟩ : Canonical) _)).re =
          (scalarDeterminant n (Evaluation.evalMatrix (⟨τ, 0⟩ : Canonical) _)).re
        rw [eval_shiftPolyMatrix, eval_shiftPolyMatrix]
        apply congrArg Canonical.re; apply congrArg (scalarDeterminant n)
        apply congrArg (fun M => shifted M ⟨0, -s⟩); apply SquareMatrix.matrix_ext; intro r c
        rw [eval_affinePolyMatrix, eval_unitAffinePolyMatrix]
        have hSub : (a + (b - a) * τ - a) * (b - a)⁻¹ = τ := by
          rw [show a + (b - a) * τ - a = τ * (b - a) by ring1, mul_assoc,
            Rat.Fraction.Field.mul_inv_cancel (b - a) hSlopeNe, mul_one]
        rw [hSub]
      · intro τ
        rw [subst_eval, eval_imagPart, eval_imagPart, Determinant.eval_determinant, Determinant.eval_determinant]
        change (scalarDeterminant n (Evaluation.evalMatrix (⟨a + (b - a) * τ, 0⟩ : Canonical) _)).im =
          (scalarDeterminant n (Evaluation.evalMatrix (⟨τ, 0⟩ : Canonical) _)).im
        rw [eval_shiftPolyMatrix, eval_shiftPolyMatrix]
        apply congrArg Canonical.im; apply congrArg (scalarDeterminant n)
        apply congrArg (fun M => shifted M ⟨0, -s⟩); apply SquareMatrix.matrix_ext; intro r c
        rw [eval_affinePolyMatrix, eval_unitAffinePolyMatrix]
        have hSub : (a + (b - a) * τ - a) * (b - a)⁻¹ = τ := by
          rw [show a + (b - a) * τ - a = τ * (b - a) by ring1, mul_assoc,
            Rat.Fraction.Field.mul_inv_cancel (b - a) hSlopeNe, mul_one]
        rw [hSub]
    have vertAffine (M : SquareMatrix Canonical n) (lo hi : Rational) :
        Basic.Sturm.cauchyIndex2
          (realPart (Determinant.determinant n (verticalPolyMatrix M)))
          (imagPart (Determinant.determinant n (verticalPolyMatrix M)))
          (ε * lo) (ε * hi) =
        Basic.Sturm.cauchyIndex2
          (realPart (Determinant.determinant n (scaledVerticalPolyMatrix M ε)))
          (imagPart (Determinant.determinant n (scaledVerticalPolyMatrix M ε)))
          lo hi := by
      have hAff := Affine.cauchyIndex2_affine
        (realPart (Determinant.determinant n (verticalPolyMatrix M)))
        (imagPart (Determinant.determinant n (verticalPolyMatrix M)))
        0 ε lo hi εPos.ne.symm
      rw [zero_add, zero_add] at hAff
      rw [← hAff]
      apply Basic.cauchyIndex2_eq_of_eval_eq
      · intro σ
        rw [subst_eval, zero_add, eval_realPart, eval_realPart,
          Determinant.eval_determinant, Determinant.eval_determinant]
        change (scalarDeterminant n (Evaluation.evalMatrix (⟨ε * σ, 0⟩ : Canonical) _)).re =
          (scalarDeterminant n (Evaluation.evalMatrix (⟨σ, 0⟩ : Canonical) _)).re
        rw [eval_verticalPolyMatrix, eval_scaledVerticalPolyMatrix]
      · intro σ
        rw [subst_eval, zero_add, eval_imagPart, eval_imagPart,
          Determinant.eval_determinant, Determinant.eval_determinant]
        change (scalarDeterminant n (Evaluation.evalMatrix (⟨ε * σ, 0⟩ : Canonical) _)).im =
          (scalarDeterminant n (Evaluation.evalMatrix (⟨σ, 0⟩ : Canonical) _)).im
        rw [eval_verticalPolyMatrix, eval_scaledVerticalPolyMatrix]
    have hBot := horizAffine (-ε)
    have hTop := horizAffine ε
    have hRight : ∀ (hM : IsHermitian ((blendChain A B hA hB a b 1 chain).lastPiece.eval
        (blendChain A B hA hB a b 1 chain).lastPiece.stop)) (gapM : _),
        (verticalCapEdge ((blendChain A B hA hB a b 1 chain).lastPiece.eval
          (blendChain A B hA hB a b 1 chain).lastPiece.stop) hM gB gBPos gapM ε εPos true).rawIndex =
        (scaledAffineRightEdge B hB gB gBPos gapB ε).rawIndex := by
      intro hM gapM
      have hV := vertAffine B (-1) 1
      rw [show ε * (-1) = -ε by ring1, mul_one] at hV
      unfold verticalCapEdge scaledAffineRightEdge detClearEdge ClearEdge.rawIndex
        ClearEdge.startParam ClearEdge.stopParam
      dsimp only
      rw [ite_eq_left rfl, ite_eq_left rfl, stopFixed 1]
      exact hV
    have hLeft : ∀ (hM : IsHermitian ((blendPiece piece A B a b 1).eval (blendPiece piece A B a b 1).start))
        (gapM : _),
        (verticalCapEdge ((blendPiece piece A B a b 1).eval (blendPiece piece A B a b 1).start)
          hM gA gAPos gapM ε εPos false).rawIndex =
        (scaledAffineLeftEdge A hA gA gAPos gapA ε).rawIndex := by
      intro hM gapM
      have hV := vertAffine A 1 (-1)
      rw [mul_one, show ε * (-1) = -ε by ring1] at hV
      unfold verticalCapEdge scaledAffineLeftEdge detClearEdge ClearEdge.rawIndex
        ClearEdge.startParam ClearEdge.stopParam
      dsimp only
      rw [ite_eq_right (by decide : ¬false = true), ite_eq_right (by decide : ¬false = true), startFixed 1]
      exact hV
    have hBotEdge : (scaledAffineBotEdge A B hA hB ε εPos).rawIndex =
        Basic.Sturm.cauchyIndex2
          (realPart (Determinant.determinant n (shiftPolyMatrix (unitAffinePolyMatrix A B) ⟨0, -ε⟩)))
          (imagPart (Determinant.determinant n (shiftPolyMatrix (unitAffinePolyMatrix A B) ⟨0, -ε⟩)))
          0 1 := by
      unfold scaledAffineBotEdge detClearEdge ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
      dsimp only
      rw [ite_eq_left rfl, ite_eq_left rfl]
    have hTopRev : -Basic.Sturm.cauchyIndex2
        (realPart (Determinant.determinant n (shiftPolyMatrix (unitAffinePolyMatrix A B) ⟨0, ε⟩)))
        (imagPart (Determinant.determinant n (shiftPolyMatrix (unitAffinePolyMatrix A B) ⟨0, ε⟩)))
        0 1 =
        (scaledAffineTopEdge A B hA hB ε εPos).rawIndex := by
      unfold scaledAffineTopEdge detClearEdge ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
      dsimp only
      rw [ite_eq_right (by decide : ¬false = true), ite_eq_right (by decide : ¬false = true)]
      exact (Basic.cauchyIndex2_reverse _ _ 0 1).symm
    change _ + _ - _ + _ = _ + _ + _ + _
    rw [hBot, hTop, hRight, hLeft, hBotEdge, ← hTopRev]
    ring1
  exact hFam0.symm.trans (hStep1.symm.trans (hFam1.trans
    (scaledAffineLoop_winding_eq_affineLoop A B hA hB gA gB gAPos gBPos gapA gapB ε εPos)))

end Purelib.LinearAlgebra.SpectralFlow.Suspension
