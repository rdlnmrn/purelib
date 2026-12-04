module

public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Basic
public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Equivalence
public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Homotopy
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Rounding.Floor
import Purelib.LinearAlgebra.SpectralFlow.Crossings.Clearance
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Gaussian.Conjugate
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Tactic.Ring

/-! Constructive Robbin–Salamon crossing theorem linking the finite Maslov index of a
piecewise-polynomial Lagrangian path `(X(t), Y(t))` with uniformly invertible vertical block `Y(t)`
to the `Cayley` winding and `SpectralFlow` (both transverse and higher-order isolated) of its
exact polynomial Hermitian crossing-form chain `Q(t) = Y(t)^* X(t)`. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical conj)
open Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_zero sumFin_succ
  sumFin_mul_left sumFin_mul_right sumFin_swap sumFin_ite_eq)
open Purelib.Algebra.FiniteSum.Gaussian (conj_sumFin)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_le_sum weight_sum_nonnegative)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (identity mul matrixVector matrixVector_apply
  scaleIdentity scaleIdentity_apply matrixVector_add matrixVector_mul dot_vectorMatrix_matrixVector)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.Symplectic
open Purelib.LinearAlgebra.SpectralFlow.Crossings
open Purelib.LinearAlgebra.SpectralFlow.Suspension hiding PolyMatrix
open Purelib.LinearAlgebra.SpectralFlow.Cayley
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative (derivative eval_derivative_add eval_derivative_mul)
open Purelib.Polynomial.Dense.Gaussian.Conjugate renaming polynomial → conjPoly, eval → conjPoly_eval
open Purelib.Polynomial.Dense.Gaussian.Extensionality (gaussian_normalized_eq_of_real_eval_eq)
open Purelib.Polynomial.Winding.Path

/-! ## Exact polynomial Hermitian crossing-form chain and local derivative identity -/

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
  intro r c
  apply gaussian_normalized_eq_of_real_eval_eq
    (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
  intro t
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize]
  have hL : ((crossingFormPiece p).entries r c).eval ⟨t, 0⟩ = (crossingFormPiece p).eval t r c :=
    (Evaluation.evalMatrix_apply ⟨t, 0⟩ (crossingFormPiece p).entries r c).symm
  have hR : (conjPoly ((crossingFormPiece p).entries c r)).eval ⟨t, 0⟩ =
      conj ((crossingFormPiece p).eval t c r) := by
    rw [conjPoly_eval]
    have hReal : (⟨t, 0⟩ : Canonical).conj = ⟨t, 0⟩ :=
      Gaussian.Basic.ext rfl (by change -(0 : Rational) = 0; ring1)
    rw [hReal]
    exact congrArg conj (Evaluation.evalMatrix_apply ⟨t, 0⟩ (crossingFormPiece p).entries c r).symm
  rw [hL, hR, crossingFormPiece_eval]
  have hAdj : adjoint (mul (adjoint (p.evalY t)) (p.evalX t)) = mul (adjoint (p.evalY t)) (p.evalX t) := by
    rw [adjoint_mul, adjoint_adjoint]; exact p.isotropic t
  have hEntry := congrArg (fun M : SquareMatrix Canonical n => M r c) hAdj
  rw [adjoint_apply] at hEntry
  exact hEntry.symm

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

/-! ## Constructive Cauchy–Schwarz and uniform positive-definite complexification gaps -/

/-- Constructive Cauchy–Schwarz inequality for `Canonical` vectors via Lagrange's identity:
`normSq ⟨u, v⟩ ≤ ‖u‖² * ‖v‖²`. -/
theorem cauchySchwarz_canonical {n : Nat} (u v : Data.Vector Canonical n) :
    normSq (Vector.Dot.dot (conjugateVector u) v) ≤ Norm.vector u * Norm.vector v := by
  have hDotRe : (2 : Rational) * (Norm.vector u * Norm.vector v - normSq (Vector.Dot.dot (conjugateVector u) v)) =
      sumFin (fun j : Fin n => sumFin fun k : Fin n => normSq (u j * v k - u k * v j)) := by
    have hUV : Norm.vector u * Norm.vector v =
        sumFin (fun j : Fin n => sumFin fun k : Fin n => normSq (u j) * normSq (v k)) := by
      unfold Norm.vector
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro j
      rw [sumFin_mul_left]
    have hUVSwap : Norm.vector u * Norm.vector v =
        sumFin (fun j : Fin n => sumFin fun k : Fin n => normSq (u k) * normSq (v j)) := by
      rw [hUV, sumFin_swap]
    have hDotSq : normSq (Vector.Dot.dot (conjugateVector u) v) =
        sumFin (fun j : Fin n => sumFin fun k : Fin n =>
          ((conj (u j) * v j) * conj (conj (u k) * v k)).re) := by
      let d := Vector.Dot.dot (conjugateVector u) v
      have hNS : normSq d = (d * conj d).re := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change d.re * d.re + d.im * d.im = d.re * d.re - d.im * (-d.im)
        ring1
      have hMul : d * conj d = sumFin (fun j : Fin n => sumFin fun k : Fin n =>
          (conj (u j) * v j) * conj (conj (u k) * v k)) := by
        dsimp only [d]; unfold Vector.Dot.dot
        rw [conj_sumFin, ← sumFin_mul_right]
        apply sumFin_congr; intro j
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro k
        unfold conjugateVector; rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply]
      have hReSum : ∀ {m : Nat} (f : Fin m → Canonical), (sumFin f).re = sumFin (fun i => (f i).re) := by
        intro m f
        induction m with
        | zero => rfl
        | succ m' ih =>
            rw [sumFin_succ, sumFin_succ]
            exact congrArg ((f 0).re + ·) (ih (fun i => f i.succ))
      rw [hNS, hMul, hReSum]
      apply sumFin_congr; intro j
      exact hReSum _
    have hDotSqSwap : normSq (Vector.Dot.dot (conjugateVector u) v) =
        sumFin (fun j : Fin n => sumFin fun k : Fin n =>
          ((conj (u k) * v k) * conj (conj (u j) * v j)).re) := by
      rw [hDotSq, sumFin_swap]
    have hPair (a b c d : Canonical) :
        normSq (a * d - c * b) =
          normSq a * normSq d + normSq c * normSq b -
            ((conj a * b) * conj (conj c * d)).re - ((conj c * d) * conj (conj a * b)).re := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical,
        Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical,
        Gaussian.Norm.Basic.normSq_eq_canonical]
      change ((a.re * d.re - a.im * d.im) - (c.re * b.re - c.im * b.im)) *
          ((a.re * d.re - a.im * d.im) - (c.re * b.re - c.im * b.im)) +
          ((a.re * d.im + a.im * d.re) - (c.re * b.im + c.im * b.re)) *
          ((a.re * d.im + a.im * d.re) - (c.re * b.im + c.im * b.re)) =
          (a.re * a.re + a.im * a.im) * (d.re * d.re + d.im * d.im) +
          (c.re * c.re + c.im * c.im) * (b.re * b.re + b.im * b.im) -
          ((a.re * b.re - (-a.im) * b.im) * (c.re * d.re - (-c.im) * d.im) -
            (a.re * b.im + (-a.im) * b.re) * (-(c.re * d.im + (-c.im) * d.re))) -
          ((c.re * d.re - (-c.im) * d.im) * (a.re * b.re - (-a.im) * b.im) -
            (c.re * d.im + (-c.im) * d.re) * (-(a.re * b.im + (-a.im) * b.re)))
      ring1
    have hLhs : (2 : Rational) * (Norm.vector u * Norm.vector v - normSq (Vector.Dot.dot (conjugateVector u) v)) =
        Norm.vector u * Norm.vector v + Norm.vector u * Norm.vector v -
          normSq (Vector.Dot.dot (conjugateVector u) v) - normSq (Vector.Dot.dot (conjugateVector u) v) := by
      ring1
    rw [hLhs]
    conv_lhs => arg 1; arg 1; arg 1; rw [hUV]
    conv_lhs => arg 1; arg 1; arg 2; rw [hUVSwap]
    conv_lhs => arg 1; arg 2; rw [hDotSq]
    conv_lhs => arg 2; rw [hDotSqSwap]
    have hSumSub : ∀ {m : Nat} (f g : Fin m → Rational),
        sumFin f - sumFin g = sumFin (fun i => f i - g i) := by
      intro m f g
      induction m with
      | zero => change (0 : Rational) - 0 = 0; ring1
      | succ m' ih => rw [sumFin_succ, sumFin_succ, sumFin_succ, ← ih]; ring1
    rw [← sumFin_add, hSumSub, hSumSub]
    apply sumFin_congr; intro j
    rw [← sumFin_add, hSumSub, hSumSub]
    apply sumFin_congr; intro k
    exact (hPair (u j) (v j) (u k) (v k)).symm
  have hNonneg : 0 ≤ (2 : Rational) *
      (Norm.vector u * Norm.vector v - normSq (Vector.Dot.dot (conjugateVector u) v)) := by
    rw [hDotRe]
    exact weight_sum_nonnegative _ (fun j => weight_sum_nonnegative _ (fun k => Gaussian.Norm.Basic.normSq_nonneg _))
  have hDiff : 0 ≤ Norm.vector u * Norm.vector v - normSq (Vector.Dot.dot (conjugateVector u) v) := by
    have h := mul_le_mul_of_nonneg_left_direct hNonneg (by decide : (0 : Rational) ≤ (1 : Rational) / 2)
    have hL : (1 : Rational) / 2 * 0 = 0 := by ring1
    have hHalf2 : (1 : Rational) / 2 * 2 = 1 := by decide
    have hR : (1 : Rational) / 2 * ((2 : Rational) *
        (Norm.vector u * Norm.vector v - normSq (Vector.Dot.dot (conjugateVector u) v))) =
        Norm.vector u * Norm.vector v - normSq (Vector.Dot.dot (conjugateVector u) v) := by
      rw [← mul_assoc, hHalf2, one_mul]
    rwa [hL, hR] at h
  have hAdd := add_le_add_direct hDiff (Basic.le_refl (normSq (Vector.Dot.dot (conjugateVector u) v)))
  have hL : 0 + normSq (Vector.Dot.dot (conjugateVector u) v) = normSq (Vector.Dot.dot (conjugateVector u) v) := by
    ring1
  have hR : (Norm.vector u * Norm.vector v - normSq (Vector.Dot.dot (conjugateVector u) v)) +
      normSq (Vector.Dot.dot (conjugateVector u) v) = Norm.vector u * Norm.vector v := by ring1
  rwa [hL, hR] at hAdd

/-- Imaginary part of a Hermitian quadratic form `⟨v, H v⟩` is `0`. -/
private theorem quadraticForm_hermitian_im_zero {n : Nat} {H : SquareMatrix Canonical n}
    (hH : IsHermitian H) (v : Data.Vector Canonical n) :
    (Vector.Dot.dot (conjugateVector v) (matrixVector H v)).im = 0 := by
  have hConj : conj (Vector.Dot.dot (conjugateVector v) (matrixVector H v)) =
      Vector.Dot.dot (conjugateVector v) (matrixVector H v) := by
    have h1 : conj (Vector.Dot.dot (conjugateVector v) (matrixVector H v)) =
        Vector.Dot.dot (conjugateVector (matrixVector H v)) v := by
      unfold Vector.Dot.dot
      rw [conj_sumFin]
      apply sumFin_congr; intro r
      unfold conjugateVector
      rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply,
        Gaussian.Basic.conj_mul, Gaussian.Basic.conj_conj, mul_comm]
    rw [h1, ← dot_vectorMatrix_matrixVector, conjugateVector_matrixVector, (isHermitian_iff_adjoint H).mp hH]
  have hIm := congrArg Canonical.im hConj
  change -(Vector.Dot.dot (conjugateVector v) (matrixVector H v)).im = _ at hIm
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
  calc
    (Vector.Dot.dot (conjugateVector v) (matrixVector H v)).im * 2 =
        (Vector.Dot.dot (conjugateVector v) (matrixVector H v)).im +
          (Vector.Dot.dot (conjugateVector v) (matrixVector H v)).im := by ring1
    _ = -(Vector.Dot.dot (conjugateVector v) (matrixVector H v)).im +
          (Vector.Dot.dot (conjugateVector v) (matrixVector H v)).im := congrArg (· + _) hIm.symm
    _ = 0 * 2 := by ring1

/-- For Hermitian `Q, G` with `c * ‖v‖² ≤ Re⟨v, G v⟩` (`c ≥ 0`), `Q ± i G` has action gap `c²`:
`c² * ‖v‖² ≤ ‖(Q ± i G) v‖²`. -/
theorem hermitian_add_imag_coercive_gap {n : Nat} {Q G : SquareMatrix Canonical n}
    (hQ : IsHermitian Q) (hG : IsHermitian G)
    {c : Rational} (hcNonneg : 0 ≤ c)
    (hCoerc : ∀ v : Data.Vector Canonical n,
      c * Norm.vector v ≤ (Vector.Dot.dot (conjugateVector v) (matrixVector G v)).re)
    (sgn : Rational) (hSgn : sgn ^ 2 = 1) (v : Data.Vector Canonical n) :
    c ^ 2 * Norm.vector v ≤
      Norm.vector (matrixVector (SquareMatrix.add Q (SquareMatrix.Arithmetic.scale ⟨0, sgn⟩ G)) v) := by
  let w := matrixVector (SquareMatrix.add Q (SquareMatrix.Arithmetic.scale ⟨0, sgn⟩ G)) v
  have hDotEq : Vector.Dot.dot (conjugateVector v) w =
      Vector.Dot.dot (conjugateVector v) (matrixVector Q v) +
        (⟨0, sgn⟩ : Canonical) * Vector.Dot.dot (conjugateVector v) (matrixVector G v) := by
    have hW : w = Data.Vector.Basic.vectorOfFn (fun r =>
        matrixVector Q v r + (⟨0, sgn⟩ : Canonical) * matrixVector G v r) := by
      apply Data.Vector.Basic.vector_ext; intro r
      dsimp only [w]
      rw [matrixVector_apply, Data.Vector.Basic.vectorOfFn_apply, matrixVector_apply, matrixVector_apply,
        ← sumFin_mul_left, ← sumFin_add]
      apply sumFin_congr; intro k
      rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply]; ring1
    rw [hW]
    unfold Vector.Dot.dot
    rw [← sumFin_mul_left, ← sumFin_add]
    apply sumFin_congr; intro r
    rw [Data.Vector.Basic.vectorOfFn_apply]; ring1
  have hImEq : (Vector.Dot.dot (conjugateVector v) w).im =
      sgn * (Vector.Dot.dot (conjugateVector v) (matrixVector G v)).re := by
    rw [hDotEq]
    have hQ0 := quadraticForm_hermitian_im_zero hQ v
    have hG0 := quadraticForm_hermitian_im_zero hG v
    change (Vector.Dot.dot (conjugateVector v) (matrixVector Q v)).im +
        (0 * (Vector.Dot.dot (conjugateVector v) (matrixVector G v)).im +
          sgn * (Vector.Dot.dot (conjugateVector v) (matrixVector G v)).re) = _
    rw [hQ0, hG0]; ring1
  have hImSq : (c * Norm.vector v) ^ 2 ≤ normSq (Vector.Dot.dot (conjugateVector v) w) := by
    have hGe := hCoerc v
    have hNonneg : 0 ≤ c * Norm.vector v := mul_nonneg_direct hcNonneg (Norm.vector_nonnegative v)
    have hSq1 : (c * Norm.vector v) ^ 2 ≤ (Vector.Dot.dot (conjugateVector v) (matrixVector G v)).re ^ 2 := by
      rw [pow_two, pow_two]; exact mul_le_mul_direct hGe hGe hNonneg (hNonneg.trans hGe)
    have hSq2 : (Vector.Dot.dot (conjugateVector v) (matrixVector G v)).re ^ 2 =
        (Vector.Dot.dot (conjugateVector v) w).im ^ 2 := by
      rw [hImEq]
      calc
        (Vector.Dot.dot (conjugateVector v) (matrixVector G v)).re ^ 2 =
            1 * (Vector.Dot.dot (conjugateVector v) (matrixVector G v)).re ^ 2 := (one_mul _).symm
        _ = sgn ^ 2 * (Vector.Dot.dot (conjugateVector v) (matrixVector G v)).re ^ 2 := by rw [hSgn]
        _ = (sgn * (Vector.Dot.dot (conjugateVector v) (matrixVector G v)).re) ^ 2 := by ring1
    have hSq3 : (Vector.Dot.dot (conjugateVector v) w).im ^ 2 ≤ normSq (Vector.Dot.dot (conjugateVector v) w) := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      have h0 := add_le_add_direct (sq_nonneg_direct (Vector.Dot.dot (conjugateVector v) w).re)
        (Basic.le_refl ((Vector.Dot.dot (conjugateVector v) w).im ^ 2))
      rw [zero_add] at h0
      exact h0.trans_eq (by
        change (Vector.Dot.dot (conjugateVector v) w).re ^ 2 + (Vector.Dot.dot (conjugateVector v) w).im ^ 2 =
          (Vector.Dot.dot (conjugateVector v) w).re * (Vector.Dot.dot (conjugateVector v) w).re +
          (Vector.Dot.dot (conjugateVector v) w).im * (Vector.Dot.dot (conjugateVector v) w).im
        ring1)
    exact (hSq1.trans_eq hSq2).trans hSq3
  have hCS := hImSq.trans (cauchySchwarz_canonical v w)
  by_cases hv : Norm.vector v = 0
  · rw [hv, mul_zero]; exact Norm.vector_nonnegative w
  · have hvPos : 0 < Norm.vector v :=
      lt_of_le_of_ne (Norm.vector_nonnegative v) (Ne.symm hv)
    have hMul := mul_le_mul_of_nonneg_right_direct hCS (inv_pos_direct hvPos).le
    have hL : (c * Norm.vector v) ^ 2 * (Norm.vector v)⁻¹ = c ^ 2 * Norm.vector v := by
      calc
        (c * Norm.vector v) ^ 2 * (Norm.vector v)⁻¹ =
            c ^ 2 * Norm.vector v * (Norm.vector v * (Norm.vector v)⁻¹) := by ring1
        _ = c ^ 2 * Norm.vector v * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel _ hv]
        _ = c ^ 2 * Norm.vector v := mul_one _
    have hR : Norm.vector v * Norm.vector w * (Norm.vector v)⁻¹ = Norm.vector w := by
      calc
        Norm.vector v * Norm.vector w * (Norm.vector v)⁻¹ =
            Norm.vector w * (Norm.vector v * (Norm.vector v)⁻¹) := by ring1
        _ = Norm.vector w * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel _ hv]
        _ = Norm.vector w := mul_one _
    rwa [hL, hR] at hMul

/-- Uniform endpoint-cap action gap for `Q ± i s G` (`s ∈ [0, 1]`):
if `gQ * ‖v‖² ≤ ‖Q v‖²`, `cG * ‖v‖² ≤ Re⟨v, G v⟩` (`cG > 0`), and `‖G v‖² ≤ M_G * ‖v‖²` (`M_G ≥ 0`),
then `(gQ * cG² / (2 * (cG² + M_G))) * ‖v‖² ≤ ‖(Q ± i s G) v‖²` uniformly for all `s ≥ 0`. -/
theorem hermitian_add_imag_cap_gap {n : Nat} {Q G : SquareMatrix Canonical n}
    (hQ : IsHermitian Q) (hG : IsHermitian G)
    {gQ cG MG : Rational} (hcGPos : 0 < cG) (hMGNonneg : 0 ≤ MG)
    (hGapQ : ∀ v : Data.Vector Canonical n, gQ * Norm.vector v ≤ Norm.vector (matrixVector Q v))
    (hCoerc : ∀ v : Data.Vector Canonical n,
      cG * Norm.vector v ≤ (Vector.Dot.dot (conjugateVector v) (matrixVector G v)).re)
    (hUpperG : ∀ v : Data.Vector Canonical n, Norm.vector (matrixVector G v) ≤ MG * Norm.vector v)
    (s sgn : Rational) (hsNonneg : 0 ≤ s) (hSgn : sgn ^ 2 = 1) (v : Data.Vector Canonical n) :
    (gQ * cG ^ 2 / (2 * (cG ^ 2 + MG))) * Norm.vector v ≤
      Norm.vector (matrixVector
        (SquareMatrix.add Q (SquareMatrix.Arithmetic.scale ⟨0, sgn⟩ (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ G))) v) := by
  let sG := SquareMatrix.Arithmetic.scale ⟨s, 0⟩ G
  let w := matrixVector (SquareMatrix.add Q (SquareMatrix.Arithmetic.scale ⟨0, sgn⟩ sG)) v
  have hsGHerm : IsHermitian sG := by
    apply (isHermitian_iff_adjoint _).mpr
    have hCS : conj (⟨s, 0⟩ : Canonical) = ⟨s, 0⟩ := Gaussian.Basic.ext rfl (by change -(0 : Rational) = 0; ring1)
    rw [adjoint_scale, hCS, (isHermitian_iff_adjoint G).mp hG]
  have hsGCoerc (u : Data.Vector Canonical n) :
      (s * cG) * Norm.vector u ≤ (Vector.Dot.dot (conjugateVector u) (matrixVector sG u)).re := by
    have hDot : Vector.Dot.dot (conjugateVector u) (matrixVector sG u) =
        (⟨s, 0⟩ : Canonical) * Vector.Dot.dot (conjugateVector u) (matrixVector G u) := by
      have hVec : matrixVector sG u =
          Data.Vector.Basic.vectorOfFn (fun r => (⟨s, 0⟩ : Canonical) * matrixVector G u r) := by
        apply Data.Vector.Basic.vector_ext; intro r
        rw [matrixVector_apply, Data.Vector.Basic.vectorOfFn_apply, matrixVector_apply, ← sumFin_mul_left]
        apply sumFin_congr; intro k; rw [SquareMatrix.Arithmetic.scale_apply]; ring1
      rw [hVec]; unfold Vector.Dot.dot; rw [← sumFin_mul_left]
      apply sumFin_congr; intro r; rw [Data.Vector.Basic.vectorOfFn_apply]; ring1
    rw [hDot]
    have hRe : ((⟨s, 0⟩ : Canonical) * Vector.Dot.dot (conjugateVector u) (matrixVector G u)).re =
        s * (Vector.Dot.dot (conjugateVector u) (matrixVector G u)).re := by
      change s * _ - 0 * _ = _; ring1
    rw [hRe, mul_assoc]
    exact mul_le_mul_of_nonneg_left_direct (hCoerc u) hsNonneg
  have hIne1 : (s * cG) ^ 2 * Norm.vector v ≤ Norm.vector w :=
    hermitian_add_imag_coercive_gap hQ hsGHerm (mul_nonneg_direct hsNonneg hcGPos.le) hsGCoerc sgn hSgn v
  have hTri : Norm.vector (matrixVector Q v) ≤
      2 * Norm.vector w + 2 * (s ^ 2 * MG * Norm.vector v) := by
    have hVecEq (r : Fin n) : matrixVector Q v r =
        w r + (⟨0, -sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) * matrixVector G v r) := by
      dsimp only [w, sG]
      rw [matrixVector_apply, matrixVector_apply, matrixVector_apply,
        ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
      apply sumFin_congr; intro k
      rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply]
      have hZero : (⟨0, sgn⟩ : Canonical) + ⟨0, -sgn⟩ = 0 :=
        Gaussian.Basic.ext (by change (0 : Rational) + 0 = 0; ring1) (by change sgn + -sgn = 0; ring1)
      calc
        Q r k * v k = Q r k * v k + ((⟨0, sgn⟩ : Canonical) + ⟨0, -sgn⟩) * ((⟨s, 0⟩ : Canonical) * (G r k * v k)) := by
          rw [hZero, zero_mul, add_zero]
        _ = _ := by ring1
    have hSumLe : Norm.vector (matrixVector Q v) ≤
        2 * Norm.vector w + 2 * (s ^ 2 * Norm.vector (matrixVector G v)) := by
      unfold Norm.vector
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
      apply sumFin_le; intro r
      rw [hVecEq r]
      have h2 := normSq_add_le_two (w r) ((⟨0, -sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) * matrixVector G v r))
      have hNormI : normSq (⟨0, -sgn⟩ : Canonical) = 1 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        calc (0 : Rational) * 0 + (-sgn) * (-sgn) = sgn ^ 2 := by ring1
          _ = 1 := hSgn
      have hNormS : normSq (⟨s, 0⟩ : Canonical) = s ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change s * s + 0 * 0 = s ^ 2; ring1
      rw [Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul, hNormI, hNormS, one_mul] at h2
      exact h2
    have hStep : 2 * (s ^ 2 * Norm.vector (matrixVector G v)) ≤ 2 * (s ^ 2 * MG * Norm.vector v) :=
      (mul_le_mul_of_nonneg_left_direct
        (mul_le_mul_of_nonneg_left_direct (hUpperG v) (sq_nonneg_direct s))
        (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1)
    exact hSumLe.trans (add_le_add_direct (Basic.le_refl _) hStep)
  have hIne2 : gQ * Norm.vector v ≤ 2 * Norm.vector w + 2 * (s ^ 2 * MG * Norm.vector v) :=
    (hGapQ v).trans hTri
  have hcG2Pos : 0 < cG ^ 2 := exact_rational_sq_pos hcGPos.ne.symm
  have hDenomPos : 0 < 2 * (cG ^ 2 + MG) := by
    have hSumPos : 0 < cG ^ 2 + MG := by
      have h := add_le_add_direct (Basic.le_refl (cG ^ 2)) hMGNonneg
      rw [add_zero] at h; exact hcG2Pos.trans_le h
    exact mul_pos_direct (by decide : (0 : Rational) < 2) hSumPos
  have hComb : gQ * cG ^ 2 * Norm.vector v ≤ 2 * (cG ^ 2 + MG) * Norm.vector w := by
    have hA := mul_le_mul_of_nonneg_left_direct hIne1 (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) hMGNonneg)
    have hB := mul_le_mul_of_nonneg_left_direct hIne2 hcG2Pos.le
    have hSum := add_le_add_direct hA hB
    have hL : 2 * MG * ((s * cG) ^ 2 * Norm.vector v) + cG ^ 2 * (gQ * Norm.vector v) =
        gQ * cG ^ 2 * Norm.vector v + 2 * MG * s ^ 2 * cG ^ 2 * Norm.vector v := by ring1
    have hR : 2 * MG * Norm.vector w + cG ^ 2 * (2 * Norm.vector w + 2 * (s ^ 2 * MG * Norm.vector v)) =
        2 * (cG ^ 2 + MG) * Norm.vector w + 2 * MG * s ^ 2 * cG ^ 2 * Norm.vector v := by ring1
    rw [hL, hR] at hSum
    have hSub := add_le_add_direct hSum (Basic.le_refl (-(2 * MG * s ^ 2 * cG ^ 2 * Norm.vector v)))
    have hL2 : (gQ * cG ^ 2 * Norm.vector v + 2 * MG * s ^ 2 * cG ^ 2 * Norm.vector v) +
        -(2 * MG * s ^ 2 * cG ^ 2 * Norm.vector v) = gQ * cG ^ 2 * Norm.vector v := by ring1
    have hR2 : (2 * (cG ^ 2 + MG) * Norm.vector w + 2 * MG * s ^ 2 * cG ^ 2 * Norm.vector v) +
        -(2 * MG * s ^ 2 * cG ^ 2 * Norm.vector v) = 2 * (cG ^ 2 + MG) * Norm.vector w := by ring1
    rwa [hL2, hR2] at hSub
  have hDiv := mul_le_mul_of_nonneg_right_direct hComb (inv_pos_direct hDenomPos).le
  have hL : gQ * cG ^ 2 * Norm.vector v * (2 * (cG ^ 2 + MG))⁻¹ =
      (gQ * cG ^ 2 / (2 * (cG ^ 2 + MG))) * Norm.vector v := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
  have hR : 2 * (cG ^ 2 + MG) * Norm.vector w * (2 * (cG ^ 2 + MG))⁻¹ = Norm.vector w := by
    calc
      2 * (cG ^ 2 + MG) * Norm.vector w * (2 * (cG ^ 2 + MG))⁻¹ =
          Norm.vector w * (2 * (cG ^ 2 + MG) * (2 * (cG ^ 2 + MG))⁻¹) := by ring1
      _ = Norm.vector w * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel _ hDenomPos.ne.symm]
      _ = Norm.vector w := mul_one _
  rwa [hL, hR] at hDiv

/-- Operator norm squared upper bound for any matrix `A` from its Frobenius norm squared:
`‖A v‖² ≤ (∑_{r, c} |A_{r c}|²) * ‖v‖²`. -/
private theorem matrixVector_norm_le_frob {n : Nat} (A : SquareMatrix Canonical n) (v : Data.Vector Canonical n) :
    Norm.vector (matrixVector A v) ≤
      (sumFin fun r : Fin n => sumFin fun c : Fin n => normSq (A r c)) * Norm.vector v := by
  unfold Norm.vector
  rw [← sumFin_mul_right]
  apply Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le; intro r
  let rowConj : Data.Vector Canonical n := Data.Vector.Basic.vectorOfFn fun c => conj (A r c)
  have hEntry : matrixVector A v r = Vector.Dot.dot (conjugateVector rowConj) v := by
    rw [matrixVector_apply]; unfold Vector.Dot.dot
    apply sumFin_congr; intro c
    unfold conjugateVector rowConj
    rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply, Gaussian.Basic.conj_conj]
  have hRowNorm : Norm.vector rowConj = sumFin (fun c : Fin n => normSq (A r c)) := by
    unfold Norm.vector rowConj
    apply sumFin_congr; intro c
    rw [Data.Vector.Basic.vectorOfFn_apply, Gaussian.Norm.Basic.normSq_eq_canonical,
      Gaussian.Norm.Basic.normSq_eq_canonical]
    change (A r c).re * (A r c).re + (-(A r c).im) * (-(A r c).im) = (A r c).re * (A r c).re + (A r c).im * (A r c).im
    ring1
  rw [hEntry, ← hRowNorm]
  exact cauchySchwarz_canonical rowConj v

/-! ## Global positive-definite homotopy and Robbin–Salamon crossing theorem -/

/-- Deformed polynomial Gram matrix `G_r(t) = (1 - r) I + r (Y(t)^* Y(t))` on a `LagrangianPiece n`. -/
private def gramDeformPoly {n : Nat} (r : Rational) (p : LagrangianPiece n) :
    SquareMatrix (DensePolynomial Canonical) n :=
  addPolyMatrix (constPolyMatrix (scaleIdentity ⟨1 - r, 0⟩))
    (constMulPolyMatrix (scaleIdentity ⟨r, 0⟩) (polyMatMul (polyAdjoint p.yEntries) p.yEntries))

/-- Scalar deformed Gram matrix `G_r(Y) = (1 - r) I + r (Y^* Y)`. -/
private def gramDeformScalar {n : Nat} (r : Rational) (Y : SquareMatrix Canonical n) :
    SquareMatrix Canonical n :=
  SquareMatrix.add (scaleIdentity ⟨1 - r, 0⟩) (SquareMatrix.Arithmetic.scale ⟨r, 0⟩ (mul (adjoint Y) Y))

/-- Evaluating `gramDeformPoly r p` at real `t` yields `gramDeformScalar r (p.evalY t)`. -/
private theorem eval_gramDeformPoly {n : Nat} (r : Rational) (p : LagrangianPiece n) (t : Rational) :
    Evaluation.evalMatrix ⟨t, 0⟩ (gramDeformPoly r p) = gramDeformScalar r (p.evalY t) := by
  unfold gramDeformPoly gramDeformScalar
  rw [eval_addPolyMatrix, eval_constPolyMatrix, eval_constMulPolyMatrix, eval_polyMatMul,
    eval_polyAdjoint, ← scale_eq_mul_scaleIdentity]
  rfl

/-- `gramDeformScalar r Y` is Hermitian for every `r : Rational`. -/
private theorem gramDeformScalar_hermitian {n : Nat} (r : Rational) (Y : SquareMatrix Canonical n) :
    IsHermitian (gramDeformScalar r Y) := by
  apply (isHermitian_iff_adjoint _).mpr
  unfold gramDeformScalar
  have hC (x : Rational) : conj (⟨x, 0⟩ : Canonical) = ⟨x, 0⟩ :=
    Gaussian.Basic.ext rfl (by change -(0 : Rational) = 0; ring1)
  have hS : adjoint (scaleIdentity (⟨1 - r, 0⟩ : Canonical) : SquareMatrix Canonical n) =
      scaleIdentity ⟨1 - r, 0⟩ := by
    apply SquareMatrix.matrix_ext; intro i j
    rw [adjoint_apply, scaleIdentity_apply, scaleIdentity_apply]
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, hC]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Gaussian.Basic.conj_zero]
  rw [adjoint_add, hS, adjoint_scale, hC, adjoint_mul, adjoint_adjoint]

/-- Coercivity of `gramDeformScalar r Y` for `r ∈ [0, 1]` when `Y` has action gap `gY > 0`:
`min 1 gY * ‖v‖² ≤ Re⟨v, G_r(Y) v⟩`. -/
private theorem gramDeformScalar_coercive {n : Nat} {Y : SquareMatrix Canonical n} {gY : Rational}
    (gapY : ∀ v : Data.Vector Canonical n, gY * Norm.vector v ≤ Norm.vector (matrixVector Y v))
    {r : Rational} (hr : (0 : Rational) ≤ r ∧ r ≤ 1) (v : Data.Vector Canonical n) :
    min 1 gY * Norm.vector v ≤
      (Vector.Dot.dot (conjugateVector v) (matrixVector (gramDeformScalar r Y) v)).re := by
  have hDot : Vector.Dot.dot (conjugateVector v) (matrixVector (gramDeformScalar r Y) v) =
      ⟨(1 - r) * Norm.vector v + r * Norm.vector (matrixVector Y v), 0⟩ := by
    have hVec (i : Fin n) : matrixVector (gramDeformScalar r Y) v i =
        (⟨1 - r, 0⟩ : Canonical) * v i + (⟨r, 0⟩ : Canonical) * matrixVector (mul (adjoint Y) Y) v i := by
      unfold gramDeformScalar
      rw [matrixVector_apply, matrixVector_apply, ← sumFin_mul_left]
      have hSplit : sumFin (fun k : Fin n =>
          (SquareMatrix.add (scaleIdentity ⟨1 - r, 0⟩)
            (SquareMatrix.Arithmetic.scale ⟨r, 0⟩ (mul (adjoint Y) Y))) i k * v k) =
          sumFin (fun k : Fin n => (scaleIdentity (⟨1 - r, 0⟩ : Canonical) : SquareMatrix Canonical n) i k * v k) +
          sumFin (fun k : Fin n => (⟨r, 0⟩ : Canonical) * (mul (adjoint Y) Y i k * v k)) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro k
        rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply]; ring1
      rw [hSplit]
      congr 1
      have hId : sumFin (fun k : Fin n =>
            (scaleIdentity (⟨1 - r, 0⟩ : Canonical) : SquareMatrix Canonical n) i k * v k) =
          sumFin (fun k : Fin n => if k = i then (⟨1 - r, 0⟩ : Canonical) * v i else 0) := by
        apply sumFin_congr; intro k; rw [scaleIdentity_apply]
        by_cases h : k = i
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
      rw [hId, sumFin_ite_eq]
    have hG : Vector.Dot.dot (conjugateVector v) (matrixVector (mul (adjoint Y) Y) v) =
        ⟨Norm.vector (matrixVector Y v), 0⟩ := by
      rw [matrixVector_mul, ← dot_vectorMatrix_matrixVector, ← conjugateVector_matrixVector]
      unfold Vector.Dot.dot Norm.vector
      have hEq : ∀ {m : Nat} (w : Data.Vector Canonical m),
          sumFin (fun i : Fin m => conjugateVector w i * w i) = ⟨sumFin (fun i : Fin m => normSq (w i)), 0⟩ := by
        intro m w
        have hTerm (i : Fin m) : conjugateVector w i * w i = ⟨normSq (w i), 0⟩ := by
          unfold conjugateVector; rw [Data.Vector.Basic.vectorOfFn_apply]
          rw [mul_comm]; change w i * Canonical.conj (w i) = _
          rw [Gaussian.Basic.Canonical.mul_conj, Gaussian.Norm.Basic.normSq_eq_canonical]
        have hSumC : ∀ {k : Nat} (f : Fin k → Rational),
            sumFin (fun i => (⟨f i, 0⟩ : Canonical)) = ⟨sumFin f, 0⟩ := by
          intro k f
          induction k with
          | zero => rfl
          | succ k' ih =>
              rw [sumFin_succ, sumFin_succ, ih]
              exact Gaussian.Basic.ext rfl (by change (0 : Rational) + 0 = 0; ring1)
        exact (sumFin_congr hTerm).trans (hSumC _)
      exact hEq (matrixVector Y v)
    have hSelf : Vector.Dot.dot (conjugateVector v) v = ⟨Norm.vector v, 0⟩ := by
      unfold Vector.Dot.dot Norm.vector
      have hTerm (i : Fin n) : conjugateVector v i * v i = ⟨normSq (v i), 0⟩ := by
        unfold conjugateVector; rw [Data.Vector.Basic.vectorOfFn_apply]
        rw [mul_comm]; change v i * Canonical.conj (v i) = _
        rw [Gaussian.Basic.Canonical.mul_conj, Gaussian.Norm.Basic.normSq_eq_canonical]
      have hSumC : ∀ {k : Nat} (f : Fin k → Rational),
          sumFin (fun i => (⟨f i, 0⟩ : Canonical)) = ⟨sumFin f, 0⟩ := by
        intro k f
        induction k with
        | zero => rfl
        | succ k' ih =>
            rw [sumFin_succ, sumFin_succ, ih]
            exact Gaussian.Basic.ext rfl (by change (0 : Rational) + 0 = 0; ring1)
      exact (sumFin_congr hTerm).trans (hSumC _)
    have hDotSplit : Vector.Dot.dot (conjugateVector v) (matrixVector (gramDeformScalar r Y) v) =
        (⟨1 - r, 0⟩ : Canonical) * Vector.Dot.dot (conjugateVector v) v +
        (⟨r, 0⟩ : Canonical) * Vector.Dot.dot (conjugateVector v) (matrixVector (mul (adjoint Y) Y) v) := by
      unfold Vector.Dot.dot
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
      apply sumFin_congr; intro i
      rw [hVec i]; ring1
    rw [hDotSplit, hSelf, hG]
    apply Gaussian.Basic.ext
    · change ((1 - r) * Norm.vector v - 0 * 0) + (r * Norm.vector (matrixVector Y v) - 0 * 0) = _; ring1
    · change ((1 - r) * 0 + 0 * Norm.vector v) + (r * 0 + 0 * Norm.vector (matrixVector Y v)) = 0; ring1
  rw [hDot]
  change min 1 gY * Norm.vector v ≤ (1 - r) * Norm.vector v + r * Norm.vector (matrixVector Y v)
  have h1 := mul_le_mul_of_nonneg_left_direct
    (mul_le_mul_of_nonneg_right_direct (Basic.min_le_left 1 gY) (Norm.vector_nonnegative v))
    (sub_nonneg_direct hr.2)
  have h2 := mul_le_mul_of_nonneg_left_direct
    ((mul_le_mul_of_nonneg_right_direct (Basic.min_le_right 1 gY) (Norm.vector_nonnegative v)).trans (gapY v))
    hr.1
  have hEq : min 1 gY * Norm.vector v =
      (1 - r) * (min 1 gY * Norm.vector v) + r * (min 1 gY * Norm.vector v) := by ring1
  rw [one_mul] at h1
  exact hEq.trans_le (add_le_add_direct h1 h2)

/-- Deformed `ClearEdge` along a single `LagrangianPiece n` at homotopy parameter `r ∈ [0, 1]`:
`t ↦ souriauRay (Q(t)) (G_r(t))`. -/
private def deformPieceEdge {n : Nat} (p : LagrangianPiece n) {gY : Rational} (gYPos : 0 < gY)
    (gapY : ∀ t : Rational, p.start ≤ t ∧ t ≤ p.stop →
      ∀ v : Data.Vector Canonical n, gY * Norm.vector v ≤ Norm.vector (matrixVector (p.evalY t) v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) : ClearEdge :=
  let cG : Rational := min 1 gY
  have hcGPos : 0 < cG := Basic.lt_min (by decide) gYPos
  have hcG2Pos : 0 < cG ^ 2 := exact_rational_sq_pos hcGPos.ne.symm
  let eMinus := detClearEdge (polyMinusImag (crossingFormPiece p).entries (gramDeformPoly r p))
    p.start p.stop p.ordered true ((cG ^ 2) ^ n) (pow_pos_direct hcG2Pos n)
    (fun t ht => by
      rw [eval_polyMinusImag, eval_gramDeformPoly]
      have hQ : IsHermitian (Evaluation.evalMatrix ⟨t, 0⟩ (crossingFormPiece p).entries) :=
        (crossingFormPiece p).eval_hermitian (crossingFormPiece_hermitian p) t
      have hG := gramDeformScalar_hermitian r (p.evalY t)
      exact det_normSq_lower_of_actionGap _ hcG2Pos (fun v => by
        have hM : minusImag (Evaluation.evalMatrix ⟨t, 0⟩ (crossingFormPiece p).entries)
              (gramDeformScalar r (p.evalY t)) =
            SquareMatrix.add (Evaluation.evalMatrix ⟨t, 0⟩ (crossingFormPiece p).entries)
              (SquareMatrix.Arithmetic.scale ⟨0, -1⟩ (gramDeformScalar r (p.evalY t))) := by
          apply SquareMatrix.matrix_ext; intro i j
          rw [minusImag_apply, SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply]
        rw [hM]
        exact hermitian_add_imag_coercive_gap hQ hG hcGPos.le
          (gramDeformScalar_coercive (gapY t ht) hr) (-1) (by decide) v))
  let ePlus := detClearEdge (polyPlusImag (crossingFormPiece p).entries (gramDeformPoly r p))
    p.start p.stop p.ordered true ((cG ^ 2) ^ n) (pow_pos_direct hcG2Pos n)
    (fun t ht => by
      rw [eval_polyPlusImag, eval_gramDeformPoly]
      have hQ : IsHermitian (Evaluation.evalMatrix ⟨t, 0⟩ (crossingFormPiece p).entries) :=
        (crossingFormPiece p).eval_hermitian (crossingFormPiece_hermitian p) t
      have hG := gramDeformScalar_hermitian r (p.evalY t)
      exact det_normSq_lower_of_actionGap _ hcG2Pos (fun v => by
        have hP : plusImag (Evaluation.evalMatrix ⟨t, 0⟩ (crossingFormPiece p).entries)
              (gramDeformScalar r (p.evalY t)) =
            SquareMatrix.add (Evaluation.evalMatrix ⟨t, 0⟩ (crossingFormPiece p).entries)
              (SquareMatrix.Arithmetic.scale ⟨0, 1⟩ (gramDeformScalar r (p.evalY t))) := by
          apply SquareMatrix.matrix_ext; intro i j
          rw [plusImag_apply, SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply]
        rw [hP]
        exact hermitian_add_imag_coercive_gap hQ hG hcGPos.le
          (gramDeformScalar_coercive (gapY t ht) hr) 1 (by decide) v))
  eMinus.mul (conjEdge ePlus)
    ((detClearEdge_lower _ _ _ _ _ _ _ _).trans (detClearEdge_lower _ _ _ _ _ _ _ _).symm)
    ((detClearEdge_upper _ _ _ _ _ _ _ _).trans (detClearEdge_upper _ _ _ _ _ _ _ _).symm)
    ((detClearEdge_forward _ _ _ _ _ _ _ _).trans (detClearEdge_forward _ _ _ _ _ _ _ _).symm)

private theorem deformPieceEdge_lower {n : Nat} (p : LagrangianPiece n) {gY : Rational} (gYPos : 0 < gY)
    (gapY : ∀ t, p.start ≤ t ∧ t ≤ p.stop → ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (p.evalY t) v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) :
    (deformPieceEdge p gYPos gapY r hr).lower = p.start := by
  unfold deformPieceEdge; rw [mulEdge_lower, detClearEdge_lower]

private theorem deformPieceEdge_upper {n : Nat} (p : LagrangianPiece n) {gY : Rational} (gYPos : 0 < gY)
    (gapY : ∀ t, p.start ≤ t ∧ t ≤ p.stop → ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (p.evalY t) v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) :
    (deformPieceEdge p gYPos gapY r hr).upper = p.stop := by
  unfold deformPieceEdge; rw [mulEdge_upper, detClearEdge_upper]

private theorem deformPieceEdge_forward {n : Nat} (p : LagrangianPiece n) {gY : Rational} (gYPos : 0 < gY)
    (gapY : ∀ t, p.start ≤ t ∧ t ≤ p.stop → ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (p.evalY t) v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) :
    (deformPieceEdge p gYPos gapY r hr).forward = true := by
  unfold deformPieceEdge; rw [mulEdge_forward, detClearEdge_forward]

private theorem deformPieceEdge_evalAt {n : Nat} (p : LagrangianPiece n) {gY : Rational} (gYPos : 0 < gY)
    (gapY : ∀ t, p.start ≤ t ∧ t ≤ p.stop → ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (p.evalY t) v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) (t : Rational) :
    (deformPieceEdge p gYPos gapY r hr).evalAt t =
      souriauRay (mul (adjoint (p.evalY t)) (p.evalX t)) (gramDeformScalar r (p.evalY t)) := by
  unfold deformPieceEdge souriauRay
  rw [mulEdge_evalAt, conjEdge_evalAt, detClearEdge_evalAt, detClearEdge_evalAt,
    eval_polyMinusImag, eval_polyPlusImag, eval_gramDeformPoly]
  have hQ : Evaluation.evalMatrix ⟨t, 0⟩ (crossingFormPiece p).entries =
      mul (adjoint (p.evalY t)) (p.evalX t) := crossingFormPiece_eval p t
  rw [hQ]

private theorem deformPieceEdge_startVal {n : Nat} (p : LagrangianPiece n) {gY : Rational} (gYPos : 0 < gY)
    (gapY : ∀ t, p.start ≤ t ∧ t ≤ p.stop → ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (p.evalY t) v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) :
    (deformPieceEdge p gYPos gapY r hr).startVal =
      souriauRay (mul (adjoint (p.evalY p.start)) (p.evalX p.start)) (gramDeformScalar r (p.evalY p.start)) := by
  have hP : (deformPieceEdge p gYPos gapY r hr).startParam = p.start := by
    unfold ClearEdge.startParam; rw [deformPieceEdge_forward, ite_eq_left rfl, deformPieceEdge_lower]
  unfold ClearEdge.startVal; rw [hP, deformPieceEdge_evalAt]

private theorem deformPieceEdge_stopVal {n : Nat} (p : LagrangianPiece n) {gY : Rational} (gYPos : 0 < gY)
    (gapY : ∀ t, p.start ≤ t ∧ t ≤ p.stop → ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (p.evalY t) v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) :
    (deformPieceEdge p gYPos gapY r hr).stopVal =
      souriauRay (mul (adjoint (p.evalY p.stop)) (p.evalX p.stop)) (gramDeformScalar r (p.evalY p.stop)) := by
  have hP : (deformPieceEdge p gYPos gapY r hr).stopParam = p.stop := by
    unfold ClearEdge.stopParam; rw [deformPieceEdge_forward, ite_eq_left rfl, deformPieceEdge_upper]
  unfold ClearEdge.stopVal; rw [hP, deformPieceEdge_evalAt]

/-- Deformed open chain along `path` at homotopy parameter `r ∈ [0, 1]`. -/
private def deformPathChain {n : Nat} {gY : Rational} (gYPos : 0 < gY)
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) :
    {piece : LagrangianPiece n} → {tail : List (LagrangianPiece n)} →
    (path : LagrangianPath (piece :: tail)) →
    (gapY : ∀ q ∈ piece :: tail, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (q.evalY t) v)) →
    ClearChain
      (souriauRay (mul (adjoint path.startY) path.startX) (gramDeformScalar r path.startY))
      (souriauRay (mul (adjoint path.stopY) path.stopX) (gramDeformScalar r path.stopY))
  | piece, [], .single _, gapY =>
      let e := deformPieceEdge piece gYPos (gapY piece (List.Mem.head _)) r hr
      .cons e (deformPieceEdge_startVal piece gYPos _ r hr)
        (ClearChain.transportStop (deformPieceEdge_stopVal piece gYPos _ r hr) (.nil e.stopVal))
  | piece, next :: _, .cons _ _ _ joinX joinY tailPath, gapY =>
      let e := deformPieceEdge piece gYPos (gapY piece (List.Mem.head _)) r hr
      have hJoin : e.stopVal =
          souriauRay (mul (adjoint tailPath.startY) tailPath.startX) (gramDeformScalar r tailPath.startY) := by
        dsimp only [e]; rw [deformPieceEdge_stopVal]
        change souriauRay (mul (adjoint (piece.evalY piece.stop)) (piece.evalX piece.stop))
          (gramDeformScalar r (piece.evalY piece.stop)) =
          souriauRay (mul (adjoint (next.evalY next.start)) (next.evalX next.start))
            (gramDeformScalar r (next.evalY next.start))
        rw [joinX, joinY]
      .cons e (deformPieceEdge_startVal piece gYPos _ r hr)
        (ClearChain.transportStart hJoin.symm
          (deformPathChain gYPos r hr tailPath (fun q hq => gapY q (List.Mem.tail _ hq))))

/-- Deformed endpoint cap edge `s ∈ [0, 1] ↦ souriauRay Q (s * G_r(Y))`. -/
private def deformCapEdge {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    {gQ gY : Rational} (gQPos : 0 < gQ) (gYPos : 0 < gY)
    (gapQ : ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint Y) X) v))
    (gapY : ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector Y v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) (fwd : Bool) : ClearEdge :=
  let Q := mul (adjoint Y) X
  let G := gramDeformScalar r Y
  have hQ : IsHermitian Q := by
    apply (isHermitian_iff_adjoint _).mpr; dsimp only [Q]; rw [adjoint_mul, adjoint_adjoint, iso]
  have hG : IsHermitian G := gramDeformScalar_hermitian r Y
  let cG : Rational := min 1 gY
  have hcGPos : 0 < cG := Basic.lt_min (by decide) gYPos
  let MG : Rational := sumFin fun i : Fin n => sumFin fun j : Fin n => normSq (G i j)
  have hMGNonneg : 0 ≤ MG :=
    weight_sum_nonnegative _ (fun i => weight_sum_nonnegative _ (fun j => Gaussian.Norm.Basic.normSq_nonneg _))
  let gCap : Rational := gQ * cG ^ 2 / (2 * (cG ^ 2 + MG))
  have hcG2Pos : 0 < cG ^ 2 := exact_rational_sq_pos hcGPos.ne.symm
  have hDenomPos : 0 < 2 * (cG ^ 2 + MG) := by
    have h := add_le_add_direct (Basic.le_refl (cG ^ 2)) hMGNonneg
    rw [add_zero] at h
    exact mul_pos_direct (by decide : (0 : Rational) < 2) (hcG2Pos.trans_le h)
  have gCapPos : 0 < gCap := div_pos_direct (mul_pos_direct gQPos hcG2Pos) hDenomPos
  let eMinus := detClearEdge (capMinusPoly Q G) 0 1 (by decide) fwd
    (gCap ^ n) (pow_pos_direct gCapPos n)
    (fun s hs => by
      rw [eval_capMinusPoly]
      exact det_normSq_lower_of_actionGap _ gCapPos (fun v => by
        have hM : minusImag Q (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ G) =
            SquareMatrix.add Q (SquareMatrix.Arithmetic.scale ⟨0, -1⟩ (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ G)) := by
          apply SquareMatrix.matrix_ext; intro i j
          rw [minusImag_apply, SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply,
            SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply]
        rw [hM]
        exact hermitian_add_imag_cap_gap hQ hG hcGPos hMGNonneg gapQ
          (gramDeformScalar_coercive gapY hr) (matrixVector_norm_le_frob G) s (-1) hs.1 (by decide) v))
  let ePlus := detClearEdge (capPlusPoly Q G) 0 1 (by decide) fwd
    (gCap ^ n) (pow_pos_direct gCapPos n)
    (fun s hs => by
      rw [eval_capPlusPoly]
      exact det_normSq_lower_of_actionGap _ gCapPos (fun v => by
        have hP : plusImag Q (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ G) =
            SquareMatrix.add Q (SquareMatrix.Arithmetic.scale ⟨0, 1⟩ (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ G)) := by
          apply SquareMatrix.matrix_ext; intro i j
          rw [plusImag_apply, SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply,
            SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply]
        rw [hP]
        exact hermitian_add_imag_cap_gap hQ hG hcGPos hMGNonneg gapQ
          (gramDeformScalar_coercive gapY hr) (matrixVector_norm_le_frob G) s 1 hs.1 (by decide) v))
  eMinus.mul (conjEdge ePlus)
    ((detClearEdge_lower _ _ _ _ _ _ _ _).trans (detClearEdge_lower _ _ _ _ _ _ _ _).symm)
    ((detClearEdge_upper _ _ _ _ _ _ _ _).trans (detClearEdge_upper _ _ _ _ _ _ _ _).symm)
    ((detClearEdge_forward _ _ _ _ _ _ _ _).trans (detClearEdge_forward _ _ _ _ _ _ _ _).symm)

private theorem deformCapEdge_lower {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    {gQ gY : Rational} (gQPos : 0 < gQ) (gYPos : 0 < gY)
    (gapQ : ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint Y) X) v))
    (gapY : ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector Y v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) (fwd : Bool) :
    (deformCapEdge X Y iso gQPos gYPos gapQ gapY r hr fwd).lower = 0 := by
  unfold deformCapEdge; rw [mulEdge_lower, detClearEdge_lower]

private theorem deformCapEdge_upper {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    {gQ gY : Rational} (gQPos : 0 < gQ) (gYPos : 0 < gY)
    (gapQ : ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint Y) X) v))
    (gapY : ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector Y v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) (fwd : Bool) :
    (deformCapEdge X Y iso gQPos gYPos gapQ gapY r hr fwd).upper = 1 := by
  unfold deformCapEdge; rw [mulEdge_upper, detClearEdge_upper]

private theorem deformCapEdge_forward {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    {gQ gY : Rational} (gQPos : 0 < gQ) (gYPos : 0 < gY)
    (gapQ : ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint Y) X) v))
    (gapY : ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector Y v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) (fwd : Bool) :
    (deformCapEdge X Y iso gQPos gYPos gapQ gapY r hr fwd).forward = fwd := by
  unfold deformCapEdge; rw [mulEdge_forward, detClearEdge_forward]

private theorem deformCapEdge_evalAt {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    {gQ gY : Rational} (gQPos : 0 < gQ) (gYPos : 0 < gY)
    (gapQ : ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint Y) X) v))
    (gapY : ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector Y v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) (fwd : Bool) (s : Rational) :
    (deformCapEdge X Y iso gQPos gYPos gapQ gapY r hr fwd).evalAt s =
      souriauRay (mul (adjoint Y) X) (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (gramDeformScalar r Y)) := by
  unfold deformCapEdge souriauRay
  rw [mulEdge_evalAt, conjEdge_evalAt, detClearEdge_evalAt, detClearEdge_evalAt,
    eval_capMinusPoly, eval_capPlusPoly]

private theorem deformCapEdge_startVal_true {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    {gQ gY : Rational} (gQPos : 0 < gQ) (gYPos : 0 < gY)
    (gapQ : ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint Y) X) v))
    (gapY : ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector Y v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) :
    (deformCapEdge X Y iso gQPos gYPos gapQ gapY r hr true).startVal =
      ⟨normSq (scalarDeterminant n (mul (adjoint Y) X)), 0⟩ := by
  have hP : (deformCapEdge X Y iso gQPos gYPos gapQ gapY r hr true).startParam = 0 := by
    unfold ClearEdge.startParam; rw [deformCapEdge_forward, ite_eq_left rfl, deformCapEdge_lower]
  unfold ClearEdge.startVal; rw [hP, deformCapEdge_evalAt]
  have hZ : SquareMatrix.Arithmetic.scale (⟨0, 0⟩ : Canonical) (gramDeformScalar r Y) = matrixOfFn fun _ _ => 0 := by
    apply SquareMatrix.matrix_ext; intro i j
    rw [SquareMatrix.Arithmetic.scale_apply, matrixOfFn_apply]
    change (0 : Canonical) * _ = 0; ring1
  rw [hZ, souriauRay_zero_right]

private theorem deformCapEdge_stopVal_true {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    {gQ gY : Rational} (gQPos : 0 < gQ) (gYPos : 0 < gY)
    (gapQ : ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint Y) X) v))
    (gapY : ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector Y v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) :
    (deformCapEdge X Y iso gQPos gYPos gapQ gapY r hr true).stopVal =
      souriauRay (mul (adjoint Y) X) (gramDeformScalar r Y) := by
  have hP : (deformCapEdge X Y iso gQPos gYPos gapQ gapY r hr true).stopParam = 1 := by
    unfold ClearEdge.stopParam; rw [deformCapEdge_forward, ite_eq_left rfl, deformCapEdge_upper]
  unfold ClearEdge.stopVal; rw [hP, deformCapEdge_evalAt]
  have h1 : SquareMatrix.Arithmetic.scale (⟨1, 0⟩ : Canonical) (gramDeformScalar r Y) = gramDeformScalar r Y := by
    apply SquareMatrix.matrix_ext; intro i j
    rw [SquareMatrix.Arithmetic.scale_apply]; change (1 : Canonical) * _ = _; ring1
  rw [h1]

private theorem deformCapEdge_startVal_false {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    {gQ gY : Rational} (gQPos : 0 < gQ) (gYPos : 0 < gY)
    (gapQ : ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint Y) X) v))
    (gapY : ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector Y v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) :
    (deformCapEdge X Y iso gQPos gYPos gapQ gapY r hr false).startVal =
      souriauRay (mul (adjoint Y) X) (gramDeformScalar r Y) := by
  have hP : (deformCapEdge X Y iso gQPos gYPos gapQ gapY r hr false).startParam = 1 := by
    unfold ClearEdge.startParam
    rw [deformCapEdge_forward, ite_eq_right (by decide : ¬false = true), deformCapEdge_upper]
  unfold ClearEdge.startVal; rw [hP, deformCapEdge_evalAt]
  have h1 : SquareMatrix.Arithmetic.scale (⟨1, 0⟩ : Canonical) (gramDeformScalar r Y) = gramDeformScalar r Y := by
    apply SquareMatrix.matrix_ext; intro i j
    rw [SquareMatrix.Arithmetic.scale_apply]; change (1 : Canonical) * _ = _; ring1
  rw [h1]

private theorem deformCapEdge_stopVal_false {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    {gQ gY : Rational} (gQPos : 0 < gQ) (gYPos : 0 < gY)
    (gapQ : ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint Y) X) v))
    (gapY : ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector Y v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) :
    (deformCapEdge X Y iso gQPos gYPos gapQ gapY r hr false).stopVal =
      ⟨normSq (scalarDeterminant n (mul (adjoint Y) X)), 0⟩ := by
  have hP : (deformCapEdge X Y iso gQPos gYPos gapQ gapY r hr false).stopParam = 0 := by
    unfold ClearEdge.stopParam
    rw [deformCapEdge_forward, ite_eq_right (by decide : ¬false = true), deformCapEdge_lower]
  unfold ClearEdge.stopVal; rw [hP, deformCapEdge_evalAt]
  have hZ : SquareMatrix.Arithmetic.scale (⟨0, 0⟩ : Canonical) (gramDeformScalar r Y) = matrixOfFn fun _ _ => 0 := by
    apply SquareMatrix.matrix_ext; intro i j
    rw [SquareMatrix.Arithmetic.scale_apply, matrixOfFn_apply]
    change (0 : Canonical) * _ = 0; ring1
  rw [hZ, souriauRay_zero_right]

/-- Deformed closed loop at homotopy parameter `r ∈ [0, 1]` interpolating between
`maslovLoop (ofHermitianChain (crossingFormChain path))` (`r = 0`) and
`|det Y|² * maslovLoop path` (`r = 1`). -/
private def deformLoop {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    {gQA gQB gY : Rational} (gQAPos : 0 < gQA) (gQBPos : 0 < gQB) (gYPos : 0 < gY)
    (gapQA : ∀ v, gQA * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint path.startY) path.startX) v))
    (gapQB : ∀ v, gQB * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint path.stopY) path.stopX) v))
    (gapY : ∀ q ∈ piece :: tail, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (q.evalY t) v))
    (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) : ClosedLoop :=
  let mainChain := deformPathChain gYPos r hr path gapY
  have gapYA : ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector path.startY v) :=
    gapY piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩
  have gapYB : ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector path.stopY v) :=
    gapY path.lastPiece (lastPiece_mem path) path.lastPiece.stop ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩
  let closeCap := deformCapEdge path.stopX path.stopY (stop_isotropic path) gQBPos gYPos gapQB gapYB r hr false
  let openCap := deformCapEdge path.startX path.startY (start_isotropic path) gQAPos gYPos gapQA gapYA r hr true
  let rB := normSq (scalarDeterminant n (mul (adjoint path.stopY) path.stopX))
  let rA := normSq (scalarDeterminant n (mul (adjoint path.startY) path.startX))
  have rBPos : 0 < rB := (pow_pos_direct gQBPos n).trans_le (det_normSq_lower_of_actionGap _ gQBPos gapQB)
  have rAPos : 0 < rA := (pow_pos_direct gQAPos n).trans_le (det_normSq_lower_of_actionGap _ gQAPos gapQA)
  let bridge := positiveRealBridge rB rA rBPos rAPos
  let openChain : ClearChain bridge.stopVal
      (souriauRay (mul (adjoint path.startY) path.startX) (gramDeformScalar r path.startY)) :=
    .cons openCap
      ((deformCapEdge_startVal_true _ _ _ _ _ _ _ _ _).trans (positiveRealBridge_stopVal rB rA rBPos rAPos).symm)
      (ClearChain.transportStop (deformCapEdge_stopVal_true _ _ _ _ _ _ _ _ _) (.nil openCap.stopVal))
  let closingChain : ClearChain
      (souriauRay (mul (adjoint path.stopY) path.stopX) (gramDeformScalar r path.stopY))
      (souriauRay (mul (adjoint path.startY) path.startX) (gramDeformScalar r path.startY)) :=
    .cons closeCap (deformCapEdge_startVal_false _ _ _ _ _ _ _ _ _)
      (.cons bridge
        ((positiveRealBridge_startVal rB rA rBPos rAPos).trans (deformCapEdge_stopVal_false _ _ _ _ _ _ _ _ _).symm)
        openChain)
  ⟨souriauRay (mul (adjoint path.startY) path.startX) (gramDeformScalar r path.startY),
    mainChain.append closingChain⟩

/-- Synchronize two `deformPathChain`s at parameters `r1, r2 ∈ [0, 1]`. -/
private def syncDeformPathChains {n : Nat} {gY : Rational} (gYPos : 0 < gY)
    (r1 r2 : Rational) (hr1 : (0 : Rational) ≤ r1 ∧ r1 ≤ 1) (hr2 : (0 : Rational) ≤ r2 ∧ r2 ≤ 1) :
    {piece : LagrangianPiece n} → {tail : List (LagrangianPiece n)} →
    (path : LagrangianPath (piece :: tail)) →
    (gapY : ∀ q ∈ piece :: tail, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (q.evalY t) v)) →
    SyncChains (deformPathChain gYPos r1 hr1 path gapY) (deformPathChain gYPos r2 hr2 path gapY)
  | piece, [], .single _, _gapY =>
      .cons
        ((deformPieceEdge_lower piece gYPos _ r1 hr1).trans (deformPieceEdge_lower piece gYPos _ r2 hr2).symm)
        ((deformPieceEdge_upper piece gYPos _ r1 hr1).trans (deformPieceEdge_upper piece gYPos _ r2 hr2).symm)
        ((deformPieceEdge_forward piece gYPos _ r1 hr1).trans (deformPieceEdge_forward piece gYPos _ r2 hr2).symm)
        (SyncChains.castStop (deformPieceEdge_stopVal piece gYPos _ r1 hr1)
          (deformPieceEdge_stopVal piece gYPos _ r2 hr2) (.nil _ _))
  | piece, _ :: _, .cons _ _ _ _ _ tailPath, gapY =>
      .cons
        ((deformPieceEdge_lower piece gYPos _ r1 hr1).trans (deformPieceEdge_lower piece gYPos _ r2 hr2).symm)
        ((deformPieceEdge_upper piece gYPos _ r1 hr1).trans (deformPieceEdge_upper piece gYPos _ r2 hr2).symm)
        ((deformPieceEdge_forward piece gYPos _ r1 hr1).trans (deformPieceEdge_forward piece gYPos _ r2 hr2).symm)
        (SyncChains.castStart _ _
          (syncDeformPathChains gYPos r1 r2 hr1 hr2 tailPath (fun q hq => gapY q (List.Mem.tail _ hq))))

/-- Synchronize `deformPathChain` at `r = 1` with `pathSouriauChain path`. -/
private def syncDeform1WithPath {n : Nat} {gY : Rational} (gYPos : 0 < gY) :
    {piece : LagrangianPiece n} → {tail : List (LagrangianPiece n)} →
    (path : LagrangianPath (piece :: tail)) →
    (gapY : ∀ q ∈ piece :: tail, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (q.evalY t) v)) →
    SyncChains (pathSouriauChain path) (deformPathChain gYPos 1 ⟨by decide, Basic.le_refl 1⟩ path gapY)
  | piece, [], .single _, _gapY =>
      .cons
        ((pieceSouriauEdge_lower piece).trans (deformPieceEdge_lower piece gYPos _ 1 _).symm)
        ((pieceSouriauEdge_upper piece).trans (deformPieceEdge_upper piece gYPos _ 1 _).symm)
        ((pieceSouriauEdge_forward piece).trans (deformPieceEdge_forward piece gYPos _ 1 _).symm)
        (SyncChains.castStop (pieceSouriauEdge_stopVal piece) (deformPieceEdge_stopVal piece gYPos _ 1 _) (.nil _ _))
  | piece, _ :: _, .cons _ _ _ _ _ tailPath, gapY =>
      .cons
        ((pieceSouriauEdge_lower piece).trans (deformPieceEdge_lower piece gYPos _ 1 _).symm)
        ((pieceSouriauEdge_upper piece).trans (deformPieceEdge_upper piece gYPos _ 1 _).symm)
        ((pieceSouriauEdge_forward piece).trans (deformPieceEdge_forward piece gYPos _ 1 _).symm)
        (SyncChains.castStart _ _
          (syncDeform1WithPath gYPos tailPath (fun q hq => gapY q (List.Mem.tail _ hq))))

/-- Synchronize `deformPathChain` at `r = 0` with `pathSouriauChain (ofHermitianChain (crossingFormChain path))`. -/
private def syncDeform0WithCrossing {n : Nat} {gY : Rational} (gYPos : 0 < gY) :
    {piece : LagrangianPiece n} → {tail : List (LagrangianPiece n)} →
    (path : LagrangianPath (piece :: tail)) →
    (gapY : ∀ q ∈ piece :: tail, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (q.evalY t) v)) →
    SyncChains
      (pathSouriauChain (ofHermitianChain (crossingFormChain path)))
      (deformPathChain gYPos 0 ⟨Basic.le_refl 0, by decide⟩ path gapY)
  | piece, [], .single _, _gapY =>
      .cons
        ((pieceSouriauEdge_lower _).trans (deformPieceEdge_lower piece gYPos _ 0 _).symm)
        ((pieceSouriauEdge_upper _).trans (deformPieceEdge_upper piece gYPos _ 0 _).symm)
        ((pieceSouriauEdge_forward _).trans (deformPieceEdge_forward piece gYPos _ 0 _).symm)
        (SyncChains.castStop (pieceSouriauEdge_stopVal _) (deformPieceEdge_stopVal piece gYPos _ 0 _) (.nil _ _))
  | piece, _ :: _, .cons _ _ _ _ _ tailPath, gapY =>
      .cons
        ((pieceSouriauEdge_lower _).trans (deformPieceEdge_lower piece gYPos _ 0 _).symm)
        ((pieceSouriauEdge_upper _).trans (deformPieceEdge_upper piece gYPos _ 0 _).symm)
        ((pieceSouriauEdge_forward _).trans (deformPieceEdge_forward piece gYPos _ 0 _).symm)
        (SyncChains.castStart _ _
          (syncDeform0WithCrossing gYPos tailPath (fun q hq => gapY q (List.Mem.tail _ hq))))

/-- Helper: `SyncChains.PositiveDot` for a `cons` step using `evalAt` without unfolding edges. -/
private theorem syncChains_posDot_cons {a1 c1 a2 c2 : Canonical}
    {e1 e2 : ClearEdge} {hS1 : e1.startVal = a1} {hS2 : e2.startVal = a2}
    {r1 : ClearChain e1.stopVal c1} {r2 : ClearChain e2.stopVal c2}
    {hL : e1.lower = e2.lower} {hU : e1.upper = e2.upper} {hF : e1.forward = e2.forward}
    {tail : SyncChains r1 r2}
    (hHead : ∀ t : Rational, e1.lower ≤ t ∧ t ≤ e1.upper →
      0 < (e1.evalAt t).re * (e2.evalAt t).re + (e1.evalAt t).im * (e2.evalAt t).im)
    (hTail : tail.PositiveDot) :
    (@SyncChains.cons a1 c1 a2 c2 e1 e2 hS1 hS2 r1 r2 hL hU hF tail).PositiveDot :=
  ⟨hHead, hTail⟩

/-- Helper: `SyncChains.PositiveDot` is preserved by `SyncChains.append`. -/
private theorem syncChains_posDot_append {a1 b1 c1 a2 b2 c2 : Canonical}
    {x1 : ClearChain a1 b1} {y1 : ClearChain b1 c1}
    {x2 : ClearChain a2 b2} {y2 : ClearChain b2 c2}
    (s1 : SyncChains x1 x2) (s2 : SyncChains y1 y2)
    (h1 : s1.PositiveDot) (h2 : s2.PositiveDot) : (s1.append s2).PositiveDot := by
  induction s1 with
  | nil _ _ => exact h2
  | cons _ _ _ _ ih => exact ⟨h1.1, ih s2 h1.2 h2⟩

/-- Helper: positive-real multiple of a nonzero complex number has strictly positive dot product. -/
private theorem posDot_of_posReal_mul {z w : Canonical} {k : Rational}
    (hkPos : 0 < k) (hzPos : 0 < normSq z) (hw : w = ⟨k, 0⟩ * z) :
    0 < z.re * w.re + z.im * w.im := by
  rw [hw]
  have hEq : z.re * (k * z.re - 0 * z.im) + z.im * (k * z.im + 0 * z.re) = k * normSq z := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    change z.re * (k * z.re - 0 * z.im) + z.im * (k * z.im + 0 * z.re) = k * (z.re * z.re + z.im * z.im)
    ring1
  change 0 < z.re * (k * z.re - 0 * z.im) + z.im * (k * z.im + 0 * z.re)
  rw [hEq]
  exact mul_pos_direct hkPos hzPos

/-- At `r = 1`, `souriauRay (Y^* X) (s * (Y^* Y)) = ⟨normSq (det Y), 0⟩ * souriauRay X (s * Y)`. -/
private theorem souriauRay_gram1_eq {n : Nat} (X Y : SquareMatrix Canonical n) (s : Rational) :
    souriauRay (mul (adjoint Y) X)
      (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (gramDeformScalar 1 Y)) =
      ⟨normSq (scalarDeterminant n Y), 0⟩ * souriauRay X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y) := by
  have hG1 : gramDeformScalar 1 Y = mul (adjoint Y) Y := by
    unfold gramDeformScalar
    apply SquareMatrix.matrix_ext; intro i j
    rw [SquareMatrix.add_apply, scaleIdentity_apply, SquareMatrix.Arithmetic.scale_apply]
    have h0 : (⟨1 - 1, 0⟩ : Canonical) = 0 := Gaussian.Basic.ext (by change (1 : Rational) - 1 = 0; ring1) rfl
    have h1 : (⟨1, 0⟩ : Canonical) = 1 := rfl
    rw [h0, h1, one_mul]
    by_cases h : i = j
    · rw [ite_eq_left h, zero_add]
    · rw [ite_eq_right h, zero_add]
  rw [hG1]
  have hM : minusImag (mul (adjoint Y) X) (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (mul (adjoint Y) Y)) =
      mul (adjoint Y) (minusImag X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y)) := by
    apply SquareMatrix.matrix_ext; intro i j
    rw [minusImag_apply, SquareMatrix.Arithmetic.scale_apply,
      SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply,
      SquareMatrix.Multiplication.mul_apply, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
    apply sumFin_congr; intro k
    rw [minusImag_apply, SquareMatrix.Arithmetic.scale_apply]; ring1
  have hP : plusImag (mul (adjoint Y) X) (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (mul (adjoint Y) Y)) =
      mul (adjoint Y) (plusImag X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y)) := by
    apply SquareMatrix.matrix_ext; intro i j
    rw [plusImag_apply, SquareMatrix.Arithmetic.scale_apply,
      SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply,
      SquareMatrix.Multiplication.mul_apply, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
    apply sumFin_congr; intro k
    rw [plusImag_apply, SquareMatrix.Arithmetic.scale_apply]; ring1
  unfold souriauRay
  rw [hM, hP, scalarDeterminant_mul, scalarDeterminant_mul, scalarDeterminant_adjoint,
    Gaussian.Basic.conj_mul, Gaussian.Basic.conj_conj]
  have hNorm : conj (scalarDeterminant n Y) * scalarDeterminant n Y =
      ⟨normSq (scalarDeterminant n Y), 0⟩ := by
    rw [mul_comm]; change scalarDeterminant n Y * Canonical.conj (scalarDeterminant n Y) = _
    rw [Gaussian.Basic.Canonical.mul_conj, Gaussian.Norm.Basic.normSq_eq_canonical]
  calc
    (conj (scalarDeterminant n Y) * scalarDeterminant n (minusImag X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y))) *
        (scalarDeterminant n Y * conj (scalarDeterminant n (plusImag X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y)))) =
        (conj (scalarDeterminant n Y) * scalarDeterminant n Y) *
          (scalarDeterminant n (minusImag X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y)) *
            conj (scalarDeterminant n (plusImag X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y)))) := by ring1
    _ = _ := by rw [hNorm]

/-- At `r = 0`, `gramDeformScalar 0 Y = identity`. -/
private theorem gramDeformScalar_zero {n : Nat} (Y : SquareMatrix Canonical n) :
    gramDeformScalar 0 Y = identity := by
  unfold gramDeformScalar
  apply SquareMatrix.matrix_ext; intro i j
  rw [SquareMatrix.add_apply, scaleIdentity_apply, SquareMatrix.Arithmetic.scale_apply]
  unfold identity; rw [matrixOfFn_apply]
  have h1 : (⟨1 - 0, 0⟩ : Canonical) = 1 := by decide +kernel
  have h0 : (⟨0, 0⟩ : Canonical) = 0 := rfl
  rw [h1, h0, zero_mul, add_zero]

attribute [local irreducible] deformPieceEdge deformCapEdge in
/-- Global constructive Robbin–Salamon crossing theorem (Cayley form):
for any endpoint-transverse `LagrangianPath` whose vertical block `Y(t)` has uniform action gap `gY > 0`
across every piece, `maslovIndex path` equals `cayleyWinding (crossingFormChain path)`. -/
theorem maslovIndex_eq_crossingForm_cayleyWinding {n : Nat}
    {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (gA gB gQA gQB gY : Rational)
    (gAPos : 0 < gA) (gBPos : 0 < gB) (gQAPos : 0 < gQA) (gQBPos : 0 < gQB) (gYPos : 0 < gY)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v))
    (gapQA : ∀ v, gQA * Norm.vector v ≤
      Norm.vector (matrixVector ((crossingFormPiece piece).eval (crossingFormPiece piece).start) v))
    (gapQB : ∀ v, gQB * Norm.vector v ≤
      Norm.vector (matrixVector ((crossingFormChain path).lastPiece.eval (crossingFormChain path).lastPiece.stop) v))
    (gapY : ∀ q ∈ piece :: tail, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (q.evalY t) v)) :
    maslovIndex path gA gB gAPos gBPos gapA gapB =
      cayleyWinding (crossingFormChain path) gQA gQB gQAPos gQBPos gapQA gapQB := by
  have gapQA' : ∀ v, gQA * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint path.startY) path.startX) v) := by
    intro v
    have hEq : (crossingFormPiece piece).eval (crossingFormPiece piece).start =
        mul (adjoint path.startY) path.startX := by
      rw [crossingFormPiece_eval]; cases path <;> rfl
    rw [← hEq]; exact gapQA v
  have gapQB' : ∀ v, gQB * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint path.stopY) path.stopX) v) := by
    intro v
    have hEq : (crossingFormChain path).lastPiece.eval (crossingFormChain path).lastPiece.stop =
        mul (adjoint path.stopY) path.stopX := by
      rw [crossingFormChain_lastPiece, crossingFormPiece_eval]; rfl
    rw [← hEq]; exact gapQB v
  let dLoop (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) : ClosedLoop :=
    deformLoop path gQAPos gQBPos gYPos gapQA' gapQB' gapY r hr
  have hConjNorm (z : Canonical) : normSq (conj z) = normSq z := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
    change z.re * z.re + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im; ring1
  have hBridgePos : ∀ (rB1 rA1 rB2 rA2 : Rational)
      (rB1P : 0 < rB1) (rA1P : 0 < rA1) (rB2P : 0 < rB2) (rA2P : 0 < rA2) (s : Rational),
      (positiveRealBridge rB1 rA1 rB1P rA1P).lower ≤ s ∧ s ≤ (positiveRealBridge rB1 rA1 rB1P rA1P).upper →
      0 < ((positiveRealBridge rB1 rA1 rB1P rA1P).evalAt s).re *
          ((positiveRealBridge rB2 rA2 rB2P rA2P).evalAt s).re +
          ((positiveRealBridge rB1 rA1 rB1P rA1P).evalAt s).im *
          ((positiveRealBridge rB2 rA2 rB2P rA2P).evalAt s).im := by
    intro rB1 rA1 rB2 rA2 rB1P rA1P rB2P rA2P s hs
    have hs01 : (0 : Rational) ≤ s ∧ s ≤ 1 :=
      ⟨(positiveRealBridge_lower _ _ _ _) ▸ hs.1, (positiveRealBridge_upper _ _ _ _) ▸ hs.2⟩
    have hRePos (rB rA : Rational) (rBP : 0 < rB) (rAP : 0 < rA) :
        0 < (positiveRealBridge rB rA rBP rAP).realPart.eval s := by
      rw [positiveRealBridge_realPart_eval]
      have mPos := Basic.lt_min rBP rAP
      have h1 := mul_le_mul_of_nonneg_left_direct (Basic.min_le_left rB rA) (sub_nonneg_direct hs01.2)
      have h2 := mul_le_mul_of_nonneg_left_direct (Basic.min_le_right rB rA) hs01.1
      exact mPos.trans_le ((show min rB rA = (1 - s) * min rB rA + s * min rB rA by ring1).trans_le
        (add_le_add_direct h1 h2))
    rw [evalAt_re, evalAt_re, evalAt_im, evalAt_im,
      positiveRealBridge_imagPart_eval, positiveRealBridge_imagPart_eval, mul_zero, add_zero]
    exact mul_pos_direct (hRePos rB1 rA1 rB1P rA1P) (hRePos rB2 rA2 rB2P rA2P)
  have hCastStopPos : ∀ {x1 y1 x2 y2 : Canonical} (e1 : x1 = y1) (e2 : x2 = y2),
      (SyncChains.castStop e1 e2 (SyncChains.nil x1 x2)).PositiveDot := by
    intro _ _ _ _ e1 e2; cases e1; cases e2; exact True.intro
  have hScale1Eq (M0 : SquareMatrix Canonical n) : SquareMatrix.Arithmetic.scale ⟨1, 0⟩ M0 = M0 := by
    apply SquareMatrix.matrix_ext; intro i j; rw [SquareMatrix.Arithmetic.scale_apply]
    change (1 : Canonical) * M0 i j = M0 i j; exact one_mul _
  -- Step 1: `(dLoop 1 _).winding = maslovIndex path` via positive-real scaling `|det Y|² > 0`!
  have hAt1 : (dLoop 1 ⟨by decide, Basic.le_refl 1⟩).winding =
      maslovIndex path gA gB gAPos gBPos gapA gapB := by
    rw [maslovIndex_eq_winding]
    let sync1 : SyncChains (maslovLoop path gA gB gAPos gBPos gapA gapB).chain
        (dLoop 1 ⟨by decide, Basic.le_refl 1⟩).chain :=
      SyncChains.append (syncDeform1WithPath gYPos path gapY)
        (.cons
          ((capSouriauEdge_lower _ _ _ _ _ _ _).trans (deformCapEdge_lower _ _ _ _ _ _ _ _ _ _).symm)
          ((capSouriauEdge_upper _ _ _ _ _ _ _).trans (deformCapEdge_upper _ _ _ _ _ _ _ _ _ _).symm)
          ((capSouriauEdge_forward _ _ _ _ _ _ _).trans (deformCapEdge_forward _ _ _ _ _ _ _ _ _ _).symm)
          (.cons
            ((positiveRealBridge_lower _ _ _ _).trans (positiveRealBridge_lower _ _ _ _).symm)
            ((positiveRealBridge_upper _ _ _ _).trans (positiveRealBridge_upper _ _ _ _).symm)
            ((positiveRealBridge_forward _ _ _ _).trans (positiveRealBridge_forward _ _ _ _).symm)
            (.cons
              ((capSouriauEdge_lower _ _ _ _ _ _ _).trans (deformCapEdge_lower _ _ _ _ _ _ _ _ _ _).symm)
              ((capSouriauEdge_upper _ _ _ _ _ _ _).trans (deformCapEdge_upper _ _ _ _ _ _ _ _ _ _).symm)
              ((capSouriauEdge_forward _ _ _ _ _ _ _).trans (deformCapEdge_forward _ _ _ _ _ _ _ _ _ _).symm)
              (SyncChains.castStop _ _ (.nil _ _)))))
    let rec hPath1Pos : {p0 : LagrangianPiece n} → {t0 : List (LagrangianPiece n)} →
        (ch : LagrangianPath (p0 :: t0)) →
        (hGY : ∀ q ∈ p0 :: t0, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
          ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (q.evalY t) v)) →
        (syncDeform1WithPath gYPos ch hGY).PositiveDot
      | p, [], .single _, hGY =>
          syncChains_posDot_cons
            (fun t ht => by
              have htP : p.start ≤ t ∧ t ≤ p.stop :=
                ⟨Eq.mp (congrArg (· ≤ t) (pieceSouriauEdge_lower p)) ht.1,
                 Eq.mp (congrArg (t ≤ ·) (pieceSouriauEdge_upper p)) ht.2⟩
              rw [pieceSouriauEdge_evalAt, deformPieceEdge_evalAt]
              have hEq := souriauRay_gram1_eq (p.evalX t) (p.evalY t) 1
              rw [hScale1Eq, hScale1Eq] at hEq
              have hRayPos : 0 < normSq (souriauRay (p.evalX t) (p.evalY t)) := by
                unfold souriauRay; rw [Gaussian.Norm.Basic.normSq_mul, hConjNorm]
                exact mul_pos_direct
                  ((pow_pos_direct p.gap_pos n).trans_le
                    (det_minusImag_normSq_lower (p.isotropic t) p.gap_pos (p.gap_lower t htP)))
                  ((pow_pos_direct p.gap_pos n).trans_le
                    (det_plusImag_normSq_lower (p.isotropic t) p.gap_pos (p.gap_lower t htP)))
              have hYPos : 0 < normSq (scalarDeterminant n (p.evalY t)) :=
                (pow_pos_direct gYPos n).trans_le
                  (det_normSq_lower_of_actionGap (p.evalY t) gYPos (hGY p (List.Mem.head _) t htP))
              exact posDot_of_posReal_mul hYPos hRayPos hEq)
            (hCastStopPos _ _)
      | p, _ :: _, .cons _ _ _ _ _ tailCh, hGY =>
          have hCastStart : ∀ {x1 y1 z1 x2 y2 z2 : Canonical}
              {c1 : ClearChain x1 z1} {c2 : ClearChain x2 z2}
              (e1 : x1 = y1) (e2 : x2 = y2) (s : SyncChains c1 c2),
              s.PositiveDot → (SyncChains.castStart e1 e2 s).PositiveDot := by
            intro _ _ _ _ _ _ _ _ e1 e2 s hs; cases e1; cases e2; exact hs
          syncChains_posDot_cons
            (fun t ht => by
              have htP : p.start ≤ t ∧ t ≤ p.stop :=
                ⟨Eq.mp (congrArg (· ≤ t) (pieceSouriauEdge_lower p)) ht.1,
                 Eq.mp (congrArg (t ≤ ·) (pieceSouriauEdge_upper p)) ht.2⟩
              rw [pieceSouriauEdge_evalAt, deformPieceEdge_evalAt]
              have hEq := souriauRay_gram1_eq (p.evalX t) (p.evalY t) 1
              rw [hScale1Eq, hScale1Eq] at hEq
              have hRayPos : 0 < normSq (souriauRay (p.evalX t) (p.evalY t)) := by
                unfold souriauRay; rw [Gaussian.Norm.Basic.normSq_mul, hConjNorm]
                exact mul_pos_direct
                  ((pow_pos_direct p.gap_pos n).trans_le
                    (det_minusImag_normSq_lower (p.isotropic t) p.gap_pos (p.gap_lower t htP)))
                  ((pow_pos_direct p.gap_pos n).trans_le
                    (det_plusImag_normSq_lower (p.isotropic t) p.gap_pos (p.gap_lower t htP)))
              have hYPos : 0 < normSq (scalarDeterminant n (p.evalY t)) :=
                (pow_pos_direct gYPos n).trans_le
                  (det_normSq_lower_of_actionGap (p.evalY t) gYPos (hGY p (List.Mem.head _) t htP))
              exact posDot_of_posReal_mul hYPos hRayPos hEq)
            (hCastStart _ _ _ (hPath1Pos tailCh (fun q hq => hGY q (List.Mem.tail _ hq))))
    have hCap1Pos (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
        (gX gQ : Rational) (gXPos : 0 < gX) (gQPos : 0 < gQ)
        (gapX : ∀ v, gX * Norm.vector v ≤ Norm.vector (matrixVector X v))
        (gapQ : ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint Y) X) v))
        (gapYv : ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector Y v)) (fwd : Bool) :
        ∀ s : Rational,
          (capSouriauEdge X Y iso gX gXPos gapX fwd).lower ≤ s ∧
          s ≤ (capSouriauEdge X Y iso gX gXPos gapX fwd).upper →
          0 < ((capSouriauEdge X Y iso gX gXPos gapX fwd).evalAt s).re *
              ((deformCapEdge X Y iso gQPos gYPos gapQ gapYv 1 ⟨by decide, Basic.le_refl 1⟩ fwd).evalAt s).re +
              ((capSouriauEdge X Y iso gX gXPos gapX fwd).evalAt s).im *
              ((deformCapEdge X Y iso gQPos gYPos gapQ gapYv 1 ⟨by decide, Basic.le_refl 1⟩ fwd).evalAt s).im := by
      intro s _
      rw [capSouriauEdge_evalAt, deformCapEdge_evalAt]
      have hG : ∀ v, gX * Norm.vector v ≤ Norm.vector (matrixVector X v) +
          Norm.vector (matrixVector (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y) v) := fun v => by
        have h := add_le_add_direct (gapX v)
          (Norm.vector_nonnegative (matrixVector (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y) v))
        rwa [add_zero] at h
      have hRayPos : 0 < normSq (souriauRay X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y)) := by
        unfold souriauRay; rw [Gaussian.Norm.Basic.normSq_mul, hConjNorm]
        exact mul_pos_direct
          ((pow_pos_direct gXPos n).trans_le (det_minusImag_normSq_lower (isIsotropic_scale_real iso s) gXPos hG))
          ((pow_pos_direct gXPos n).trans_le (det_plusImag_normSq_lower (isIsotropic_scale_real iso s) gXPos hG))
      have hYPos : 0 < normSq (scalarDeterminant n Y) :=
        (pow_pos_direct gYPos n).trans_le (det_normSq_lower_of_actionGap Y gYPos gapYv)
      exact posDot_of_posReal_mul hYPos hRayPos (souriauRay_gram1_eq X Y s)
    exact ClosedLoop.positiveDot_winding sync1
      (syncChains_posDot_append (syncDeform1WithPath gYPos path gapY) _
        (hPath1Pos path gapY)
        (syncChains_posDot_cons
          (hCap1Pos path.stopX path.stopY (stop_isotropic path) gB gQB gBPos gQBPos gapB gapQB'
            (gapY path.lastPiece (lastPiece_mem path) path.lastPiece.stop ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩)
            false)
          (syncChains_posDot_cons
            (fun s hs => hBridgePos _ _ _ _ _ _ _ _ s hs)
            (syncChains_posDot_cons
              (hCap1Pos path.startX path.startY (start_isotropic path) gA gQA gAPos gQAPos gapA gapQA'
                (gapY piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩) true)
              (hCastStopPos _ _)))))
  -- Step 2: `(dLoop 0 _).winding = cayleyWinding (crossingFormChain path)` via `maslovIndex_ofHermitianChain`!
  have hAt0 : (dLoop 0 ⟨Basic.le_refl 0, by decide⟩).winding =
      cayleyWinding (crossingFormChain path) gQA gQB gQAPos gQBPos gapQA gapQB := by
    rw [← maslovIndex_ofHermitianChain (crossingFormChain path) gQA gQB gQAPos gQBPos gapQA gapQB,
      maslovIndex_eq_winding]
    let hermPath := ofHermitianChain (crossingFormChain path)
    let sync0 : SyncChains
        (maslovLoop hermPath gQA gQB gQAPos gQBPos
          (by rw [ofHermitianChain_startX]; exact gapQA)
          (by rw [ofHermitianChain_stopX]; exact gapQB)).chain
        (dLoop 0 ⟨Basic.le_refl 0, by decide⟩).chain :=
      SyncChains.append (syncDeform0WithCrossing gYPos path gapY)
        (.cons
          ((capSouriauEdge_lower _ _ _ _ _ _ _).trans (deformCapEdge_lower _ _ _ _ _ _ _ _ _ _).symm)
          ((capSouriauEdge_upper _ _ _ _ _ _ _).trans (deformCapEdge_upper _ _ _ _ _ _ _ _ _ _).symm)
          ((capSouriauEdge_forward _ _ _ _ _ _ _).trans (deformCapEdge_forward _ _ _ _ _ _ _ _ _ _).symm)
          (.cons
            ((positiveRealBridge_lower _ _ _ _).trans (positiveRealBridge_lower _ _ _ _).symm)
            ((positiveRealBridge_upper _ _ _ _).trans (positiveRealBridge_upper _ _ _ _).symm)
            ((positiveRealBridge_forward _ _ _ _).trans (positiveRealBridge_forward _ _ _ _).symm)
            (.cons
              ((capSouriauEdge_lower _ _ _ _ _ _ _).trans (deformCapEdge_lower _ _ _ _ _ _ _ _ _ _).symm)
              ((capSouriauEdge_upper _ _ _ _ _ _ _).trans (deformCapEdge_upper _ _ _ _ _ _ _ _ _ _).symm)
              ((capSouriauEdge_forward _ _ _ _ _ _ _).trans (deformCapEdge_forward _ _ _ _ _ _ _ _ _ _).symm)
              (SyncChains.castStop _ _ (.nil _ _)))))
    let rec hPath0Pos : {p0 : LagrangianPiece n} → {t0 : List (LagrangianPiece n)} →
        (ch : LagrangianPath (p0 :: t0)) →
        (hGY : ∀ q ∈ p0 :: t0, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
          ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (q.evalY t) v)) →
        (syncDeform0WithCrossing gYPos ch hGY).PositiveDot
      | p, [], .single _, hGY =>
          syncChains_posDot_cons
            (fun t ht => by
              let hp := ofHermitianPiece (crossingFormPiece p) p.ordered (crossingFormPiece_hermitian p)
              have ht' : (pieceSouriauEdge hp).lower ≤ t ∧ t ≤ (pieceSouriauEdge hp).upper := ht
              have htP : p.start ≤ t ∧ t ≤ p.stop :=
                ⟨Eq.mp (congrArg (· ≤ t) (pieceSouriauEdge_lower hp)) ht'.1,
                 Eq.mp (congrArg (t ≤ ·) (pieceSouriauEdge_upper hp)) ht'.2⟩
              change 0 < ((pieceSouriauEdge hp).evalAt t).re *
                  ((deformPieceEdge p gYPos _ 0 _).evalAt t).re +
                  ((pieceSouriauEdge hp).evalAt t).im *
                  ((deformPieceEdge p gYPos _ 0 _).evalAt t).im
              rw [pieceSouriauEdge_evalAt, deformPieceEdge_evalAt, gramDeformScalar_zero]
              have hEq : hp.evalX t = mul (adjoint (p.evalY t)) (p.evalX t) := crossingFormPiece_eval p t
              have hEqY : hp.evalY t = identity := eval_constPolyMatrix identity ⟨t, 0⟩
              rw [hEq, hEqY]
              have hRayPos : 0 < normSq (souriauRay (mul (adjoint (p.evalY t)) (p.evalX t)) identity) := by
                have hRayEq : souriauRay (mul (adjoint (p.evalY t)) (p.evalX t)) identity =
                    souriauRay (hp.evalX t) (hp.evalY t) := by rw [hEq, hEqY]
                rw [hRayEq]; unfold souriauRay; rw [Gaussian.Norm.Basic.normSq_mul, hConjNorm]
                exact mul_pos_direct
                  ((pow_pos_direct hp.gap_pos n).trans_le
                    (det_minusImag_normSq_lower (hp.isotropic t) hp.gap_pos (hp.gap_lower t htP)))
                  ((pow_pos_direct hp.gap_pos n).trans_le
                    (det_plusImag_normSq_lower (hp.isotropic t) hp.gap_pos (hp.gap_lower t htP)))
              exact posDot_of_posReal_mul (by decide : (0 : Rational) < 1) hRayPos
                (by change _ = (1 : Canonical) * _; rw [one_mul]))
            (hCastStopPos _ _)
      | p, _ :: _, .cons _ _ _ _ _ tailCh, hGY =>
          have hCastStart : ∀ {x1 y1 z1 x2 y2 z2 : Canonical}
              {c1 : ClearChain x1 z1} {c2 : ClearChain x2 z2}
              (e1 : x1 = y1) (e2 : x2 = y2) (s : SyncChains c1 c2),
              s.PositiveDot → (SyncChains.castStart e1 e2 s).PositiveDot := by
            intro _ _ _ _ _ _ _ _ e1 e2 s hs; cases e1; cases e2; exact hs
          syncChains_posDot_cons
            (fun t ht => by
              let hp := ofHermitianPiece (crossingFormPiece p) p.ordered (crossingFormPiece_hermitian p)
              have ht' : (pieceSouriauEdge hp).lower ≤ t ∧ t ≤ (pieceSouriauEdge hp).upper := ht
              have htP : p.start ≤ t ∧ t ≤ p.stop :=
                ⟨Eq.mp (congrArg (· ≤ t) (pieceSouriauEdge_lower hp)) ht'.1,
                 Eq.mp (congrArg (t ≤ ·) (pieceSouriauEdge_upper hp)) ht'.2⟩
              change 0 < ((pieceSouriauEdge hp).evalAt t).re *
                  ((deformPieceEdge p gYPos _ 0 _).evalAt t).re +
                  ((pieceSouriauEdge hp).evalAt t).im *
                  ((deformPieceEdge p gYPos _ 0 _).evalAt t).im
              rw [pieceSouriauEdge_evalAt, deformPieceEdge_evalAt, gramDeformScalar_zero]
              have hEq : hp.evalX t = mul (adjoint (p.evalY t)) (p.evalX t) := crossingFormPiece_eval p t
              have hEqY : hp.evalY t = identity := eval_constPolyMatrix identity ⟨t, 0⟩
              rw [hEq, hEqY]
              have hRayPos : 0 < normSq (souriauRay (mul (adjoint (p.evalY t)) (p.evalX t)) identity) := by
                have hRayEq : souriauRay (mul (adjoint (p.evalY t)) (p.evalX t)) identity =
                    souriauRay (hp.evalX t) (hp.evalY t) := by rw [hEq, hEqY]
                rw [hRayEq]; unfold souriauRay; rw [Gaussian.Norm.Basic.normSq_mul, hConjNorm]
                exact mul_pos_direct
                  ((pow_pos_direct hp.gap_pos n).trans_le
                    (det_minusImag_normSq_lower (hp.isotropic t) hp.gap_pos (hp.gap_lower t htP)))
                  ((pow_pos_direct hp.gap_pos n).trans_le
                    (det_plusImag_normSq_lower (hp.isotropic t) hp.gap_pos (hp.gap_lower t htP)))
              exact posDot_of_posReal_mul (by decide : (0 : Rational) < 1) hRayPos
                (by change _ = (1 : Canonical) * _; rw [one_mul]))
            (hCastStart _ _ _ (hPath0Pos tailCh (fun q hq => hGY q (List.Mem.tail _ hq))))
    have hHermStartX : hermPath.startX = mul (adjoint path.startY) path.startX := by
      dsimp only [hermPath]; rw [ofHermitianChain_startX, crossingFormPiece_eval]; cases path <;> rfl
    have hHermStartY : hermPath.startY = identity := by
      dsimp only [hermPath]; cases path <;> exact eval_constPolyMatrix identity _
    have hHermStopX : hermPath.stopX = mul (adjoint path.stopY) path.stopX := by
      dsimp only [hermPath]; rw [ofHermitianChain_stopX, crossingFormChain_lastPiece, crossingFormPiece_eval]; rfl
    have hHermStopY : hermPath.stopY = identity := by
      dsimp only [hermPath]
      have ⟨_, _, hY⟩ := ofHermitianChain_lastPiece (crossingFormChain path)
      unfold LagrangianPath.stopY LagrangianPiece.evalY; rw [hY, eval_constPolyMatrix]
    have hCap0Pos (HX HY X Y : SquareMatrix Canonical n) (hIsoH : IsIsotropic HX HY) (hIso : IsIsotropic X Y)
        (hHX : HX = mul (adjoint Y) X) (hHY : HY = identity)
        (gQ : Rational) (gQPos : 0 < gQ)
        (gapH : ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector HX v))
        (gapQ : ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint Y) X) v))
        (gapYv : ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector Y v)) (fwd : Bool) :
        ∀ s : Rational,
          (capSouriauEdge HX HY hIsoH gQ gQPos gapH fwd).lower ≤ s ∧
          s ≤ (capSouriauEdge HX HY hIsoH gQ gQPos gapH fwd).upper →
          0 < ((capSouriauEdge HX HY hIsoH gQ gQPos gapH fwd).evalAt s).re *
              ((deformCapEdge X Y hIso gQPos gYPos gapQ gapYv 0 ⟨Basic.le_refl 0, by decide⟩ fwd).evalAt s).re +
              ((capSouriauEdge HX HY hIsoH gQ gQPos gapH fwd).evalAt s).im *
              ((deformCapEdge X Y hIso gQPos gYPos gapQ gapYv 0 ⟨Basic.le_refl 0, by decide⟩ fwd).evalAt s).im := by
      intro s _
      rw [capSouriauEdge_evalAt, deformCapEdge_evalAt, gramDeformScalar_zero, ← hHX, ← hHY]
      have hG : ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector HX v) +
          Norm.vector (matrixVector (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ HY) v) := fun v => by
        have h := add_le_add_direct (gapH v)
          (Norm.vector_nonnegative (matrixVector (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ HY) v))
        rwa [add_zero] at h
      have hRayPos : 0 < normSq (souriauRay HX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ HY)) := by
        unfold souriauRay; rw [Gaussian.Norm.Basic.normSq_mul, hConjNorm]
        exact mul_pos_direct
          ((pow_pos_direct gQPos n).trans_le (det_minusImag_normSq_lower (isIsotropic_scale_real hIsoH s) gQPos hG))
          ((pow_pos_direct gQPos n).trans_le (det_plusImag_normSq_lower (isIsotropic_scale_real hIsoH s) gQPos hG))
      exact posDot_of_posReal_mul (by decide : (0 : Rational) < 1) hRayPos
        (by change _ = (1 : Canonical) * _; rw [one_mul])
    exact ClosedLoop.positiveDot_winding sync0
      (syncChains_posDot_append (syncDeform0WithCrossing gYPos path gapY) _
        (hPath0Pos path gapY)
        (syncChains_posDot_cons
          (hCap0Pos hermPath.stopX hermPath.stopY path.stopX path.stopY
            (stop_isotropic hermPath) (stop_isotropic path) hHermStopX hHermStopY
            gQB gQBPos _ gapQB'
            (gapY path.lastPiece (lastPiece_mem path) path.lastPiece.stop ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩)
            false)
          (syncChains_posDot_cons
            (fun s hs => hBridgePos _ _ _ _ _ _ _ _ s hs)
            (syncChains_posDot_cons
              (hCap0Pos hermPath.startX hermPath.startY path.startX path.startY
                (start_isotropic hermPath) (start_isotropic path) hHermStartX hHermStartY
                gQA gQAPos _ gapQA'
                (gapY piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩) true)
              (hCastStopPos _ _)))))
  -- Step 3: Uniform finite-grid homotopy along `r ∈ [0, 1]` equating `(dLoop 1).winding = (dLoop 0).winding`!
  have hListBound : ∀ ps : List (LagrangianPiece n),
      ∃ M : Rational, 0 ≤ M ∧ ∀ p ∈ ps, ∀ t, p.start ≤ t ∧ t ≤ p.stop →
        ∀ i j : Fin n,
          normSq (mul (adjoint (p.evalY t)) (p.evalX t) i j) ≤ M ∧
          normSq (mul (adjoint (p.evalY t)) (p.evalY t) i j) ≤ M := by
    intro ps
    induction ps with
    | nil => exact ⟨0, Basic.le_refl 0, fun _ h => nomatch h⟩
    | cons p rest ih =>
        let qPoly := (crossingFormPiece p).entries
        let gPoly := polyMatMul (polyAdjoint p.yEntries) p.yEntries
        let bP : Rational := sumFin fun i : Fin n => sumFin fun j : Fin n =>
          polyNormBoundOn (qPoly i j) p.start p.stop + polyNormBoundOn (gPoly i j) p.start p.stop
        have hbPNonneg : 0 ≤ bP :=
          weight_sum_nonnegative _ (fun i => weight_sum_nonnegative _ (fun j =>
            addNonneg (polyNormBoundOn_nonneg _ _ _) (polyNormBoundOn_nonneg _ _ _)))
        obtain ⟨MR, hMR, hbR⟩ := ih
        refine ⟨bP + MR, addNonneg hbPNonneg hMR, fun q hq t ht i j => ?_⟩
        cases hq with
        | head =>
            have hRow := weight_le_sum (fun r => sumFin fun c : Fin n =>
                polyNormBoundOn (qPoly r c) p.start p.stop + polyNormBoundOn (gPoly r c) p.start p.stop)
              (fun r => weight_sum_nonnegative _ (fun c =>
                addNonneg (polyNormBoundOn_nonneg _ _ _) (polyNormBoundOn_nonneg _ _ _))) i
            have hEnt := weight_le_sum (fun c =>
                polyNormBoundOn (qPoly i c) p.start p.stop + polyNormBoundOn (gPoly i c) p.start p.stop)
              (fun c => addNonneg (polyNormBoundOn_nonneg _ _ _) (polyNormBoundOn_nonneg _ _ _)) j
            have hB := hEnt.trans hRow
            have h1 : normSq (mul (adjoint (p.evalY t)) (p.evalX t) i j) ≤
                polyNormBoundOn (qPoly i j) p.start p.stop := by
              have hEq : mul (adjoint (p.evalY t)) (p.evalX t) i j = (qPoly i j).eval ⟨t, 0⟩ := by
                rw [← crossingFormPiece_eval p t]
                exact Evaluation.evalMatrix_apply ⟨t, 0⟩ qPoly i j
              rw [hEq]
              exact eval_normSq_le_polyNormBoundOn (qPoly i j) ht.1 ht.2
            have h2 : normSq (mul (adjoint (p.evalY t)) (p.evalY t) i j) ≤
                polyNormBoundOn (gPoly i j) p.start p.stop := by
              have hEq : mul (adjoint (p.evalY t)) (p.evalY t) = Evaluation.evalMatrix ⟨t, 0⟩ gPoly := by
                dsimp only [gPoly]; rw [eval_polyMatMul, eval_polyAdjoint]; rfl
              rw [hEq, Evaluation.evalMatrix_apply]
              exact eval_normSq_le_polyNormBoundOn (gPoly i j) ht.1 ht.2
            have p1N := polyNormBoundOn_nonneg (qPoly i j) p.start p.stop
            have p2N := polyNormBoundOn_nonneg (gPoly i j) p.start p.stop
            constructor
            · have s1 : normSq (mul (adjoint (p.evalY t)) (p.evalX t) i j) ≤ bP := by
                have a := add_le_add_direct h1 p2N; rw [add_zero] at a; exact a.trans hB
              have a2 := add_le_add_direct s1 hMR; rwa [add_zero] at a2
            · have s2 : normSq (mul (adjoint (p.evalY t)) (p.evalY t) i j) ≤ bP := by
                have a := add_le_add_direct p1N h2; rw [zero_add] at a; exact a.trans hB
              have a2 := add_le_add_direct s2 hMR; rwa [add_zero] at a2
        | tail _ hMem =>
            have ⟨h1, h2⟩ := hbR q hMem t ht i j
            have a1 := add_le_add_direct hbPNonneg h1; rw [zero_add] at a1
            have a2 := add_le_add_direct hbPNonneg h2; rw [zero_add] at a2
            exact ⟨a1, a2⟩
  obtain ⟨M0, hM0, hMBound0⟩ := hListBound (piece :: tail)
  let M : Rational := M0 + 1
  have hM : 0 ≤ M := addNonneg hM0 (by decide)
  have hMGe1 : 1 ≤ M := by
    have h := add_le_add_direct hM0 (Basic.le_refl (1 : Rational)); rwa [zero_add] at h
  have hMBound : ∀ q ∈ piece :: tail, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ i j : Fin n,
        normSq (mul (adjoint (q.evalY t)) (q.evalX t) i j) ≤ M ∧
        normSq (mul (adjoint (q.evalY t)) (q.evalY t) i j) ≤ M := fun q hq t ht i j => by
    have ⟨h1, h2⟩ := hMBound0 q hq t ht i j
    have a1 := add_le_add_direct h1 (by decide : (0 : Rational) ≤ 1); rw [add_zero] at a1
    have a2 := add_le_add_direct h2 (by decide : (0 : Rational) ≤ 1); rw [add_zero] at a2
    exact ⟨a1, a2⟩
  let cG : Rational := min 1 gY
  have hcGPos : 0 < cG := Basic.lt_min (by decide) gYPos
  have hcG2Pos : 0 < cG ^ 2 := exact_rational_sq_pos hcGPos.ne.symm
  let MGMax : Rational := ((n : Rational) * (n : Rational)) * (4 * M)
  have hMGMaxNonneg : 0 ≤ MGMax :=
    mul_nonneg_direct (mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n))
      (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)))
      (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) hM)
  let gQMin : Rational := min gQA gQB
  have gQMinPos : 0 < gQMin := Basic.lt_min gQAPos gQBPos
  let gCapMin : Rational := gQMin * cG ^ 2 / (2 * (cG ^ 2 + MGMax))
  have hDenomPos : 0 < 2 * (cG ^ 2 + MGMax) := by
    have h := add_le_add_direct (Basic.le_refl (cG ^ 2)) hMGMaxNonneg
    rw [add_zero] at h
    exact mul_pos_direct (by decide : (0 : Rational) < 2) (hcG2Pos.trans_le h)
  have gCapMinPos : 0 < gCapMin := div_pos_direct (mul_pos_direct gQMinPos hcG2Pos) hDenomPos
  let gFloor : Rational := min (cG ^ 2) gCapMin
  have hGFloorPos : 0 < gFloor := Basic.lt_min hcG2Pos gCapMinPos
  let floorVal : Rational := (gFloor ^ n) ^ 2
  have hFloorPos : 0 < floorVal := exact_rational_sq_pos (pow_pos_direct hGFloorPos n).ne.symm
  let Mcomb : Rational := 10 * M
  have hMcomb : 0 ≤ Mcomb := mul_nonneg_direct (by decide : (0 : Rational) ≤ 10) hM
  let lipVal : Rational := 4 * detValBound n Mcomb * (detDiffBound n Mcomb * (4 * M))
  have hLipNonneg : 0 ≤ lipVal :=
    mul_nonneg_direct (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) (detValBound_nonneg n hMcomb))
      (mul_nonneg_direct (detDiffBound_nonneg n hMcomb) (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) hM))
  have hIdEntry (i j : Fin n) : normSq ((identity : SquareMatrix Canonical n) i j) ≤ M := by
    unfold identity; rw [matrixOfFn_apply]
    by_cases h : i = j
    · rw [ite_eq_left h, Gaussian.Norm.Basic.normSq_one]; exact hMGe1
    · rw [ite_eq_right h, Gaussian.Norm.Basic.normSq_zero]; exact hM
  have hGramEntry (Y : SquareMatrix Canonical n)
      (hBY : ∀ i j : Fin n, normSq (mul (adjoint Y) Y i j) ≤ M)
      (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) (i j : Fin n) :
      normSq (gramDeformScalar r Y i j) ≤ 4 * M := by
    unfold gramDeformScalar
    rw [SquareMatrix.add_apply, scaleIdentity_apply, SquareMatrix.Arithmetic.scale_apply]
    have h1r : (1 - r) ^ 2 ≤ 1 := by
      have h10 : 0 ≤ 1 - r := sub_nonneg_direct hr.2
      have h11 : 1 - r ≤ 1 := by
        have h := add_le_add_direct (Basic.le_refl (1 : Rational)) (neg_le_neg_direct hr.1)
        have eq1 : (1 : Rational) + -r = 1 - r := by ring1
        have eq2 : (1 : Rational) + -0 = 1 := by ring1
        rwa [eq1, eq2] at h
      rw [pow_two]; exact (mul_le_mul_direct h11 h11 h10 (h10.trans h11)).trans_eq (one_mul 1)
    have hrSq : r ^ 2 ≤ 1 := by
      rw [pow_two]; exact (mul_le_mul_direct hr.2 hr.2 hr.1 (hr.1.trans hr.2)).trans_eq (one_mul 1)
    have hL : normSq (if i = j then (⟨1 - r, 0⟩ : Canonical) else 0) ≤ M := by
      by_cases h : i = j
      · rw [ite_eq_left h, Gaussian.Norm.Basic.normSq_eq_canonical]
        have hEq : (1 - r) * (1 - r) + 0 * 0 = (1 - r) ^ 2 := by ring1
        change (1 - r) * (1 - r) + 0 * 0 ≤ M; rw [hEq]; exact h1r.trans hMGe1
      · rw [ite_eq_right h, Gaussian.Norm.Basic.normSq_zero]; exact hM
    have hR : normSq ((⟨r, 0⟩ : Canonical) * mul (adjoint Y) Y i j) ≤ M := by
      rw [Gaussian.Norm.Basic.normSq_mul]
      have hNr : normSq (⟨r, 0⟩ : Canonical) = r ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change r * r + 0 * 0 = r ^ 2; ring1
      rw [hNr]
      exact (mul_le_mul_direct hrSq (hBY i j) (Gaussian.Norm.Basic.normSq_nonneg _)
        (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul M)
    have h2 := normSq_add_le_two (if i = j then (⟨1 - r, 0⟩ : Canonical) else 0)
      ((⟨r, 0⟩ : Canonical) * mul (adjoint Y) Y i j)
    exact (h2.trans (add_le_add_direct
      (mul_le_mul_of_nonneg_left_direct hL (by decide : (0 : Rational) ≤ 2))
      (mul_le_mul_of_nonneg_left_direct hR (by decide : (0 : Rational) ≤ 2)))).trans_eq (by ring1)
  have hGramUpper (Y : SquareMatrix Canonical n)
      (hBY : ∀ i j : Fin n, normSq (mul (adjoint Y) Y i j) ≤ M)
      (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) (v : Data.Vector Canonical n) :
      Norm.vector (matrixVector (gramDeformScalar r Y) v) ≤ MGMax * Norm.vector v := by
    have hFrob : (sumFin fun i : Fin n => sumFin fun j : Fin n => normSq (gramDeformScalar r Y i j)) ≤ MGMax := by
      have hRow (i : Fin n) :
          (sumFin fun j : Fin n => normSq (gramDeformScalar r Y i j)) ≤ (n : Rational) * (4 * M) := by
        exact (sumFin_le (hGramEntry Y hBY r hr i)).trans_eq (sumFin_const_rat (4 * M))
      exact (sumFin_le hRow).trans_eq (by rw [sumFin_const_rat]; dsimp only [MGMax]; ring1)
    exact (matrixVector_norm_le_frob (gramDeformScalar r Y) v).trans
      (mul_le_mul_of_nonneg_right_direct hFrob (Norm.vector_nonnegative v))
  have hDeformDom (X Y : SquareMatrix Canonical n)
      (hB : ∀ i j : Fin n, normSq (mul (adjoint Y) X i j) ≤ M ∧ normSq (mul (adjoint Y) Y i j) ≤ M)
      (s r1 r2 : Rational) (hs : (0 : Rational) ≤ s ∧ s ≤ 1)
      (hr1 : (0 : Rational) ≤ r1 ∧ r1 ≤ 1) (hr2 : (0 : Rational) ≤ r2 ∧ r2 ≤ 1)
      (hFloorAt : floorVal ≤ normSq (souriauRay (mul (adjoint Y) X)
        (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (gramDeformScalar r1 Y))))
      (hSmall : lipVal * (r2 - r1) ^ 2 < floorVal) :
      normSq (souriauRay (mul (adjoint Y) X) (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (gramDeformScalar r2 Y)) -
        souriauRay (mul (adjoint Y) X) (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (gramDeformScalar r1 Y))) <
      normSq (souriauRay (mul (adjoint Y) X) (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (gramDeformScalar r1 Y))) := by
    have hSLe1 : s ^ 2 ≤ 1 := by
      rw [pow_two]; exact (mul_le_mul_direct hs.2 hs.2 hs.1 (hs.1.trans hs.2)).trans_eq (one_mul 1)
    let Q := mul (adjoint Y) X
    have hEntry (r : Rational) (hr : (0 : Rational) ≤ r ∧ r ≤ 1) (sgn : Rational) (hSgn : sgn ^ 2 = 1)
        (i j : Fin n) :
        normSq (Q i j + (⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) * gramDeformScalar r Y i j)) ≤ Mcomb := by
      have hNormI : normSq (⟨0, sgn⟩ : Canonical) = 1 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        calc (0 : Rational) * 0 + sgn * sgn = sgn ^ 2 := by ring1
          _ = 1 := hSgn
      have hNormS : normSq (⟨s, 0⟩ : Canonical) = s ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change s * s + 0 * 0 = s ^ 2; ring1
      have hScaled : normSq ((⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) * gramDeformScalar r Y i j)) ≤ 4 * M := by
        rw [Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul, hNormI, hNormS, one_mul]
        exact (mul_le_mul_direct hSLe1 (hGramEntry Y (fun a b => (hB a b).2) r hr i j)
          (Gaussian.Norm.Basic.normSq_nonneg _) (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul _)
      have h2 := normSq_add_le_two (Q i j) ((⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) * gramDeformScalar r Y i j))
      exact (h2.trans (add_le_add_direct
        (mul_le_mul_of_nonneg_left_direct (hB i j).1 (by decide : (0 : Rational) ≤ 2))
        (mul_le_mul_of_nonneg_left_direct hScaled (by decide : (0 : Rational) ≤ 2)))).trans_eq
        (by dsimp only [Mcomb]; ring1)
    have hDiffEntry (sgn : Rational) (hSgn : sgn ^ 2 = 1) (i j : Fin n) :
        normSq ((Q i j + (⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) * gramDeformScalar r2 Y i j)) -
          (Q i j + (⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) * gramDeformScalar r1 Y i j))) ≤
          (4 * M) * (r2 - r1) ^ 2 := by
      have hGDiff : gramDeformScalar r2 Y i j - gramDeformScalar r1 Y i j =
          (⟨r2 - r1, 0⟩ : Canonical) * (mul (adjoint Y) Y i j - (identity : SquareMatrix Canonical n) i j) := by
        unfold gramDeformScalar identity
        rw [SquareMatrix.add_apply, SquareMatrix.add_apply, scaleIdentity_apply, scaleIdentity_apply,
          SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply, matrixOfFn_apply]
        have hSub : (⟨r2, 0⟩ : Canonical) - ⟨r1, 0⟩ = ⟨r2 - r1, 0⟩ :=
          Gaussian.Basic.ext rfl (by change (0 : Rational) - 0 = 0; ring1)
        have hSub1 : (⟨1 - r2, 0⟩ : Canonical) - ⟨1 - r1, 0⟩ = -(⟨r2 - r1, 0⟩ : Canonical) :=
          Gaussian.Basic.ext (by change (1 - r2) - (1 - r1) = -(r2 - r1); ring1)
            (by change (0 : Rational) - 0 = -0; ring1)
        by_cases h : i = j
        · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
          calc
            (⟨1 - r2, 0⟩ + ⟨r2, 0⟩ * mul (adjoint Y) Y i j) -
                (⟨1 - r1, 0⟩ + ⟨r1, 0⟩ * mul (adjoint Y) Y i j) =
                ((⟨1 - r2, 0⟩ : Canonical) - ⟨1 - r1, 0⟩) +
                  ((⟨r2, 0⟩ : Canonical) - ⟨r1, 0⟩) * mul (adjoint Y) Y i j := by ring1
            _ = _ := by rw [hSub1, hSub]; ring1
        · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, zero_add, zero_add]
          calc
            (⟨r2, 0⟩ : Canonical) * mul (adjoint Y) Y i j - (⟨r1, 0⟩ : Canonical) * mul (adjoint Y) Y i j =
                ((⟨r2, 0⟩ : Canonical) - ⟨r1, 0⟩) * (mul (adjoint Y) Y i j - 0) := by ring1
            _ = _ := by rw [hSub]
      have hFac : (Q i j + (⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) * gramDeformScalar r2 Y i j)) -
          (Q i j + (⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) * gramDeformScalar r1 Y i j)) =
          (⟨0, sgn⟩ : Canonical) *
            ((⟨s, 0⟩ : Canonical) * (gramDeformScalar r2 Y i j - gramDeformScalar r1 Y i j)) := by
        ring1
      rw [hFac, hGDiff, Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul]
      have hNormI : normSq (⟨0, sgn⟩ : Canonical) = 1 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        calc (0 : Rational) * 0 + sgn * sgn = sgn ^ 2 := by ring1
          _ = 1 := hSgn
      have hNormS : normSq (⟨s, 0⟩ : Canonical) = s ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change s * s + 0 * 0 = s ^ 2; ring1
      have hNormD : normSq (⟨r2 - r1, 0⟩ : Canonical) = (r2 - r1) ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change (r2 - r1) * (r2 - r1) + 0 * 0 = (r2 - r1) ^ 2; ring1
      have hNormSub : normSq (mul (adjoint Y) Y i j - (identity : SquareMatrix Canonical n) i j) ≤ 4 * M := by
        have hSubEq : mul (adjoint Y) Y i j - (identity : SquareMatrix Canonical n) i j =
            mul (adjoint Y) Y i j + (-((identity : SquareMatrix Canonical n) i j)) := by ring1
        rw [hSubEq]
        have h2 := normSq_add_le_two (mul (adjoint Y) Y i j) (-((identity : SquareMatrix Canonical n) i j))
        have hNeg : normSq (-((identity : SquareMatrix Canonical n) i j)) =
            normSq ((identity : SquareMatrix Canonical n) i j) := by
          let e : Canonical := (identity : SquareMatrix Canonical n) i j
          rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
          change (-e.re) * (-e.re) + (-e.im) * (-e.im) = e.re * e.re + e.im * e.im; ring1
        rw [hNeg] at h2
        exact (h2.trans (add_le_add_direct
          (mul_le_mul_of_nonneg_left_direct (hB i j).2 (by decide : (0 : Rational) ≤ 2))
          (mul_le_mul_of_nonneg_left_direct (hIdEntry i j) (by decide : (0 : Rational) ≤ 2)))).trans_eq (by ring1)
      rw [hNormI, hNormS, hNormD, one_mul]
      have h1 : (r2 - r1) ^ 2 * normSq (mul (adjoint Y) Y i j - (identity : SquareMatrix Canonical n) i j) ≤
          (4 * M) * (r2 - r1) ^ 2 := by
        rw [mul_comm (4 * M)]; exact mul_le_mul_of_nonneg_left_direct hNormSub (sq_nonneg_direct (r2 - r1))
      exact (mul_le_mul_direct hSLe1 h1
        (mul_nonneg_direct (sq_nonneg_direct (r2 - r1)) (Gaussian.Norm.Basic.normSq_nonneg _))
        (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul _)
    let G1 := SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (gramDeformScalar r1 Y)
    let G2 := SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (gramDeformScalar r2 Y)
    have hDMinus := scalarDeterminant_diff_normSq_le n (minusImag Q G1) (minusImag Q G2) hMcomb
      (mul_nonneg_direct (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) hM) (sq_nonneg_direct (r2 - r1)))
      (fun i j => by
        rw [minusImag_apply, SquareMatrix.Arithmetic.scale_apply]; exact hEntry r1 hr1 (-1) (by decide) i j)
      (fun i j => by
        rw [minusImag_apply, SquareMatrix.Arithmetic.scale_apply]; exact hEntry r2 hr2 (-1) (by decide) i j)
      (fun i j => by
        rw [minusImag_apply, minusImag_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply]
        exact hDiffEntry (-1) (by decide) i j)
    have hDPlus := scalarDeterminant_diff_normSq_le n (plusImag Q G1) (plusImag Q G2) hMcomb
      (mul_nonneg_direct (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) hM) (sq_nonneg_direct (r2 - r1)))
      (fun i j => by rw [plusImag_apply, SquareMatrix.Arithmetic.scale_apply]; exact hEntry r1 hr1 1 (by decide) i j)
      (fun i j => by rw [plusImag_apply, SquareMatrix.Arithmetic.scale_apply]; exact hEntry r2 hr2 1 (by decide) i j)
      (fun i j => by
        rw [plusImag_apply, plusImag_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply]
        exact hDiffEntry 1 (by decide) i j)
    have hValA := scalarDeterminant_normSq_le n (minusImag Q G1) hMcomb
      (fun i j => by
        rw [minusImag_apply, SquareMatrix.Arithmetic.scale_apply]; exact hEntry r1 hr1 (-1) (by decide) i j)
    have hValB := scalarDeterminant_normSq_le n (plusImag Q G2) hMcomb
      (fun i j => by rw [plusImag_apply, SquareMatrix.Arithmetic.scale_apply]; exact hEntry r2 hr2 1 (by decide) i j)
    have hRay := souriauRay_diff_bound (detValBound_nonneg n hMcomb)
      (mul_nonneg_direct (detDiffBound_nonneg n hMcomb)
        (mul_nonneg_direct (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) hM) (sq_nonneg_direct (r2 - r1))))
      hValA hValB hDMinus hDPlus
    exact (hRay.trans_eq (by dsimp only [lipVal]; ring1)).trans_lt (hSmall.trans_le hFloorAt)
  -- Telescope across a finite rational grid `k / steps` (`k = 0 .. steps`) from `r = 0` to `r = 1`!
  have hStepWinding (r1 r2 : Rational) (hr1 : (0 : Rational) ≤ r1 ∧ r1 ≤ 1) (hr2 : (0 : Rational) ≤ r2 ∧ r2 ≤ 1)
      (hSmall : lipVal * (r2 - r1) ^ 2 < floorVal) :
      (dLoop r2 hr2).winding = (dLoop r1 hr1).winding := by
    let syncR : SyncChains (dLoop r1 hr1).chain (dLoop r2 hr2).chain :=
      SyncChains.append (syncDeformPathChains gYPos r1 r2 hr1 hr2 path gapY)
        (.cons
          ((deformCapEdge_lower _ _ _ _ _ _ _ _ _ _).trans (deformCapEdge_lower _ _ _ _ _ _ _ _ _ _).symm)
          ((deformCapEdge_upper _ _ _ _ _ _ _ _ _ _).trans (deformCapEdge_upper _ _ _ _ _ _ _ _ _ _).symm)
          ((deformCapEdge_forward _ _ _ _ _ _ _ _ _ _).trans (deformCapEdge_forward _ _ _ _ _ _ _ _ _ _).symm)
          (.cons
            ((positiveRealBridge_lower _ _ _ _).trans (positiveRealBridge_lower _ _ _ _).symm)
            ((positiveRealBridge_upper _ _ _ _).trans (positiveRealBridge_upper _ _ _ _).symm)
            ((positiveRealBridge_forward _ _ _ _).trans (positiveRealBridge_forward _ _ _ _).symm)
            (.cons
              ((deformCapEdge_lower _ _ _ _ _ _ _ _ _ _).trans (deformCapEdge_lower _ _ _ _ _ _ _ _ _ _).symm)
              ((deformCapEdge_upper _ _ _ _ _ _ _ _ _ _).trans (deformCapEdge_upper _ _ _ _ _ _ _ _ _ _).symm)
              ((deformCapEdge_forward _ _ _ _ _ _ _ _ _ _).trans (deformCapEdge_forward _ _ _ _ _ _ _ _ _ _).symm)
              (SyncChains.castStop _ _ (.nil _ _)))))
    let rec hPathRPos : {p0 : LagrangianPiece n} → {t0 : List (LagrangianPiece n)} →
        (ch : LagrangianPath (p0 :: t0)) →
        (hGY : ∀ q ∈ p0 :: t0, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
          ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (q.evalY t) v)) →
        (hBM : ∀ q ∈ p0 :: t0, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
          ∀ i j : Fin n, normSq (mul (adjoint (q.evalY t)) (q.evalX t) i j) ≤ M ∧
            normSq (mul (adjoint (q.evalY t)) (q.evalY t) i j) ≤ M) →
        (syncDeformPathChains gYPos r1 r2 hr1 hr2 ch hGY).PositiveDot
      | p, [], .single _, hGY, hBM =>
          syncChains_posDot_cons
            (fun t ht => by
              have htP : p.start ≤ t ∧ t ≤ p.stop :=
                ⟨Eq.mp (congrArg (· ≤ t) (deformPieceEdge_lower p gYPos _ r1 hr1)) ht.1,
                 Eq.mp (congrArg (t ≤ ·) (deformPieceEdge_upper p gYPos _ r1 hr1)) ht.2⟩
              have hFloorAt : floorVal ≤ normSq (souriauRay (mul (adjoint (p.evalY t)) (p.evalX t))
                  (SquareMatrix.Arithmetic.scale ⟨1, 0⟩ (gramDeformScalar r1 (p.evalY t)))) := by
                rw [hScale1Eq]
                have hQ : IsHermitian (mul (adjoint (p.evalY t)) (p.evalX t)) := by
                  apply (isHermitian_iff_adjoint _).mpr; rw [adjoint_mul, adjoint_adjoint]; exact p.isotropic t
                have hG := gramDeformScalar_hermitian r1 (p.evalY t)
                have hGapF (sgn : Rational) (hSgn : sgn ^ 2 = 1) (v : Data.Vector Canonical n) :
                    gFloor * Norm.vector v ≤
                      Norm.vector (matrixVector (SquareMatrix.add (mul (adjoint (p.evalY t)) (p.evalX t))
                        (SquareMatrix.Arithmetic.scale ⟨0, sgn⟩ (gramDeformScalar r1 (p.evalY t)))) v) :=
                  (mul_le_mul_of_nonneg_right_direct (Basic.min_le_left _ _) (Norm.vector_nonnegative v)).trans
                    (hermitian_add_imag_coercive_gap hQ hG hcGPos.le
                      (gramDeformScalar_coercive (hGY p (List.Mem.head _) t htP) hr1) sgn hSgn v)
                unfold souriauRay; rw [Gaussian.Norm.Basic.normSq_mul, hConjNorm]
                have hM : minusImag (mul (adjoint (p.evalY t)) (p.evalX t)) (gramDeformScalar r1 (p.evalY t)) =
                    SquareMatrix.add (mul (adjoint (p.evalY t)) (p.evalX t))
                      (SquareMatrix.Arithmetic.scale ⟨0, -1⟩ (gramDeformScalar r1 (p.evalY t))) := by
                  apply SquareMatrix.matrix_ext; intro i j
                  rw [minusImag_apply, SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply]
                have hP : plusImag (mul (adjoint (p.evalY t)) (p.evalX t)) (gramDeformScalar r1 (p.evalY t)) =
                    SquareMatrix.add (mul (adjoint (p.evalY t)) (p.evalX t))
                      (SquareMatrix.Arithmetic.scale ⟨0, 1⟩ (gramDeformScalar r1 (p.evalY t))) := by
                  apply SquareMatrix.matrix_ext; intro i j
                  rw [plusImag_apply, SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply]
                rw [hM, hP]; dsimp only [floorVal]; rw [pow_two]
                have h1 := det_normSq_lower_of_actionGap _ hGFloorPos (hGapF (-1) (by decide))
                have h2 := det_normSq_lower_of_actionGap _ hGFloorPos (hGapF 1 (by decide))
                exact mul_le_mul_direct h1 h2
                  (pow_pos_direct hGFloorPos n).le ((pow_pos_direct hGFloorPos n).le.trans h1)
              have hDom := hDeformDom (p.evalX t) (p.evalY t) (hBM p (List.Mem.head _) t htP)
                1 r1 r2 ⟨by decide, Basic.le_refl 1⟩ hr1 hr2 hFloorAt hSmall
              rw [hScale1Eq, hScale1Eq,
                ← deformPieceEdge_evalAt p gYPos (hGY p (List.Mem.head _)) r1 hr1 t,
                ← deformPieceEdge_evalAt p gYPos (hGY p (List.Mem.head _)) r2 hr2 t] at hDom
              exact positiveDot_of_evalAt_normSq_lt hDom)
            (hCastStopPos _ _)
      | p, _ :: _, .cons _ _ _ _ _ tailCh, hGY, hBM =>
          have hCastStart : ∀ {x1 y1 z1 x2 y2 z2 : Canonical}
              {c1 : ClearChain x1 z1} {c2 : ClearChain x2 z2}
              (e1 : x1 = y1) (e2 : x2 = y2) (s : SyncChains c1 c2),
              s.PositiveDot → (SyncChains.castStart e1 e2 s).PositiveDot := by
            intro _ _ _ _ _ _ _ _ e1 e2 s hs; cases e1; cases e2; exact hs
          syncChains_posDot_cons
            (fun t ht => by
              have htP : p.start ≤ t ∧ t ≤ p.stop :=
                ⟨Eq.mp (congrArg (· ≤ t) (deformPieceEdge_lower p gYPos _ r1 hr1)) ht.1,
                 Eq.mp (congrArg (t ≤ ·) (deformPieceEdge_upper p gYPos _ r1 hr1)) ht.2⟩
              have hFloorAt : floorVal ≤ normSq (souriauRay (mul (adjoint (p.evalY t)) (p.evalX t))
                  (SquareMatrix.Arithmetic.scale ⟨1, 0⟩ (gramDeformScalar r1 (p.evalY t)))) := by
                rw [hScale1Eq]
                have hQ : IsHermitian (mul (adjoint (p.evalY t)) (p.evalX t)) := by
                  apply (isHermitian_iff_adjoint _).mpr; rw [adjoint_mul, adjoint_adjoint]; exact p.isotropic t
                have hG := gramDeformScalar_hermitian r1 (p.evalY t)
                have hGapF (sgn : Rational) (hSgn : sgn ^ 2 = 1) (v : Data.Vector Canonical n) :
                    gFloor * Norm.vector v ≤
                      Norm.vector (matrixVector (SquareMatrix.add (mul (adjoint (p.evalY t)) (p.evalX t))
                        (SquareMatrix.Arithmetic.scale ⟨0, sgn⟩ (gramDeformScalar r1 (p.evalY t)))) v) :=
                  (mul_le_mul_of_nonneg_right_direct (Basic.min_le_left _ _) (Norm.vector_nonnegative v)).trans
                    (hermitian_add_imag_coercive_gap hQ hG hcGPos.le
                      (gramDeformScalar_coercive (hGY p (List.Mem.head _) t htP) hr1) sgn hSgn v)
                unfold souriauRay; rw [Gaussian.Norm.Basic.normSq_mul, hConjNorm]
                have hM : minusImag (mul (adjoint (p.evalY t)) (p.evalX t)) (gramDeformScalar r1 (p.evalY t)) =
                    SquareMatrix.add (mul (adjoint (p.evalY t)) (p.evalX t))
                      (SquareMatrix.Arithmetic.scale ⟨0, -1⟩ (gramDeformScalar r1 (p.evalY t))) := by
                  apply SquareMatrix.matrix_ext; intro i j
                  rw [minusImag_apply, SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply]
                have hP : plusImag (mul (adjoint (p.evalY t)) (p.evalX t)) (gramDeformScalar r1 (p.evalY t)) =
                    SquareMatrix.add (mul (adjoint (p.evalY t)) (p.evalX t))
                      (SquareMatrix.Arithmetic.scale ⟨0, 1⟩ (gramDeformScalar r1 (p.evalY t))) := by
                  apply SquareMatrix.matrix_ext; intro i j
                  rw [plusImag_apply, SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply]
                rw [hM, hP]; dsimp only [floorVal]; rw [pow_two]
                have h1 := det_normSq_lower_of_actionGap _ hGFloorPos (hGapF (-1) (by decide))
                have h2 := det_normSq_lower_of_actionGap _ hGFloorPos (hGapF 1 (by decide))
                exact mul_le_mul_direct h1 h2
                  (pow_pos_direct hGFloorPos n).le ((pow_pos_direct hGFloorPos n).le.trans h1)
              have hDom := hDeformDom (p.evalX t) (p.evalY t) (hBM p (List.Mem.head _) t htP)
                1 r1 r2 ⟨by decide, Basic.le_refl 1⟩ hr1 hr2 hFloorAt hSmall
              rw [hScale1Eq, hScale1Eq,
                ← deformPieceEdge_evalAt p gYPos (hGY p (List.Mem.head _)) r1 hr1 t,
                ← deformPieceEdge_evalAt p gYPos (hGY p (List.Mem.head _)) r2 hr2 t] at hDom
              exact positiveDot_of_evalAt_normSq_lt hDom)
            (hCastStart _ _ _
              (hPathRPos tailCh (fun q hq => hGY q (List.Mem.tail _ hq)) (fun q hq => hBM q (List.Mem.tail _ hq))))
    have hCapRPos (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
        (gQ : Rational) (gQPos : 0 < gQ) (hGQLe : gQMin ≤ gQ)
        (gapQ : ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint Y) X) v))
        (gapYv : ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector Y v))
        (hBXY : ∀ i j : Fin n, normSq (mul (adjoint Y) X i j) ≤ M ∧ normSq (mul (adjoint Y) Y i j) ≤ M)
        (fwd : Bool) :
        ∀ s : Rational,
          (deformCapEdge X Y iso gQPos gYPos gapQ gapYv r1 hr1 fwd).lower ≤ s ∧
          s ≤ (deformCapEdge X Y iso gQPos gYPos gapQ gapYv r1 hr1 fwd).upper →
          0 < ((deformCapEdge X Y iso gQPos gYPos gapQ gapYv r1 hr1 fwd).evalAt s).re *
              ((deformCapEdge X Y iso gQPos gYPos gapQ gapYv r2 hr2 fwd).evalAt s).re +
              ((deformCapEdge X Y iso gQPos gYPos gapQ gapYv r1 hr1 fwd).evalAt s).im *
              ((deformCapEdge X Y iso gQPos gYPos gapQ gapYv r2 hr2 fwd).evalAt s).im := by
      intro s hs
      have hs01 : (0 : Rational) ≤ s ∧ s ≤ 1 :=
        ⟨Eq.mp (congrArg (· ≤ s) (deformCapEdge_lower X Y iso gQPos gYPos gapQ gapYv r1 hr1 fwd)) hs.1,
         Eq.mp (congrArg (s ≤ ·) (deformCapEdge_upper X Y iso gQPos gYPos gapQ gapYv r1 hr1 fwd)) hs.2⟩
      have hFloorAt : floorVal ≤ normSq (souriauRay (mul (adjoint Y) X)
          (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (gramDeformScalar r1 Y))) := by
        have hQ : IsHermitian (mul (adjoint Y) X) := by
          apply (isHermitian_iff_adjoint _).mpr; rw [adjoint_mul, adjoint_adjoint, iso]
        have hG := gramDeformScalar_hermitian r1 Y
        have hGapQMin (v : Data.Vector Canonical n) :
            gQMin * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint Y) X) v) :=
          (mul_le_mul_of_nonneg_right_direct hGQLe (Norm.vector_nonnegative v)).trans (gapQ v)
        have hGapF (sgn : Rational) (hSgn : sgn ^ 2 = 1) (v : Data.Vector Canonical n) :
            gFloor * Norm.vector v ≤
              Norm.vector (matrixVector (SquareMatrix.add (mul (adjoint Y) X)
                (SquareMatrix.Arithmetic.scale ⟨0, sgn⟩ (SquareMatrix.Arithmetic.scale ⟨s, 0⟩
                  (gramDeformScalar r1 Y)))) v) :=
          (mul_le_mul_of_nonneg_right_direct (Basic.min_le_right _ _) (Norm.vector_nonnegative v)).trans
            (hermitian_add_imag_cap_gap hQ hG hcGPos hMGMaxNonneg hGapQMin
              (gramDeformScalar_coercive gapYv hr1)
              (hGramUpper Y (fun a b => (hBXY a b).2) r1 hr1) s sgn hs01.1 hSgn v)
        unfold souriauRay; rw [Gaussian.Norm.Basic.normSq_mul, hConjNorm]
        have hM : minusImag (mul (adjoint Y) X) (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (gramDeformScalar r1 Y)) =
            SquareMatrix.add (mul (adjoint Y) X)
              (SquareMatrix.Arithmetic.scale ⟨0, -1⟩
                (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (gramDeformScalar r1 Y))) := by
          apply SquareMatrix.matrix_ext; intro i j
          rw [minusImag_apply, SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply,
            SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply]
        have hP : plusImag (mul (adjoint Y) X) (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (gramDeformScalar r1 Y)) =
            SquareMatrix.add (mul (adjoint Y) X)
              (SquareMatrix.Arithmetic.scale ⟨0, 1⟩
                (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (gramDeformScalar r1 Y))) := by
          apply SquareMatrix.matrix_ext; intro i j
          rw [plusImag_apply, SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply,
            SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply]
        rw [hM, hP]; dsimp only [floorVal]; rw [pow_two]
        have h1 := det_normSq_lower_of_actionGap _ hGFloorPos (hGapF (-1) (by decide))
        have h2 := det_normSq_lower_of_actionGap _ hGFloorPos (hGapF 1 (by decide))
        exact mul_le_mul_direct h1 h2 (pow_pos_direct hGFloorPos n).le ((pow_pos_direct hGFloorPos n).le.trans h1)
      have hDom := hDeformDom X Y hBXY s r1 r2 hs01 hr1 hr2 hFloorAt hSmall
      rw [← deformCapEdge_evalAt X Y iso gQPos gYPos gapQ gapYv r1 hr1 fwd s,
        ← deformCapEdge_evalAt X Y iso gQPos gYPos gapQ gapYv r2 hr2 fwd s] at hDom
      exact positiveDot_of_evalAt_normSq_lt hDom
    exact ClosedLoop.positiveDot_winding syncR
      (syncChains_posDot_append (syncDeformPathChains gYPos r1 r2 hr1 hr2 path gapY) _
        (hPathRPos path gapY hMBound)
        (syncChains_posDot_cons
          (hCapRPos path.stopX path.stopY (stop_isotropic path) gQB gQBPos (Basic.min_le_right _ _) gapQB'
            (gapY path.lastPiece (lastPiece_mem path) path.lastPiece.stop ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩)
            (hMBound path.lastPiece (lastPiece_mem path) path.lastPiece.stop
              ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩)
            false)
          (syncChains_posDot_cons
            (fun s hs => hBridgePos _ _ _ _ _ _ _ _ s hs)
            (syncChains_posDot_cons
              (hCapRPos path.startX path.startY (start_isotropic path) gQA gQAPos (Basic.min_le_left _ _) gapQA'
                (gapY piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩)
                (hMBound piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩)
                true)
              (hCastStopPos _ _)))))
  let ratio : Rational := lipVal / floorVal
  have ratioNonneg : 0 ≤ ratio := div_nonneg_direct hLipNonneg hFloorPos.le
  let steps : Nat := Data.Rat.Rounding.Floor.ceilNat ratio + 1
  have stepsPos : 0 < steps := Nat.zero_lt_succ _
  have stepsRatPos : (0 : Rational) < (steps : Rational) := Rat.Fraction.Cast.Order.natCast_pos_direct stepsPos
  have ratioLtSteps : ratio < (steps : Rational) :=
    (Data.Rat.Rounding.Floor.le_natCast_ceilNat_of_nonneg ratioNonneg).trans_lt
      (Rat.Fraction.Cast.Order.natCast_lt_direct (Nat.lt_succ_self _))
  have stepsGe1 : (1 : Rational) ≤ (steps : Rational) := Rat.Fraction.Cast.Order.natCast_le_direct stepsPos
  have stepsLeSq : (steps : Rational) ≤ (steps : Rational) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left_direct stepsGe1 stepsRatPos.le
    rwa [mul_one, ← pow_two] at h
  have stepBound : lipVal * ((1 : Rational) / (steps : Rational)) ^ 2 < floorVal := by
    have mulFloor := mul_lt_mul_of_pos_right_direct (ratioLtSteps.trans_le stepsLeSq) hFloorPos
    have ratioCancel : ratio * floorVal = lipVal := by
      dsimp only [ratio]
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
        Rat.Fraction.Field.inv_mul_cancel floorVal hFloorPos.ne.symm, mul_one]
    rw [ratioCancel] at mulFloor
    have invSqEq : ((1 : Rational) / (steps : Rational)) ^ 2 * (steps : Rational) ^ 2 = 1 := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, one_mul, pow_two, pow_two]
      calc
        ((steps : Rational)⁻¹ * (steps : Rational)⁻¹) * ((steps : Rational) * (steps : Rational)) =
            ((steps : Rational)⁻¹ * (steps : Rational)) * ((steps : Rational)⁻¹ * (steps : Rational)) := by ring1
        _ = 1 * 1 := by rw [Rat.Fraction.Field.inv_mul_cancel _ stepsRatPos.ne.symm]
        _ = 1 := one_mul 1
    have sqInvPos : 0 < ((1 : Rational) / (steps : Rational)) ^ 2 :=
      exact_rational_sq_pos (div_pos_direct (show (0 : Rational) < 1 by decide) stepsRatPos).ne.symm
    have scaled := mul_lt_mul_of_pos_right_direct mulFloor sqInvPos
    have rhsEq : (steps : Rational) ^ 2 * floorVal * ((1 : Rational) / (steps : Rational)) ^ 2 = floorVal := by
      calc
        (steps : Rational) ^ 2 * floorVal * ((1 : Rational) / (steps : Rational)) ^ 2 =
            (((1 : Rational) / (steps : Rational)) ^ 2 * (steps : Rational) ^ 2) * floorVal := by ring1
        _ = 1 * floorVal := by rw [invSqEq]
        _ = floorVal := one_mul floorVal
    rwa [rhsEq] at scaled
  have hInGrid (k : Nat) (hk : k ≤ steps) :
      (0 : Rational) ≤ (k : Rational) / (steps : Rational) ∧ (k : Rational) / (steps : Rational) ≤ 1 := by
    refine ⟨div_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k)) stepsRatPos.le, ?_⟩
    have h := mul_le_mul_of_nonneg_right_direct
      (Rat.Fraction.Cast.Order.natCast_le_direct hk) (inv_pos_direct stepsRatPos).le
    rwa [Rat.Fraction.Field.mul_inv_cancel _ stepsRatPos.ne.symm,
      ← Rat.Fraction.Field.div_eq_mul_inv_direct] at h
  have gridEq : ∀ k : Nat, (hk : k ≤ steps) →
      (dLoop ((k : Rational) / (steps : Rational)) (hInGrid k hk)).winding =
        (dLoop 0 ⟨Basic.le_refl 0, by decide⟩).winding := by
    intro k
    induction k with
    | zero =>
        intro hk
        have h0 : ((0 : Nat) : Rational) / (steps : Rational) = 0 := by
          change (0 : Rational) / (steps : Rational) = 0
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct, zero_mul]
        have hSmall0 : lipVal * (((0 : Nat) : Rational) / (steps : Rational) - 0) ^ 2 < floorVal := by
          rw [h0, show (0 : Rational) - 0 = 0 by ring1, show (0 : Rational) ^ 2 = 0 by decide, mul_zero]
          exact hFloorPos
        exact hStepWinding 0 _ ⟨Basic.le_refl 0, by decide⟩ (hInGrid 0 hk) hSmall0
    | succ k ih =>
        intro hk
        have prevLe : k ≤ steps := Nat.le_of_succ_le hk
        have diffEq : ((k + 1 : Nat) : Rational) / (steps : Rational) -
            (k : Rational) / (steps : Rational) = (1 : Rational) / (steps : Rational) := by
          rw [Rat.Fraction.Cast.natCast_add_direct k 1, Rat.Fraction.Field.div_eq_mul_inv_direct,
            Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          change ((k : Rational) + 1) * (steps : Rational)⁻¹ - (k : Rational) * (steps : Rational)⁻¹ =
            1 * (steps : Rational)⁻¹
          ring1
        exact (hStepWinding _ _ (hInGrid k prevLe) (hInGrid (k + 1) hk) (by rw [diffEq]; exact stepBound)).trans
          (ih prevLe)
  have h1Eq : (steps : Rational) / (steps : Rational) = 1 := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.mul_inv_cancel _ stepsRatPos.ne.symm]
  have hAtGrid1 : (dLoop 1 ⟨by decide, Basic.le_refl 1⟩).winding =
      (dLoop ((steps : Rational) / (steps : Rational)) (hInGrid steps (Nat.le_refl steps))).winding :=
    hStepWinding _ 1 (hInGrid steps (Nat.le_refl steps)) ⟨by decide, Basic.le_refl 1⟩ (by
      rw [h1Eq, show (1 : Rational) - 1 = 0 by ring1, show (0 : Rational) ^ 2 = 0 by decide, mul_zero]
      exact hFloorPos)
  exact hAt1.symm.trans (hAtGrid1.trans ((gridEq steps (Nat.le_refl steps)).trans hAt0))

/-- Constructive Robbin–Salamon crossing theorem for any certified transverse crossing inventory
`inv : PathInventory (crossingFormChain path)` of the crossing form `Q(t) = Y(t)^* X(t)`. -/
theorem maslovIndex_eq_crossingForm_spectralFlow {n : Nat}
    {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (inv : PathInventory (crossingFormChain path))
    (gA gB gY : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB) (gYPos : 0 < gY)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v))
    (gapY : ∀ q ∈ piece :: tail, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (q.evalY t) v)) :
    maslovIndex path gA gB gAPos gBPos gapA gapB = inv.signedFlow :=
  (maslovIndex_eq_crossingForm_cayleyWinding path gA gB
    inv.startClear.inverse.actionGap inv.endClear.inverse.actionGap gY
    gAPos gBPos inv.startClear.inverse.actionGap_pos inv.endClear.inverse.actionGap_pos gYPos
    gapA gapB inv.startClear.inverse.actionGap_lower inv.endClear.inverse.actionGap_lower gapY).trans
    (cayleyWinding_eq_signedFlow inv
      inv.startClear.inverse.actionGap inv.endClear.inverse.actionGap
      inv.startClear.inverse.actionGap_pos inv.endClear.inverse.actionGap_pos
      inv.startClear.inverse.actionGap_lower inv.endClear.inverse.actionGap_lower)

/-- Extract zero start-endpoint nullity from an `IsolatedPathInventoryFrom`. -/
theorem isolatedStartZero {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    IsolatedPathInventoryFrom chain startPoint startGe startLt →
    (Diagonalization.build (piece.eval startPoint)
      (piece.eval_hermitian chain.headHermitian startPoint)).signCounts.zero = 0
  | _, _, _, _, _, _, .single _ _ seg => seg.start_zero_eq_zero
  | _, _, _, _, _, _, .clearJoin _ _ headSeg _ => headSeg.start_zero_eq_zero
  | _, _, _, _, _, _, .singularJoin _ _ _ _ _ headSeg _ => headSeg.start_zero_eq_zero

/-- Extract zero stop-endpoint nullity from an `IsolatedPathInventoryFrom`. -/
theorem isolatedStopZero {n : Nat}
    {piece : RawPiece n} {tail : List (RawPiece n)} {chain : Chain (piece :: tail)}
    {startPoint : Rational} {startGe : piece.start ≤ startPoint} {startLt : startPoint < piece.stop}
    (inv : IsolatedPathInventoryFrom chain startPoint startGe startLt) :
    (Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
      (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)).signCounts.zero = 0 := by
  induction inv with
  | single _ _ seg => exact seg.stop_zero_eq_zero
  | clearJoin _ _ _ _ ih => exact ih
  | singularJoin _ _ _ _ _ _ _ ih => exact ih

/-- Constructive Robbin–Salamon crossing theorem for any certified higher-order isolated crossing inventory
`inv : IsolatedPathInventory (crossingFormChain path)` of the crossing form `Q(t) = Y(t)^* X(t)`. -/
theorem maslovIndex_eq_crossingForm_isolatedFlow {n : Nat}
    {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (inv : IsolatedPathInventory (crossingFormChain path))
    (gA gB gY : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB) (gYPos : 0 < gY)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v))
    (gapY : ∀ q ∈ piece :: tail, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (q.evalY t) v)) :
    maslovIndex path gA gB gAPos gBPos gapA gapB = inv.signedFlow := by
  let startClear := endpointClearOfZeroNullity
    (Diagonalization.build ((crossingFormPiece piece).eval (crossingFormPiece piece).start)
      ((crossingFormPiece piece).eval_hermitian (crossingFormChain path).headHermitian (crossingFormPiece piece).start))
    (isolatedStartZero inv)
  let endClear := endpointClearOfZeroNullity
    (Diagonalization.build ((crossingFormChain path).lastPiece.eval (crossingFormChain path).lastPiece.stop)
      ((crossingFormChain path).lastPiece.eval_hermitian (crossingFormChain path).lastHermitian
        (crossingFormChain path).lastPiece.stop))
    (isolatedStopZero inv)
  exact (maslovIndex_eq_crossingForm_cayleyWinding path gA gB
    startClear.inverse.actionGap endClear.inverse.actionGap gY
    gAPos gBPos startClear.inverse.actionGap_pos endClear.inverse.actionGap_pos gYPos
    gapA gapB startClear.inverse.actionGap_lower endClear.inverse.actionGap_lower gapY).trans
    ((cayleyWinding_eq_inertia_diff (crossingFormChain path)
      startClear.inverse.actionGap endClear.inverse.actionGap
      startClear.inverse.actionGap_pos endClear.inverse.actionGap_pos
      startClear.inverse.actionGap_lower endClear.inverse.actionGap_lower).trans
      inv.signedFlow_eq_inertia_diff.symm)

/-- Frobenius operator-norm bound `‖M w‖² ≤ ‖M‖_F² * ‖w‖²` from `cauchySchwarz_canonical`. -/
theorem norm_matrixVector_le_matrix_mul_vector {n : Nat} (M : SquareMatrix Canonical n)
    (w : Data.Vector Canonical n) :
    Norm.vector (matrixVector M w) ≤ Norm.matrix M * Norm.vector w := by
  unfold Norm.vector Norm.matrix
  rw [← sumFin_mul_right]
  apply Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le
  intro r
  have hDot : matrixVector M w r = Vector.Dot.dot (conjugateVector (conjugateVector (M r))) w := by
    rw [matrixVector_apply]
    unfold Vector.Dot.dot
    apply sumFin_congr; intro c
    unfold conjugateVector
    rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply, Gaussian.Basic.conj_conj]
  have hConjNorm : Norm.vector (conjugateVector (M r)) = Norm.vector (M r) := by
    unfold Norm.vector conjugateVector
    apply sumFin_congr; intro c
    rw [Data.Vector.Basic.vectorOfFn_apply, Gaussian.Norm.Basic.normSq_conj]
  rw [hDot]
  have hCS := cauchySchwarz_canonical (conjugateVector (M r)) w
  rwa [hConjNorm] at hCS

/-- Derived horizontal-block action gap `gX > 0` from a crossing-form action gap on `Y^* X`. -/
@[expose] def derivedHorizontalGap {n : Nat} (Y : SquareMatrix Canonical n) (gQ : Rational) : Rational :=
  gQ / (Norm.matrix (adjoint Y) + 1)

/-- Positivity of `derivedHorizontalGap Y gQ` whenever `0 < gQ`. -/
theorem derivedHorizontalGap_pos {n : Nat} (Y : SquareMatrix Canonical n) {gQ : Rational} (gQPos : 0 < gQ) :
    0 < derivedHorizontalGap Y gQ := by
  unfold derivedHorizontalGap
  have hDenPos : 0 < Norm.matrix (adjoint Y) + 1 := by
    have h0 := Norm.matrix_nonnegative (adjoint Y)
    have h1 := add_lt_add_left_direct (by decide : (0 : Rational) < 1) (Norm.matrix (adjoint Y))
    rw [add_zero] at h1
    exact h0.trans_lt h1
  exact div_pos_direct gQPos hDenPos

/-- Any action gap `gQ > 0` on the crossing form `Y^* X` automatically implies the explicit
endpoint transversality gap `derivedHorizontalGap Y gQ` on `X`. -/
theorem actionGap_of_crossingFormGap {n : Nat} {X Y : SquareMatrix Canonical n} {gQ : Rational}
    (gapQ : ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector (mul (adjoint Y) X) v))
    (v : Data.Vector Canonical n) :
    derivedHorizontalGap Y gQ * Norm.vector v ≤ Norm.vector (matrixVector X v) := by
  unfold derivedHorizontalGap
  have hDenPos : 0 < Norm.matrix (adjoint Y) + 1 := by
    have h0 := Norm.matrix_nonnegative (adjoint Y)
    have h1 := add_lt_add_left_direct (by decide : (0 : Rational) < 1) (Norm.matrix (adjoint Y))
    rw [add_zero] at h1
    exact h0.trans_lt h1
  have hUpper : Norm.vector (matrixVector (mul (adjoint Y) X) v) ≤
      (Norm.matrix (adjoint Y) + 1) * Norm.vector (matrixVector X v) := by
    rw [matrixVector_mul]
    have hB := norm_matrixVector_le_matrix_mul_vector (adjoint Y) (matrixVector X v)
    have hLe : Norm.matrix (adjoint Y) ≤ Norm.matrix (adjoint Y) + 1 := by
      have h := add_le_add_direct (Basic.le_refl (Norm.matrix (adjoint Y))) (by decide : (0 : Rational) ≤ 1)
      calc Norm.matrix (adjoint Y) = Norm.matrix (adjoint Y) + 0 := by ring1
        _ ≤ Norm.matrix (adjoint Y) + 1 := h
    exact hB.trans (mul_le_mul_of_nonneg_right_direct hLe (Norm.vector_nonnegative _))
  have hChain := (gapQ v).trans hUpper
  have hMul := mul_le_mul_of_nonneg_left_direct hChain (inv_pos_direct hDenPos).le
  have hL : (Norm.matrix (adjoint Y) + 1)⁻¹ * (gQ * Norm.vector v) =
      (gQ / (Norm.matrix (adjoint Y) + 1)) * Norm.vector v := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
  have hR : (Norm.matrix (adjoint Y) + 1)⁻¹ * ((Norm.matrix (adjoint Y) + 1) * Norm.vector (matrixVector X v)) =
      Norm.vector (matrixVector X v) := by
    rw [← mul_assoc, Rat.Fraction.Field.inv_mul_cancel _ hDenPos.ne.symm, one_mul]
  rwa [hL, hR] at hMul

/-- Gap-free Robbin–Salamon crossing theorem for a transverse `PathInventory (crossingFormChain path)`:
derives both endpoint transversality gaps `gapA`/`gapB` automatically from `inv` without requiring
separate horizontal-block gap hypotheses from the caller. -/
theorem maslovIndex_of_crossingFormInventory {n : Nat}
    {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (inv : PathInventory (crossingFormChain path))
    (gY : Rational) (gYPos : 0 < gY)
    (gapY : ∀ q ∈ piece :: tail, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (q.evalY t) v)) :
    maslovIndex path
      (derivedHorizontalGap path.startY inv.startClear.inverse.actionGap)
      (derivedHorizontalGap path.stopY inv.endClear.inverse.actionGap)
      (derivedHorizontalGap_pos path.startY inv.startClear.inverse.actionGap_pos)
      (derivedHorizontalGap_pos path.stopY inv.endClear.inverse.actionGap_pos)
      (actionGap_of_crossingFormGap (fun v => by
        have hEq : (crossingFormPiece piece).eval (crossingFormPiece piece).start =
            mul (adjoint path.startY) path.startX := by
          rw [crossingFormPiece_eval]; cases path <;> rfl
        rw [← hEq]; exact inv.startClear.inverse.actionGap_lower v))
      (actionGap_of_crossingFormGap (fun v => by
        have hEq : (crossingFormChain path).lastPiece.eval (crossingFormChain path).lastPiece.stop =
            mul (adjoint path.stopY) path.stopX := by
          rw [crossingFormChain_lastPiece, crossingFormPiece_eval]; rfl
        rw [← hEq]; exact inv.endClear.inverse.actionGap_lower v)) =
      inv.signedFlow :=
  maslovIndex_eq_crossingForm_spectralFlow path inv _ _ gY _ _ gYPos _ _ gapY

/-- Gap-free Robbin–Salamon crossing theorem for a higher-order `IsolatedPathInventory (crossingFormChain path)`:
derives both endpoint transversality gaps automatically from `inv`. -/
theorem maslovIndex_of_isolatedCrossingFormInventory {n : Nat}
    {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (inv : IsolatedPathInventory (crossingFormChain path))
    (gY : Rational) (gYPos : 0 < gY)
    (gapY : ∀ q ∈ piece :: tail, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (q.evalY t) v)) :
    let startClear := endpointClearOfZeroNullity
      (Diagonalization.build ((crossingFormPiece piece).eval (crossingFormPiece piece).start)
        ((crossingFormPiece piece).eval_hermitian (crossingFormChain path).headHermitian
          (crossingFormPiece piece).start))
      (isolatedStartZero inv)
    let endClear := endpointClearOfZeroNullity
      (Diagonalization.build ((crossingFormChain path).lastPiece.eval (crossingFormChain path).lastPiece.stop)
        ((crossingFormChain path).lastPiece.eval_hermitian (crossingFormChain path).lastHermitian
          (crossingFormChain path).lastPiece.stop))
      (isolatedStopZero inv)
    maslovIndex path
      (derivedHorizontalGap path.startY startClear.inverse.actionGap)
      (derivedHorizontalGap path.stopY endClear.inverse.actionGap)
      (derivedHorizontalGap_pos path.startY startClear.inverse.actionGap_pos)
      (derivedHorizontalGap_pos path.stopY endClear.inverse.actionGap_pos)
      (actionGap_of_crossingFormGap (fun v => by
        have hEq : (crossingFormPiece piece).eval (crossingFormPiece piece).start =
            mul (adjoint path.startY) path.startX := by
          rw [crossingFormPiece_eval]; cases path <;> rfl
        rw [← hEq]; exact startClear.inverse.actionGap_lower v))
      (actionGap_of_crossingFormGap (fun v => by
        have hEq : (crossingFormChain path).lastPiece.eval (crossingFormChain path).lastPiece.stop =
            mul (adjoint path.stopY) path.stopX := by
          rw [crossingFormChain_lastPiece, crossingFormPiece_eval]; rfl
        rw [← hEq]; exact endClear.inverse.actionGap_lower v)) =
      inv.signedFlow :=
  maslovIndex_eq_crossingForm_isolatedFlow path inv _ _ gY _ _ gYPos _ _ gapY

end Purelib.LinearAlgebra.SpectralFlow.Maslov
