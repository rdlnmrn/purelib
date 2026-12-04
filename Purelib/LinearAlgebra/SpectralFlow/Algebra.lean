module

public import Purelib.LinearAlgebra.SpectralFlow.Deformation
public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Congruence
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Positive
import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Diagonal
import Purelib.LinearAlgebra.Matrix.Inverse.ExactPivotInverse
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Normalize
import Purelib.LinearAlgebra.Matrix.NormalForm.Kernel
import Purelib.LinearAlgebra.Matrix.Pivot
import Purelib.LinearAlgebra.Vector.Unit
import Purelib.Polynomial.Dense.GCD
import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.DropWhile.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Algebraic, congruence, threshold, and monotonicity laws for finite spectral flow

Constructive path operations (direct sums, negation, threshold shifts, and
invertible polynomial congruences), loop and congruence vanishing/invariance,
spectral-window flux, and Loewner/Weyl monotonicity for Hermitian spectral flow.
-/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Algebra

open Purelib.Data
open Data.Fin (addCases addCases_split addCases_left addCases_right)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical conj)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_congr sumFin_add sumFin_neg sumFin_sub sumFin_zero sumFin_succ
   sumFin_mul_left sumFin_mul_right sumFin_ite_eq sumFin_split sumFin_bijection)
open Purelib.Algebra.FiniteSum.Gaussian (conj_sumFin)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_le_sum)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Multiplication
  (mul matrixVector matrixVector_apply matrixVector_mul scaleIdentity scaleIdentity_apply)
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic (ScaledInverse)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization (EndpointClear)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.GCD (extendedGCD)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
  (denseLipschitzBound denseLipschitzBound_pos normSq_eval_sub_eval_le_denseLipschitzBound)
open Purelib.Polynomial.Dense.Gaussian.Components (realPart eval_realPart)
open Purelib.Polynomial.Dense.Gaussian.Extensionality (gaussian_normalized_eq_of_eval_eq)
open Purelib.LinearAlgebra.SpectralFlow
open Purelib.LinearAlgebra.SpectralFlow.Crossings
open Purelib.LinearAlgebra.SpectralFlow.Suspension hiding PolyMatrix
open Purelib.LinearAlgebra.SpectralFlow.Index
open Purelib.LinearAlgebra.SpectralFlow.Deformation

/-! ## Helper lemmas for sign counts and polynomial evaluation -/

/-- Two equal Hermitian matrices have equal `Diagonalization.build` sign counts. -/
private theorem signCounts_build_eq {n : Nat} {A B : SquareMatrix Canonical n}
    (eq : A = B) (hA : IsHermitian A) (hB : IsHermitian B) :
    (Diagonalization.build A hA).signCounts = (Diagonalization.build B hB).signCounts :=
  signCounts_eq_of_matrix_eq eq hA hB

/-- Conjugating a real Gaussian rational leaves it unchanged. -/
private theorem conj_real (r : Rational) : conj (⟨r, 0⟩ : Canonical) = ⟨r, 0⟩ :=
  Crossings.conj_real r

/-- Dot-notation variant of `conj_real`. -/
private theorem conj_real_dot (r : Rational) : (⟨r, 0⟩ : Canonical).conj = ⟨r, 0⟩ := conj_real r

/-- Conjugating a negated Gaussian rational commutes with negation. -/
private theorem conj_neg_canonical (z : Canonical) : conj (-z) = -(conj z) := by
  apply Gaussian.Basic.ext
  · rfl
  · change -(-z.im) = -(-z.im); rfl

/-- Dot-notation variant of `conj_neg_canonical`. -/
private theorem conj_neg_dot (z : Canonical) : (-z).conj = -(z.conj) := conj_neg_canonical z

/-- Conjugating a difference of Gaussian rationals distributes over subtraction. -/
private theorem conj_sub_canonical (x y : Canonical) : (x - y).conj = x.conj - y.conj := by
  apply Gaussian.Basic.ext
  · rfl
  · change -(x.im - y.im) = -x.im - -y.im; ring1

/-- Evaluation of a negated dense Gaussian polynomial is the negation of its evaluation. -/
private theorem eval_neg_poly (p : DensePolynomial Canonical) (z : Canonical) :
    (-p).eval z = -(p.eval z) := by
  have hSub := DensePolynomial.eval_sub (0 : DensePolynomial Canonical) p z
  have hZero : (0 : DensePolynomial Canonical).eval z = 0 := rfl
  rw [hZero, zero_sub] at hSub
  have h0m : ((0 : DensePolynomial Canonical) - p).eval z = (-p).eval z := by
    change ((0 : DensePolynomial Canonical) + -p).eval z = (-p).eval z
    rw [DensePolynomial.eval_add]
    change (0 : Canonical) + (-p).eval z = (-p).eval z
    exact zero_add _
  exact h0m.symm.trans hSub

/-- Rational `¬ x < 0 → 0 ≤ x`. -/
private theorem nonneg_of_not_lt_zero {x : Rational} (h : ¬ x < 0) : 0 ≤ x := by
  cases Basic.le_total 0 x with
  | inl hLe => exact hLe
  | inr hLe =>
      by_cases hGe : 0 ≤ x
      · exact hGe
      · exact (h ⟨hLe, hGe⟩).elim

/-- `isHermitian` for entrywise difference `B - A` of two Hermitian matrices. -/
theorem isHermitian_sub {n : Nat} {A B : SquareMatrix Canonical n}
    (hB : IsHermitian B) (hA : IsHermitian A) :
    IsHermitian (SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A)) := by
  intro r c
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
    SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.neg_apply,
    Gaussian.Basic.conj_add, conj_neg_canonical, hB r c, hA r c]

/-- `isHermitian` for `A - λ I` when `A` is Hermitian and `λ` is rational. -/
theorem isHermitian_shiftScalar {n : Nat} {A : SquareMatrix Canonical n}
    (hA : IsHermitian A) (lam : Rational) :
    IsHermitian (SquareMatrix.Arithmetic.add A
      (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨lam, 0⟩))) := by
  apply isHermitian_sub hA
  intro r c
  rw [scaleIdentity_apply, scaleIdentity_apply]
  by_cases h : r = c
  · subst h; rw [ite_eq_left rfl, conj_real]
  · have hSym : c ≠ r := fun eq => h eq.symm
    rw [ite_eq_right h, ite_eq_right hSym, Gaussian.Basic.conj_zero]

/-- `isHermitian` for `P* H P` whenever `H` is Hermitian. -/
theorem isHermitian_congruence {n : Nat} {H : SquareMatrix Canonical n}
    (hH : IsHermitian H) (P : SquareMatrix Canonical n) :
    IsHermitian (mul (mul (adjoint P) H) P) := by
  apply (isHermitian_iff_adjoint _).mpr
  rw [adjoint_mul, adjoint_mul, adjoint_adjoint, (isHermitian_iff_adjoint H).mp hH,
    Multiplication.mul_assoc]

/-! ## 1. Block direct sum of Hermitian paths (`H₁ ⊕ H₂`) -/

/-- Block direct sum of two polynomial matrix pieces sharing the parameter interval of `p1`. -/
@[expose] def directSumPiece {m n : Nat} (p1 : RawPiece m) (p2 : RawPiece n) : RawPiece (m + n) where
  start := p1.start
  stop := p1.stop
  entries := Blocks.block p1.entries
    (Rectangular.ofFn fun _ _ => (0 : DensePolynomial Canonical))
    (Rectangular.ofFn fun _ _ => (0 : DensePolynomial Canonical))
    p2.entries

/-- Evaluating `directSumPiece p1 p2` at any rational `t` gives the block-diagonal scalar matrix
`Blocks.block (p1.eval t) 0 0 (p2.eval t)`. -/
theorem directSumPiece_eval {m n : Nat} (p1 : RawPiece m) (p2 : RawPiece n) (t : Rational) :
    (directSumPiece p1 p2).eval t =
      Blocks.block (p1.eval t)
        (Rectangular.ofFn fun _ _ => (0 : Canonical))
        (Rectangular.ofFn fun _ _ => (0 : Canonical))
        (p2.eval t) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [RawPiece.eval, Evaluation.evalMatrix_apply]
  unfold directSumPiece
  dsimp only
  rcases addCases_split r with ⟨r1, rfl⟩ | ⟨r2, rfl⟩ <;>
    rcases addCases_split c with ⟨c1, rfl⟩ | ⟨c2, rfl⟩
  · rw [Blocks.block_ll, Blocks.block_ll, RawPiece.eval, Evaluation.evalMatrix_apply]
  · rw [Blocks.block_lr, Blocks.block_lr, Rectangular.ofFn_apply, Rectangular.ofFn_apply]; rfl
  · rw [Blocks.block_rl, Blocks.block_rl, Rectangular.ofFn_apply, Rectangular.ofFn_apply]; rfl
  · rw [Blocks.block_rr, Blocks.block_rr, RawPiece.eval, Evaluation.evalMatrix_apply]

/-- Coefficientwise Hermiticity is preserved under block direct sum. -/
theorem directSumPiece_hermitian {m n : Nat} {p1 : RawPiece m} {p2 : RawPiece n}
    (h1 : CoefficientHermitian p1) (h2 : CoefficientHermitian p2) :
    CoefficientHermitian (directSumPiece p1 p2) := by
  intro r c
  unfold directSumPiece
  dsimp only
  rcases addCases_split r with ⟨r1, rfl⟩ | ⟨r2, rfl⟩ <;>
    rcases addCases_split c with ⟨c1, rfl⟩ | ⟨c2, rfl⟩
  · rw [Blocks.block_ll, Blocks.block_ll]; exact h1 r1 c1
  · rw [Blocks.block_lr, Blocks.block_rl, Rectangular.ofFn_apply, Rectangular.ofFn_apply]; decide +kernel
  · rw [Blocks.block_rl, Blocks.block_lr, Rectangular.ofFn_apply, Rectangular.ofFn_apply]; decide +kernel
  · rw [Blocks.block_rr, Blocks.block_rr]; exact h2 r2 c2

set_option genInjectivity false in
/-- Witness that two piece lists share identical parameter intervals at every piece position. -/
inductive SameMesh {m n : Nat} : List (RawPiece m) → List (RawPiece n) → Type where
  /-- Empty lists share the empty mesh. -/
  | nil : SameMesh [] []
  /-- Head pieces share `start` and `stop`, and tails share the remaining mesh. -/
  | cons {p1 : RawPiece m} {p2 : RawPiece n} {t1 : List (RawPiece m)} {t2 : List (RawPiece n)}
      (start_eq : p1.start = p2.start) (stop_eq : p1.stop = p2.stop)
      (tail : SameMesh t1 t2) : SameMesh (p1 :: t1) (p2 :: t2)

constructive_injectivity SameMesh

/-- Pairwise block direct sum of two piece lists of equal length. -/
@[expose] def zipDirectSum {m n : Nat} : List (RawPiece m) → List (RawPiece n) → List (RawPiece (m + n))
  | p1 :: t1, p2 :: t2 => directSumPiece p1 p2 :: zipDirectSum t1 t2
  | _, _ => []

/-- Block direct sum of two checked Hermitian chains sharing the same parameter mesh. -/
@[expose] def directSumChain {m n : Nat} :
    {ps1 : List (RawPiece m)} → {ps2 : List (RawPiece n)} →
    Chain ps1 → Chain ps2 → SameMesh ps1 ps2 → Chain (zipDirectSum ps1 ps2)
  | [p1], [p2], .single ord1 h1, .single _ h2, .cons _ _ .nil =>
      .single ord1 (directSumPiece_hermitian h1 h2)
  | [_], _ :: _ :: _, .single _ _, .cons _ _ _ _ _, .cons _ _ hTail => nomatch hTail
  | _ :: _ :: _, [_], .cons _ _ _ _ _, .single _ _, .cons _ _ hTail => nomatch hTail
  | p1 :: nxt1 :: t1, p2 :: nxt2 :: t2,
      .cons ord1 h1 b1 e1 rest1, .cons _ h2 _ e2 rest2,
      .cons _ stopEq (.cons nxtStartEq nxtStopEq tailMesh) =>
      .cons ord1 (directSumPiece_hermitian h1 h2) b1
        (fun r c => by
          have hEval1 := directSumPiece_eval p1 p2 p1.stop
          have hEval2 := directSumPiece_eval nxt1 nxt2 nxt1.start
          change ((directSumPiece p1 p2).eval p1.stop) r c = ((directSumPiece nxt1 nxt2).eval nxt1.start) r c
          rw [hEval1, hEval2]
          rcases addCases_split r with ⟨r1, rfl⟩ | ⟨r2, rfl⟩ <;>
            rcases addCases_split c with ⟨c1, rfl⟩ | ⟨c2, rfl⟩
          · rw [Blocks.block_ll, Blocks.block_ll]; exact e1 r1 c1
          · rw [Blocks.block_lr, Blocks.block_lr]
          · rw [Blocks.block_rl, Blocks.block_rl]
          · rw [Blocks.block_rr, Blocks.block_rr, stopEq, nxtStartEq]; exact e2 r2 c2)
        (directSumChain rest1 rest2 (.cons nxtStartEq nxtStopEq tailMesh))

/-- The last piece of `directSumChain c1 c2 mesh` is `directSumPiece c1.lastPiece c2.lastPiece`. -/
theorem directSumChain_lastPiece {m n : Nat} :
    {ps1 : List (RawPiece m)} → {ps2 : List (RawPiece n)} →
    (c1 : Chain ps1) → (c2 : Chain ps2) → (mesh : SameMesh ps1 ps2) →
    (directSumChain c1 c2 mesh).lastPiece = directSumPiece c1.lastPiece c2.lastPiece
  | [_], [_], .single _ _, .single _ _, .cons _ _ .nil => rfl
  | [_], _ :: _ :: _, .single _ _, .cons _ _ _ _ _, .cons _ _ hTail => nomatch hTail
  | _ :: _ :: _, [_], .cons _ _ _ _ _, .single _ _, .cons _ _ hTail => nomatch hTail
  | _ :: _ :: _, _ :: _ :: _, .cons _ _ _ _ r1, .cons _ _ _ _ r2,
      .cons _ _ (.cons hs hst tm) =>
      directSumChain_lastPiece r1 r2 (.cons hs hst tm)

/-- Helper: negative inertia of a block-diagonal evaluation is the sum of block negative inertias. -/
private theorem directSum_eval_negative {m n : Nat} (p1 : RawPiece m) (p2 : RawPiece n)
    (h1 : CoefficientHermitian p1) (h2 : CoefficientHermitian p2) (t : Rational) :
    (Diagonalization.build ((directSumPiece p1 p2).eval t)
      ((directSumPiece p1 p2).eval_hermitian (directSumPiece_hermitian h1 h2) t)).signCounts.negative =
      (Diagonalization.build (p1.eval t) (p1.eval_hermitian h1 t)).signCounts.negative +
        (Diagonalization.build (p2.eval t) (p2.eval_hermitian h2 t)).signCounts.negative := by
  have hBlock := directSumPiece_eval p1 p2 t
  have hFullHerm : IsHermitian (Blocks.block (p1.eval t)
      (Rectangular.ofFn fun _ _ => (0 : Canonical))
      (Rectangular.ofFn fun _ _ => (0 : Canonical))
      (p2.eval t)) := by
    rw [← hBlock]; exact (directSumPiece p1 p2).eval_hermitian (directSumPiece_hermitian h1 h2) t
  have hEq := signCounts_build_eq hBlock
    ((directSumPiece p1 p2).eval_hermitian (directSumPiece_hermitian h1 h2) t) hFullHerm
  rw [congrArg SignCounts.negative hEq]
  have hSum := Diagonalization.signCounts_blockDiagonal
    (p1.eval_hermitian h1 t) (p2.eval_hermitian h2 t)
    (Diagonalization.build (p1.eval t) (p1.eval_hermitian h1 t))
    (Diagonalization.build (p2.eval t) (p2.eval_hermitian h2 t))
    (Diagonalization.build _ hFullHerm)
  exact congrArg SignCounts.negative hSum

/-- Helper: the stop point of `c1.lastPiece` equals the stop point of `c2.lastPiece` under `SameMesh`. -/
private theorem sameMesh_last_stop {m n : Nat} :
    {ps1 : List (RawPiece m)} → {ps2 : List (RawPiece n)} →
    (c1 : Chain ps1) → (c2 : Chain ps2) → SameMesh ps1 ps2 →
    c1.lastPiece.stop = c2.lastPiece.stop
  | [_], [_], .single _ _, .single _ _, .cons _ stopEq .nil => stopEq
  | [_], _ :: _ :: _, .single _ _, .cons _ _ _ _ _, .cons _ _ hTail => nomatch hTail
  | _ :: _ :: _, [_], .cons _ _ _ _ _, .single _ _, .cons _ _ hTail => nomatch hTail
  | _ :: _ :: _, _ :: _ :: _, .cons _ _ _ _ r1, .cons _ _ _ _ r2,
      .cons _ _ (.cons hs hst tm) =>
      sameMesh_last_stop r1 r2 (.cons hs hst tm)

/-- Helper: inertia difference of `directSumChain c1 c2 mesh` equals the sum of the two inertia differences. -/
private theorem directSum_inertia_diff {m n : Nat}
    {p1 : RawPiece m} {p2 : RawPiece n} {t1 : List (RawPiece m)} {t2 : List (RawPiece n)}
    (c1 : Chain (p1 :: t1)) (c2 : Chain (p2 :: t2))
    (mesh : SameMesh (p1 :: t1) (p2 :: t2)) :
    ((Diagonalization.build ((directSumPiece p1 p2).eval (directSumPiece p1 p2).start)
        ((directSumPiece p1 p2).eval_hermitian (directSumChain c1 c2 mesh).headHermitian
          (directSumPiece p1 p2).start)).signCounts.negative : Int) -
      ((Diagonalization.build ((directSumChain c1 c2 mesh).lastPiece.eval (directSumChain c1 c2 mesh).lastPiece.stop)
        ((directSumChain c1 c2 mesh).lastPiece.eval_hermitian (directSumChain c1 c2 mesh).lastHermitian
          (directSumChain c1 c2 mesh).lastPiece.stop)).signCounts.negative : Int) =
    (((Diagonalization.build (p1.eval p1.start)
        (p1.eval_hermitian c1.headHermitian p1.start)).signCounts.negative : Int) -
      ((Diagonalization.build (c1.lastPiece.eval c1.lastPiece.stop)
        (c1.lastPiece.eval_hermitian c1.lastHermitian c1.lastPiece.stop)).signCounts.negative : Int)) +
    (((Diagonalization.build (p2.eval p2.start)
        (p2.eval_hermitian c2.headHermitian p2.start)).signCounts.negative : Int) -
      ((Diagonalization.build (c2.lastPiece.eval c2.lastPiece.stop)
        (c2.lastPiece.eval_hermitian c2.lastHermitian c2.lastPiece.stop)).signCounts.negative : Int)) := by
  cases mesh with
  | cons startEq stopEq tailMesh =>
      have hStart : (Diagonalization.build ((directSumPiece p1 p2).eval (directSumPiece p1 p2).start)
          ((directSumPiece p1 p2).eval_hermitian (directSumChain c1 c2 (.cons startEq stopEq tailMesh)).headHermitian
            (directSumPiece p1 p2).start)).signCounts.negative =
          (Diagonalization.build (p1.eval p1.start) (p1.eval_hermitian c1.headHermitian p1.start)).signCounts.negative +
          (Diagonalization.build (p2.eval p2.start)
            (p2.eval_hermitian c2.headHermitian p2.start)).signCounts.negative := by
        have h1 := directSum_eval_negative p1 p2 c1.headHermitian c2.headHermitian p1.start
        have h2 : (Diagonalization.build (p2.eval p1.start) (p2.eval_hermitian c2.headHermitian p1.start)).signCounts =
            (Diagonalization.build (p2.eval p2.start) (p2.eval_hermitian c2.headHermitian p2.start)).signCounts :=
          signCounts_build_eq (congrArg p2.eval startEq) _ _
        have h3 := signCounts_build_eq (A := (directSumPiece p1 p2).eval (directSumPiece p1 p2).start)
          (B := (directSumPiece p1 p2).eval p1.start) rfl
          ((directSumPiece p1 p2).eval_hermitian
            (directSumChain c1 c2 (.cons startEq stopEq tailMesh)).headHermitian _)
          ((directSumPiece p1 p2).eval_hermitian (directSumPiece_hermitian c1.headHermitian c2.headHermitian) _)
        rw [congrArg SignCounts.negative h3, h1, congrArg SignCounts.negative h2]
      have hLastEq := directSumChain_lastPiece c1 c2 (.cons startEq stopEq tailMesh)
      have hLastStop := sameMesh_last_stop c1 c2 (.cons startEq stopEq tailMesh)
      have hEndMat : (directSumChain c1 c2 (.cons startEq stopEq tailMesh)).lastPiece.eval
          (directSumChain c1 c2 (.cons startEq stopEq tailMesh)).lastPiece.stop =
          (directSumPiece c1.lastPiece c2.lastPiece).eval c1.lastPiece.stop := by
        rw [hLastEq]; rfl
      have hEnd : (Diagonalization.build ((directSumChain c1 c2 (.cons startEq stopEq tailMesh)).lastPiece.eval
            (directSumChain c1 c2 (.cons startEq stopEq tailMesh)).lastPiece.stop)
          ((directSumChain c1 c2 (.cons startEq stopEq tailMesh)).lastPiece.eval_hermitian
            (directSumChain c1 c2 (.cons startEq stopEq tailMesh)).lastHermitian
            (directSumChain c1 c2 (.cons startEq stopEq tailMesh)).lastPiece.stop)).signCounts.negative =
          (Diagonalization.build (c1.lastPiece.eval c1.lastPiece.stop)
            (c1.lastPiece.eval_hermitian c1.lastHermitian c1.lastPiece.stop)).signCounts.negative +
          (Diagonalization.build (c2.lastPiece.eval c2.lastPiece.stop)
            (c2.lastPiece.eval_hermitian c2.lastHermitian c2.lastPiece.stop)).signCounts.negative := by
        have h1 := directSum_eval_negative c1.lastPiece c2.lastPiece c1.lastHermitian c2.lastHermitian c1.lastPiece.stop
        have h2 : (Diagonalization.build (c2.lastPiece.eval c1.lastPiece.stop)
              (c2.lastPiece.eval_hermitian c2.lastHermitian c1.lastPiece.stop)).signCounts =
            (Diagonalization.build (c2.lastPiece.eval c2.lastPiece.stop)
              (c2.lastPiece.eval_hermitian c2.lastHermitian c2.lastPiece.stop)).signCounts :=
          signCounts_build_eq (congrArg c2.lastPiece.eval hLastStop) _ _
        have h3 := signCounts_build_eq hEndMat
          ((directSumChain c1 c2 (.cons startEq stopEq tailMesh)).lastPiece.eval_hermitian
            (directSumChain c1 c2 (.cons startEq stopEq tailMesh)).lastHermitian _)
          ((directSumPiece c1.lastPiece c2.lastPiece).eval_hermitian
            (directSumPiece_hermitian c1.lastHermitian c2.lastHermitian) _)
        rw [congrArg SignCounts.negative h3, h1, congrArg SignCounts.negative h2]
      rw [hStart, hEnd]
      omega0

/-- Direct-sum additivity of signed spectral flow:
`signedFlow (H₁ ⊕ H₂) = signedFlow H₁ + signedFlow H₂`. -/
theorem signedFlow_directSum {m n : Nat}
    {p1 : RawPiece m} {p2 : RawPiece n} {t1 : List (RawPiece m)} {t2 : List (RawPiece n)}
    {c1 : Chain (p1 :: t1)} {c2 : Chain (p2 :: t2)}
    (mesh : SameMesh (p1 :: t1) (p2 :: t2))
    (inv1 : PathInventory c1) (inv2 : PathInventory c2)
    (invSum : PathInventory (directSumChain c1 c2 mesh)) :
    invSum.signedFlow = inv1.signedFlow + inv2.signedFlow := by
  rw [invSum.signedFlow_eq_inertia_diff, inv1.signedFlow_eq_inertia_diff, inv2.signedFlow_eq_inertia_diff]
  exact directSum_inertia_diff c1 c2 mesh

/-- Direct-sum additivity of independent rectangular suspension winding (action-gap formulation). -/
theorem suspensionWinding_directSum {m n : Nat}
    {p1 : RawPiece m} {p2 : RawPiece n} {t1 : List (RawPiece m)} {t2 : List (RawPiece n)}
    (c1 : Chain (p1 :: t1)) (c2 : Chain (p2 :: t2))
    (mesh : SameMesh (p1 :: t1) (p2 :: t2))
    (gA1 gB1 gA2 gB2 gAS gBS : Rational)
    (gA1Pos : 0 < gA1) (gB1Pos : 0 < gB1) (gA2Pos : 0 < gA2) (gB2Pos : 0 < gB2)
    (gASPos : 0 < gAS) (gBSPos : 0 < gBS)
    (gapA1 : ∀ v, gA1 * Gaussian.Norm.vector v ≤ Gaussian.Norm.vector (matrixVector (p1.eval p1.start) v))
    (gapB1 : ∀ v, gB1 * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (matrixVector (c1.lastPiece.eval c1.lastPiece.stop) v))
    (gapA2 : ∀ v, gA2 * Gaussian.Norm.vector v ≤ Gaussian.Norm.vector (matrixVector (p2.eval p2.start) v))
    (gapB2 : ∀ v, gB2 * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (matrixVector (c2.lastPiece.eval c2.lastPiece.stop) v))
    (gapAS : ∀ v, gAS * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (matrixVector ((directSumPiece p1 p2).eval (directSumPiece p1 p2).start) v))
    (gapBS : ∀ v, gBS * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (matrixVector ((directSumChain c1 c2 mesh).lastPiece.eval
        (directSumChain c1 c2 mesh).lastPiece.stop) v))
    (ε1 ε2 εS : Rational) (ε1Pos : 0 < ε1) (ε2Pos : 0 < ε2) (εSPos : 0 < εS) :
    suspensionWinding (directSumChain c1 c2 mesh) gAS gBS gASPos gBSPos gapAS gapBS εS εSPos =
      suspensionWinding c1 gA1 gB1 gA1Pos gB1Pos gapA1 gapB1 ε1 ε1Pos +
        suspensionWinding c2 gA2 gB2 gA2Pos gB2Pos gapA2 gapB2 ε2 ε2Pos := by
  have hS := suspensionWinding_eq_inertia_diff (piece := directSumPiece p1 p2) (tail := zipDirectSum t1 t2)
    (directSumChain c1 c2 mesh) gAS gBS gASPos gBSPos gapAS gapBS εS εSPos
  have h1 := suspensionWinding_eq_inertia_diff c1 gA1 gB1 gA1Pos gB1Pos gapA1 gapB1 ε1 ε1Pos
  have h2 := suspensionWinding_eq_inertia_diff c2 gA2 gB2 gA2Pos gB2Pos gapA2 gapB2 ε2 ε2Pos
  exact hS.trans ((directSum_inertia_diff c1 c2 mesh).trans (by rw [← h1, ← h2]))

/-- Direct-sum additivity of `suspensionWindingOfClear`. -/
theorem suspensionWindingOfClear_directSum {m n : Nat}
    {p1 : RawPiece m} {p2 : RawPiece n} {t1 : List (RawPiece m)} {t2 : List (RawPiece n)}
    (c1 : Chain (p1 :: t1)) (c2 : Chain (p2 :: t2))
    (mesh : SameMesh (p1 :: t1) (p2 :: t2))
    (s1 : EndpointClear (Diagonalization.build (p1.eval p1.start) (p1.eval_hermitian c1.headHermitian p1.start)))
    (e1 : EndpointClear (Diagonalization.build (c1.lastPiece.eval c1.lastPiece.stop)
      (c1.lastPiece.eval_hermitian c1.lastHermitian c1.lastPiece.stop)))
    (s2 : EndpointClear (Diagonalization.build (p2.eval p2.start) (p2.eval_hermitian c2.headHermitian p2.start)))
    (e2 : EndpointClear (Diagonalization.build (c2.lastPiece.eval c2.lastPiece.stop)
      (c2.lastPiece.eval_hermitian c2.lastHermitian c2.lastPiece.stop)))
    (sS : EndpointClear (Diagonalization.build ((directSumPiece p1 p2).eval (directSumPiece p1 p2).start)
      ((directSumPiece p1 p2).eval_hermitian (directSumChain c1 c2 mesh).headHermitian
        (directSumPiece p1 p2).start)))
    (eS : EndpointClear (Diagonalization.build ((directSumChain c1 c2 mesh).lastPiece.eval
        (directSumChain c1 c2 mesh).lastPiece.stop)
      ((directSumChain c1 c2 mesh).lastPiece.eval_hermitian (directSumChain c1 c2 mesh).lastHermitian
        (directSumChain c1 c2 mesh).lastPiece.stop)))
    (ε1 ε2 εS : Rational) (ε1Pos : 0 < ε1) (ε2Pos : 0 < ε2) (εSPos : 0 < εS) :
    suspensionWindingOfClear (directSumChain c1 c2 mesh) sS eS εS εSPos =
      suspensionWindingOfClear c1 s1 e1 ε1 ε1Pos + suspensionWindingOfClear c2 s2 e2 ε2 ε2Pos := by
  have hSum := suspensionWindingOfClear_eq_inertia_diff (directSumChain c1 c2 mesh) sS eS εS εSPos
  have h1 := suspensionWindingOfClear_eq_inertia_diff c1 s1 e1 ε1 ε1Pos
  have h2 := suspensionWindingOfClear_eq_inertia_diff c2 s2 e2 ε2 ε2Pos
  exact hSum.trans ((directSum_inertia_diff c1 c2 mesh).trans (by rw [← h1, ← h2]))

/-- Direct-sum additivity of the compared rational-circle Laurent boundary index. -/
theorem boundaryIndex_directSum {m n : Nat}
    {p1 : RawPiece m} {p2 : RawPiece n} {t1 : List (RawPiece m)} {t2 : List (RawPiece n)}
    (c1 : Chain (p1 :: t1)) (c2 : Chain (p2 :: t2))
    (mesh : SameMesh (p1 :: t1) (p2 :: t2)) :
    (SuspensionLaurentModel.prepareOfClear (directSumChain c1 c2 mesh)).boundaryIndex =
      (SuspensionLaurentModel.prepareOfClear c1).boundaryIndex +
        (SuspensionLaurentModel.prepareOfClear c2).boundaryIndex := by
  rw [SuspensionLaurentModel.boundaryIndex_eq_neg_signDiff,
    SuspensionLaurentModel.boundaryIndex_eq_neg_signDiff,
    SuspensionLaurentModel.boundaryIndex_eq_neg_signDiff,
    boolNegCount_diagSigns, boolNegCount_diagSigns, boolNegCount_diagSigns,
    boolNegCount_diagSigns, boolNegCount_diagSigns, boolNegCount_diagSigns]
  have h := directSum_inertia_diff c1 c2 mesh
  have h1 : -(((Diagonalization.build ((directSumPiece p1 p2).eval (directSumPiece p1 p2).start)
      ((directSumPiece p1 p2).eval_hermitian (directSumChain c1 c2 mesh).headHermitian
        (directSumPiece p1 p2).start)).signCounts.negative : Int) -
    ((Diagonalization.build ((directSumChain c1 c2 mesh).lastPiece.eval (directSumChain c1 c2 mesh).lastPiece.stop)
      ((directSumChain c1 c2 mesh).lastPiece.eval_hermitian (directSumChain c1 c2 mesh).lastHermitian
        (directSumChain c1 c2 mesh).lastPiece.stop)).signCounts.negative : Int)) =
    -(((Diagonalization.build (p1.eval p1.start)
        (p1.eval_hermitian c1.headHermitian p1.start)).signCounts.negative : Int) -
      ((Diagonalization.build (c1.lastPiece.eval c1.lastPiece.stop)
        (c1.lastPiece.eval_hermitian c1.lastHermitian c1.lastPiece.stop)).signCounts.negative : Int)) +
    -(((Diagonalization.build (p2.eval p2.start)
        (p2.eval_hermitian c2.headHermitian p2.start)).signCounts.negative : Int) -
      ((Diagonalization.build (c2.lastPiece.eval c2.lastPiece.stop)
        (c2.lastPiece.eval_hermitian c2.lastHermitian c2.lastPiece.stop)).signCounts.negative : Int)) := by
    rw [h]; ring1
  exact h1

/-! ## 2. Negation of Hermitian paths (`-H`) -/

/-- Entrywise negation of a polynomial matrix piece. -/
@[expose] def negPiece {n : Nat} (p : RawPiece n) : RawPiece n where
  start := p.start
  stop := p.stop
  entries := matrixOfFn fun r c => -(p.entries r c)

/-- Evaluating `negPiece p` at any rational `t` equals `scale (-1) (p.eval t)`. -/
theorem negPiece_eval {n : Nat} (p : RawPiece n) (t : Rational) :
    (negPiece p).eval t = SquareMatrix.Arithmetic.scale (⟨-1, 0⟩ : Canonical) (p.eval t) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [RawPiece.eval, RawPiece.eval, Evaluation.evalMatrix_apply,
    SquareMatrix.Arithmetic.scale_apply, Evaluation.evalMatrix_apply]
  unfold negPiece
  dsimp only
  rw [matrixOfFn_apply, eval_neg_poly]
  have hM1 : (⟨-1, 0⟩ : Canonical) = -1 := by decide +kernel
  rw [hM1]
  ring1

/-- Coefficientwise Hermiticity is preserved under entrywise negation. -/
theorem negPiece_hermitian {n : Nat} {p : RawPiece n} (h : CoefficientHermitian p) :
    CoefficientHermitian (negPiece p) := by
  intro r c
  apply gaussian_normalized_eq_of_eval_eq
    (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
  intro z
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, Conjugate.eval]
  unfold negPiece
  dsimp only
  rw [matrixOfFn_apply, matrixOfFn_apply, eval_neg_poly, eval_neg_poly, conj_neg_dot]
  have he := congrArg (fun q : DensePolynomial Canonical => q.eval z) (h r c)
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, Conjugate.eval] at he
  exact congrArg Neg.neg he

/-- Entrywise negation of a checked Hermitian chain. -/
@[expose] def negChain {n : Nat} : {ps : List (RawPiece n)} → Chain ps → Chain (ps.map negPiece)
  | [p], .single ord h => .single ord (negPiece_hermitian h)
  | p :: nxt :: tail, .cons ord h b e rest =>
      .cons ord (negPiece_hermitian h) b
        (fun r c => by
          change ((negPiece p).eval p.stop) r c = ((negPiece nxt).eval nxt.start) r c
          rw [negPiece_eval, negPiece_eval, SquareMatrix.Arithmetic.scale_apply,
            SquareMatrix.Arithmetic.scale_apply, e r c])
        (negChain rest)

/-- The last piece of `negChain c` is `negPiece c.lastPiece`. -/
theorem negChain_lastPiece {n : Nat} : {ps : List (RawPiece n)} → (c : Chain ps) →
    (negChain c).lastPiece = negPiece c.lastPiece
  | [_], .single _ _ => rfl
  | _ :: _ :: _, .cons _ _ _ _ rest => negChain_lastPiece rest

/-- Helper: sign counts of `(negPiece p).eval t` swap positive and negative counts of `p.eval t`. -/
private theorem neg_eval_signCounts {n : Nat} (p : RawPiece n) (h : CoefficientHermitian p) (t : Rational) :
    (Diagonalization.build ((negPiece p).eval t) ((negPiece p).eval_hermitian (negPiece_hermitian h) t)).signCounts =
      ⟨(Diagonalization.build (p.eval t) (p.eval_hermitian h t)).signCounts.negative,
       (Diagonalization.build (p.eval t) (p.eval_hermitian h t)).signCounts.positive,
       (Diagonalization.build (p.eval t) (p.eval_hermitian h t)).signCounts.zero⟩ := by
  have hEv := negPiece_eval p t
  have hScHerm := isHermitian_scale_real (p.eval_hermitian h t) (-1)
  have hEq := signCounts_build_eq hEv ((negPiece p).eval_hermitian (negPiece_hermitian h) t) hScHerm
  rw [hEq]
  exact Diagonalization.signCounts_scale_neg (p.eval_hermitian h t) (by decide : (-1 : Rational) < 0)
    (Diagonalization.build (p.eval t) (p.eval_hermitian h t))
    (Diagonalization.build _ hScHerm)

/-- Helper: inertia difference of `negChain c` equals `-(inertia difference of c)` when endpoints have zero nullity. -/
private theorem neg_inertia_diff {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    (c : Chain (p :: tail))
    (zStart : (Diagonalization.build (p.eval p.start) (p.eval_hermitian c.headHermitian p.start)).signCounts.zero = 0)
    (zEnd : (Diagonalization.build (c.lastPiece.eval c.lastPiece.stop)
      (c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop)).signCounts.zero = 0) :
    ((Diagonalization.build ((negPiece p).eval (negPiece p).start)
        ((negPiece p).eval_hermitian (negChain c).headHermitian (negPiece p).start)).signCounts.negative : Int) -
      ((Diagonalization.build ((negChain c).lastPiece.eval (negChain c).lastPiece.stop)
        ((negChain c).lastPiece.eval_hermitian (negChain c).lastHermitian
          (negChain c).lastPiece.stop)).signCounts.negative : Int) =
    -(((Diagonalization.build (p.eval p.start)
        (p.eval_hermitian c.headHermitian p.start)).signCounts.negative : Int) -
      ((Diagonalization.build (c.lastPiece.eval c.lastPiece.stop)
        (c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop)).signCounts.negative : Int)) := by
  have hS1 := signCounts_build_eq (A := (negPiece p).eval (negPiece p).start) (B := (negPiece p).eval p.start) rfl
    ((negPiece p).eval_hermitian (negChain c).headHermitian (negPiece p).start)
    ((negPiece p).eval_hermitian (negPiece_hermitian c.headHermitian) p.start)
  have hS := (congrArg SignCounts.negative hS1).trans
    (congrArg SignCounts.negative (neg_eval_signCounts p c.headHermitian p.start))
  have hLastEq := negChain_lastPiece c
  have hEndMat : (negChain c).lastPiece.eval (negChain c).lastPiece.stop =
      (negPiece c.lastPiece).eval c.lastPiece.stop := by
    rw [hLastEq]; rfl
  have hE1 := signCounts_build_eq hEndMat
    ((negChain c).lastPiece.eval_hermitian (negChain c).lastHermitian (negChain c).lastPiece.stop)
    ((negPiece c.lastPiece).eval_hermitian (negPiece_hermitian c.lastHermitian) c.lastPiece.stop)
  have hE := (congrArg SignCounts.negative hE1).trans
    (congrArg SignCounts.negative (neg_eval_signCounts c.lastPiece c.lastHermitian c.lastPiece.stop))
  have totS := (Diagonalization.build (p.eval p.start) (p.eval_hermitian c.headHermitian p.start)).signCounts_total
  have totE := (Diagonalization.build (c.lastPiece.eval c.lastPiece.stop)
    (c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop)).signCounts_total
  dsimp only at hS hE
  rw [hS, hE]
  omega0

/-- Negation law for signed spectral flow: `signedFlow (-H) = -signedFlow H`. -/
theorem signedFlow_neg_eq_neg {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    {c : Chain (p :: tail)} (inv : PathInventory c) (invNeg : PathInventory (negChain c)) :
    invNeg.signedFlow = -inv.signedFlow := by
  rw [invNeg.signedFlow_eq_inertia_diff, inv.signedFlow_eq_inertia_diff]
  exact neg_inertia_diff c inv.start_zero_eq_zero inv.stop_zero_eq_zero

/-- Embed a rational dense polynomial into Gaussian coefficients. -/
private def liftRatPoly (q : DensePolynomial Rational) : DensePolynomial Canonical :=
  ⟨q.coeffs.map fun c => ⟨c, 0⟩⟩

/-- Helper: Horner fold of lifted rational coefficients evaluates on the real axis as `⟨fold, 0⟩`. -/
private theorem foldl_liftRatPoly (t : Rational) :
    ∀ (cs : List Rational) (acc : Rational),
      (cs.map fun c : Rational => (⟨c, 0⟩ : Canonical)).foldl (fun v c => v * ⟨t, 0⟩ + c) ⟨acc, 0⟩ =
        ⟨cs.foldl (fun v c => v * t + c) acc, 0⟩
  | [], _ => rfl
  | c :: rest, acc => by
      simp only [List.map_cons, List.foldl_cons]
      have hStep : (⟨acc, 0⟩ : Canonical) * ⟨t, 0⟩ + ⟨c, 0⟩ = ⟨acc * t + c, 0⟩ := by
        apply Gaussian.Basic.ext
        · change acc * t - 0 * 0 + c = acc * t + c; ring1
        · change acc * 0 + 0 * t + 0 = 0; ring1
      rw [hStep]
      exact foldl_liftRatPoly t rest (acc * t + c)

/-- Evaluating `liftRatPoly q` at `⟨t, 0⟩` equals `⟨q.eval t, 0⟩`. -/
private theorem eval_liftRatPoly (q : DensePolynomial Rational) (t : Rational) :
    (liftRatPoly q).eval ⟨t, 0⟩ = ⟨q.eval t, 0⟩ :=
  foldl_liftRatPoly t q.coeffs 0

/-- Nonnegativity of `(k : Rational)` for any natural `k`. -/
private theorem natCast_nonneg_rat : ∀ k : Nat, (0 : Rational) ≤ (k : Rational)
  | 0 => Basic.le_refl 0
  | m + 1 => by
      have h := add_le_add_direct (natCast_nonneg_rat m) (by decide : (0 : Rational) ≤ 1)
      rw [add_zero] at h
      exact h.trans_eq (Nat.cast_succ m).symm

/-- Helper: stripping leading zeros commutes with embedding `Rational → Canonical`. -/
private theorem dropWhile_liftRatPoly :
    ∀ (cs : List Rational),
      (cs.map fun c : Rational => (⟨c, 0⟩ : Canonical)).dropWhile (· = 0) =
        (cs.dropWhile (· = 0)).map fun c : Rational => (⟨c, 0⟩ : Canonical)
  | [] => rfl
  | c :: rest => by
      rw [List.map_cons]
      by_cases hc : c = 0
      · subst hc
        have hZ : decide ((⟨(0 : Rational), 0⟩ : Canonical) = 0) = true := rfl
        have hZr : decide ((0 : Rational) = 0) = true := rfl
        rw [Data.List.DropWhile.cons_of_true (fun x : Canonical => decide (x = 0)) _ _ hZ,
          Data.List.DropWhile.cons_of_true (fun x : Rational => decide (x = 0)) _ _ hZr]
        exact dropWhile_liftRatPoly rest
      · have hNe : (⟨c, 0⟩ : Canonical) ≠ 0 := fun h => hc (congrArg Canonical.re h)
        rw [Data.List.DropWhile.cons_of_false (fun x : Canonical => decide (x = 0)) _ _ (decide_eq_false hNe),
          Data.List.DropWhile.cons_of_false (fun x : Rational => decide (x = 0)) _ _ (decide_eq_false hc),
          List.map_cons]

/-- Lifting preserves polynomial nonzeroness. -/
private theorem liftRatPoly_isZero_false {q : DensePolynomial Rational} (hNz : q.isZero = false) :
    (liftRatPoly q).isZero = false := by
  unfold DensePolynomial.isZero DensePolynomial.normalize liftRatPoly
  change ((q.coeffs.map fun c : Rational => (⟨c, 0⟩ : Canonical)).dropWhile (· = 0)).isEmpty = false
  rw [dropWhile_liftRatPoly]
  cases h : q.coeffs.dropWhile (· = 0) with
  | nil =>
      unfold DensePolynomial.isZero DensePolynomial.normalize at hNz
      change (q.coeffs.dropWhile (· = 0)).isEmpty = false at hNz
      rw [h] at hNz
      cases hNz
  | cons _ _ => rfl

/-- Squared displacement of two points in `[l, u]` is at most `(u - l)^2`. -/
private theorem rat_sub_sq_le_width_sq {l u a b : Rational}
    (ha : l ≤ a ∧ a ≤ u) (hb : l ≤ b ∧ b ≤ u) :
    (a - b) ^ 2 ≤ (u - l) ^ 2 := by
  by_cases hPos : 0 ≤ a - b
  · have hLe : a - b ≤ u - l := by
      have hAdd := add_le_add_direct ha.2 (neg_le_neg_direct hb.1)
      exact (show a - b = a + -b by ring1).trans_le (hAdd.trans_eq (by ring1))
    exact pow_le_pow_direct hPos hLe 2
  · have hNegNN : 0 ≤ b - a := by
      have h := neg_lt_neg_direct (lt_of_not_ge_direct hPos)
      rw [neg_zero] at h
      exact h.le.trans_eq (by ring1)
    have hLe : b - a ≤ u - l := by
      have hAdd := add_le_add_direct hb.2 (neg_le_neg_direct ha.1)
      exact (show b - a = b + -a by ring1).trans_le (hAdd.trans_eq (by ring1))
    exact (show (a - b) ^ 2 = (b - a) ^ 2 by ring1).trans_le (pow_le_pow_direct hNegNN hLe 2)

/-- Uniform squared Lipschitz bound for a rational polynomial on `[l, u]`. -/
private theorem ratPoly_lipschitz_bound (q : DensePolynomial Rational) {l u : Rational} (ord : l ≤ u) :
    ∃ L : Rational, 0 < L ∧ ∀ x y, l ≤ x → x ≤ u → l ≤ y → y ≤ u →
      (q.eval x - q.eval y) ^ 2 ≤ L * (x - y) ^ 2 := by
  let box := parameterBox l u ord
  let L := denseLipschitzBound (liftRatPoly q) box
  refine ⟨L, denseLipschitzBound_pos _ _, fun x y hLx hXu hLy hYu => ?_⟩
  have hxBox : box.Contains (⟨x, 0⟩ : Canonical) := ⟨hLx, hXu, Basic.le_refl _, Basic.le_refl _⟩
  have hyBox : box.Contains (⟨y, 0⟩ : Canonical) := ⟨hLy, hYu, Basic.le_refl _, Basic.le_refl _⟩
  have hLip := normSq_eval_sub_eval_le_denseLipschitzBound (liftRatPoly q) hxBox hyBox
  rw [eval_liftRatPoly, eval_liftRatPoly] at hLip
  have hLhs : Gaussian.Norm.Basic.normSq ((⟨q.eval x, 0⟩ : Canonical) - ⟨q.eval y, 0⟩) =
      (q.eval x - q.eval y) ^ 2 := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    change (q.eval x - q.eval y) * (q.eval x - q.eval y) + (0 - 0) * (0 - 0) = (q.eval x - q.eval y) ^ 2
    ring1
  have hRhs : Gaussian.Norm.Basic.normSq ((⟨x, 0⟩ : Canonical) - ⟨y, 0⟩) = (x - y) ^ 2 := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    change (x - y) * (x - y) + (0 - 0) * (0 - 0) = (x - y) ^ 2
    ring1
  rw [hLhs, hRhs] at hLip
  exact hLip.trans_eq (by ring1)

/-- Uniform positive upper bound on `(q.eval t)^2` across `[l, u]`. -/
private theorem ratPoly_uniform_sq_bound (q : DensePolynomial Rational) {l u : Rational} (ord : l ≤ u) :
    ∃ M : Rational, 0 < M ∧ ∀ t, l ≤ t → t ≤ u → (q.eval t) ^ 2 ≤ M := by
  obtain ⟨L, LPos, hLip⟩ := ratPoly_lipschitz_bound q ord
  let M : Rational := 2 * (q.eval l) ^ 2 + 2 * L * (u - l) ^ 2 + 1
  have hNN : 0 ≤ 2 * (q.eval l) ^ 2 + 2 * L * (u - l) ^ 2 :=
    add_nonneg (mul_nonneg_direct (by decide) (sq_nonneg_direct _))
      (mul_nonneg_direct (mul_nonneg_direct (by decide) LPos.le) (sq_nonneg_direct _))
  have MPos : 0 < M := by
    have hSh := add_lt_add_left_direct (by decide : (0 : Rational) < 1) (2 * (q.eval l) ^ 2 + 2 * L * (u - l) ^ 2)
    rw [add_zero] at hSh; exact hNN.trans_lt hSh
  refine ⟨M, MPos, fun t hLt hTu => ?_⟩
  have hSq2 : (q.eval t) ^ 2 ≤ 2 * (q.eval l) ^ 2 + 2 * (q.eval t - q.eval l) ^ 2 := by
    have hDiff : 2 * (q.eval l) ^ 2 + 2 * (q.eval t - q.eval l) ^ 2 - (q.eval t) ^ 2 =
        (q.eval t - 2 * q.eval l) ^ 2 := by ring1
    have hNN' : 0 ≤ 2 * (q.eval l) ^ 2 + 2 * (q.eval t - q.eval l) ^ 2 - (q.eval t) ^ 2 := by
      rw [hDiff]; exact sq_nonneg_direct _
    have hAdd := add_le_add_right_direct hNN' ((q.eval t) ^ 2)
    rw [zero_add] at hAdd
    exact hAdd.trans_eq (by ring1)
  have hD := (hLip t l hLt hTu (Basic.le_refl l) ord).trans
    (mul_le_mul_of_nonneg_left_direct (rat_sub_sq_le_width_sq ⟨hLt, hTu⟩ ⟨Basic.le_refl l, ord⟩) LPos.le)
  have hStep : 2 * (q.eval l) ^ 2 + 2 * (q.eval t - q.eval l) ^ 2 ≤
      2 * (q.eval l) ^ 2 + 2 * L * (u - l) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left_direct hD (by decide : (0 : Rational) ≤ 2)
    exact (add_le_add_direct (Basic.le_refl _) h2).trans_eq (by ring1)
  have hPlus1 : 2 * (q.eval l) ^ 2 + 2 * L * (u - l) ^ 2 ≤ M := by
    have h := add_le_add_direct (Basic.le_refl (2 * (q.eval l) ^ 2 + 2 * L * (u - l) ^ 2))
      (by decide : (0 : Rational) ≤ 1)
    rwa [add_zero] at h
  exact hSq2.trans (hStep.trans hPlus1)

/-- Elementary `2^k ≥ k + 1` in `Rational`. -/
private theorem two_pow_ge_succ_rat : ∀ k : Nat, ((k + 1 : Nat) : Rational) ≤ (2 : Rational) ^ k
  | 0 => Basic.le_refl 1
  | k + 1 => by
      have ih := two_pow_ge_succ_rat k
      have hMul := mul_le_mul_of_nonneg_left_direct ih (by decide : (0 : Rational) ≤ 2)
      have hPow : (2 : Rational) ^ (k + 1) = 2 * (2 : Rational) ^ k := by rw [pow_succ]; ring1
      rw [hPow]
      have hK : (0 : Rational) ≤ (k : Rational) := natCast_nonneg_rat k
      have hStep : ((k + 1 + 1 : Nat) : Rational) ≤ 2 * ((k + 1 : Nat) : Rational) := by
        rw [Nat.cast_succ, Nat.cast_succ]
        have hAdd := add_le_add_direct (Basic.le_refl ((k : Rational) + 1 + 1)) hK
        rw [add_zero] at hAdd
        exact hAdd.trans_eq (by ring1)
      exact hStep.trans hMul

/-- Dyadic sign-change bisection maintaining `q.eval a' * q.eval b' ≤ 0` and halving width each step. -/
private theorem bisect_sign_change (q : DensePolynomial Rational) :
    ∀ (steps : Nat) (a b : Rational), a ≤ b → q.eval a * q.eval b ≤ 0 →
      ∃ a' b', a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ q.eval a' * q.eval b' ≤ 0 ∧
        b' - a' = (b - a) / (2 : Rational) ^ steps
  | 0, a, b, hab, hOpp => ⟨a, b, Basic.le_refl a, hab, Basic.le_refl b, hOpp, by
      rw [pow_zero, Rat.Fraction.Field.div_eq_mul_inv_direct]
      change b - a = (b - a) * 1⁻¹
      have h1 : (1 : Rational)⁻¹ = 1 := by decide
      rw [h1, mul_one]⟩
  | steps + 1, a, b, hab, hOpp => by
      let mid : Rational := (a + b) / 2
      have twoPos : (0 : Rational) < 2 := by decide
      have hAMid : a ≤ mid := by
        apply (le_div_iff_pos twoPos).mpr
        exact (show a * 2 = a + a by ring1).trans_le (add_le_add_direct (Basic.le_refl a) hab)
      have hMidB : mid ≤ b := by
        apply (div_le_iff_pos twoPos).mpr
        exact (add_le_add_right_direct hab b).trans_eq (by ring1)
      have hHalfL : mid - a = (b - a) / 2 := by
        apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
        dsimp only [mid]
        calc ( (a + b) / 2 - a) * 2 = ((a + b) / 2) * 2 - a * 2 := by ring1
          _ = (a + b) - a * 2 := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
          _ = b - a := by ring1
          _ = ((b - a) / 2) * 2 := (Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)).symm
      have hHalfR : b - mid = (b - a) / 2 := by
        apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
        dsimp only [mid]
        calc (b - (a + b) / 2) * 2 = b * 2 - ((a + b) / 2) * 2 := by ring1
          _ = b * 2 - (a + b) := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
          _ = b - a := by ring1
          _ = ((b - a) / 2) * 2 := (Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)).symm
      have hDivStep : ((b - a) / 2) / (2 : Rational) ^ steps = (b - a) / (2 : Rational) ^ (steps + 1) := by
        have hPowNe : (2 : Rational) ^ steps ≠ 0 := (pow_pos_direct twoPos steps).ne.symm
        have hNextNe : (2 : Rational) ^ (steps + 1) ≠ 0 := (pow_pos_direct twoPos (steps + 1)).ne.symm
        apply Rat.Fraction.Field.mul_right_cancel_of_ne hNextNe
        rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ hNextNe, pow_succ]
        calc ((b - a) / 2) / (2 : Rational) ^ steps * ((2 : Rational) ^ steps * 2)
            = (((b - a) / 2) / (2 : Rational) ^ steps * (2 : Rational) ^ steps) * 2 := by ring1
          _ = ((b - a) / 2) * 2 := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ hPowNe]
          _ = b - a := Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)
      by_cases hLeft : q.eval a * q.eval mid ≤ 0
      · obtain ⟨a', b', h1, h2, h3, h4, hW⟩ := bisect_sign_change q steps a mid hAMid hLeft
        exact ⟨a', b', h1, h2, h3.trans hMidB, h4, by rw [hW, hHalfL, hDivStep]⟩
      · have hPosLeft : 0 < q.eval a * q.eval mid := lt_of_not_ge_direct hLeft
        have hRight : q.eval mid * q.eval b ≤ 0 := by
          have hProd : (q.eval a * q.eval mid) * (q.eval mid * q.eval b) ≤ 0 := by
            have hEq : (q.eval a * q.eval mid) * (q.eval mid * q.eval b) =
                (q.eval mid) ^ 2 * (q.eval a * q.eval b) := by ring1
            rw [hEq]
            have h := mul_le_mul_of_nonneg_left_direct hOpp (sq_nonneg_direct (q.eval mid))
            rwa [mul_zero] at h
          have hInv := mul_le_mul_of_nonneg_left_direct hProd
            (inv_pos_direct hPosLeft).le
          rw [mul_zero, ← _root_.mul_assoc,
            Rat.Fraction.Field.inv_mul_cancel _ hPosLeft.ne.symm, one_mul] at hInv
          exact hInv
        obtain ⟨a', b', h1, h2, h3, h4, hW⟩ := bisect_sign_change q steps mid b hMidB hRight
        exact ⟨a', b', hAMid.trans h1, h2, h3, h4, by rw [hW, hHalfR, hDivStep]⟩

/-- Constructive approximate intermediate value theorem: any rational polynomial with `q(l) * q(u) ≤ 0`
attains `(q(t))^2 < ε` at a rational point `t ∈ [l, u]` for every `ε > 0`. -/
private theorem ratPoly_small_of_sign_change (q : DensePolynomial Rational) {l u : Rational} (ord : l ≤ u)
    (hOpp : q.eval l * q.eval u ≤ 0) {ε : Rational} (εPos : 0 < ε) :
    ∃ t, l ≤ t ∧ t ≤ u ∧ (q.eval t) ^ 2 < ε := by
  obtain ⟨L, LPos, hLip⟩ := ratPoly_lipschitz_bound q ord
  let ratio : Rational := L * (u - l) ^ 2 / ε
  have ratioNN : 0 ≤ ratio :=
    div_nonneg_direct (mul_nonneg_direct LPos.le (sq_nonneg_direct _)) εPos.le
  let N : Nat := Rat.Rounding.Floor.ceilNat ratio
  have ratioLt : ratio < ((N + 1 : Nat) : Rational) := by
    have h1 := Rat.Rounding.Floor.le_natCast_ceilNat_of_nonneg ratioNN
    have h2 : (N : Rational) < ((N + 1 : Nat) : Rational) := by
      rw [Nat.cast_succ]
      have h := add_lt_add_left_direct (by decide : (0 : Rational) < 1) (N : Rational)
      rwa [add_zero] at h
    exact h1.trans_lt h2
  have ratioLtPow : ratio < (2 : Rational) ^ N := ratioLt.trans_le (two_pow_ge_succ_rat N)
  have hPowPos : 0 < (2 : Rational) ^ N := pow_pos_direct (by decide : (0 : Rational) < 2) N
  have hPowGeOne : (1 : Rational) ≤ (2 : Rational) ^ N := by
    have h1 : (1 : Rational) ≤ ((N + 1 : Nat) : Rational) := by
      rw [Nat.cast_succ]
      have h := add_le_add_right_direct (natCast_nonneg_rat N) (1 : Rational)
      rwa [zero_add] at h
    exact h1.trans (two_pow_ge_succ_rat N)
  have hPowLeSq : (2 : Rational) ^ N ≤ ((2 : Rational) ^ N) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right_direct hPowGeOne hPowPos.le
    rw [one_mul, ← pow_two] at h; exact h
  have ratioLtSq : ratio < ((2 : Rational) ^ N) ^ 2 := ratioLtPow.trans_le hPowLeSq
  obtain ⟨a', b', hLa, hAb, hBu, hOpp', hW⟩ := bisect_sign_change q N l u ord hOpp
  refine ⟨a', hLa, hAb.trans hBu, ?_⟩
  have hA2LeDiff : (q.eval a') ^ 2 ≤ (q.eval b' - q.eval a') ^ 2 := by
    have hNeg : 0 ≤ -(2 * (q.eval a' * q.eval b')) := by
      have h2 := mul_le_mul_of_nonneg_left_direct hOpp' (by decide : (0 : Rational) ≤ 2)
      rw [mul_zero] at h2
      have hN := neg_le_neg_direct h2
      rwa [neg_zero] at hN
    have hSum : 0 ≤ (q.eval b') ^ 2 + -(2 * (q.eval a' * q.eval b')) :=
      add_nonneg (sq_nonneg_direct _) hNeg
    have hAdd := add_le_add_direct (Basic.le_refl ((q.eval a') ^ 2)) hSum
    rw [add_zero] at hAdd
    exact hAdd.trans_eq (by ring1)
  have hLipStep := hLip b' a' (hLa.trans hAb) hBu hLa (hAb.trans hBu)
  have hSmall : L * (b' - a') ^ 2 < ε := by
    rw [hW]
    have hSqPos : 0 < ((2 : Rational) ^ N) ^ 2 := pow_pos_direct hPowPos 2
    have hMul := mul_lt_mul_of_pos_right_direct ratioLtSq εPos
    have hRatioEq : ratio * ε = L * (u - l) ^ 2 :=
      Rat.Fraction.Field.div_mul_cancel_of_ne _ ε εPos.ne.symm
    rw [hRatioEq] at hMul
    have hDiv := mul_lt_mul_of_pos_right_direct hMul (inv_pos_direct hSqPos)
    have hLhs : L * (u - l) ^ 2 * (((2 : Rational) ^ N) ^ 2)⁻¹ = L * ((u - l) / (2 : Rational) ^ N) ^ 2 := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
      have hInvSq : (((2 : Rational) ^ N) ^ 2)⁻¹ = (((2 : Rational) ^ N)⁻¹) ^ 2 := by
        apply Rat.Fraction.Field.mul_right_cancel_of_ne hSqPos.ne.symm
        rw [Rat.Fraction.Field.inv_mul_cancel _ hSqPos.ne.symm]
        symm
        calc (((2 : Rational) ^ N)⁻¹) ^ 2 * ((2 : Rational) ^ N) ^ 2
            = (((2 : Rational) ^ N)⁻¹ * (2 : Rational) ^ N) *
                (((2 : Rational) ^ N)⁻¹ * (2 : Rational) ^ N) := by ring1
          _ = 1 * 1 := by rw [Rat.Fraction.Field.inv_mul_cancel _ hPowPos.ne.symm]
          _ = 1 := one_mul 1
      rw [hInvSq]; ring1
    have hRhs : ((2 : Rational) ^ N) ^ 2 * ε * (((2 : Rational) ^ N) ^ 2)⁻¹ = ε := by
      calc ((2 : Rational) ^ N) ^ 2 * ε * (((2 : Rational) ^ N) ^ 2)⁻¹
          = ε * (((2 : Rational) ^ N) ^ 2 * (((2 : Rational) ^ N) ^ 2)⁻¹) := by ring1
        _ = ε * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel _ hSqPos.ne.symm]
        _ = ε := mul_one ε
    rwa [hLhs, hRhs] at hDiv
  exact hA2LeDiff.trans_lt (hLipStep.trans_lt hSmall)

/-- For any nonzero rational polynomial `g`, every point `t ∈ [l, u]` (with `l < u`) has a nearby
rational point `t' ∈ [l, u]` within `δ > 0` where `g.eval t' ≠ 0`. -/
private theorem ratPoly_ne_zero_near (g : DensePolynomial Rational) (hNz : g.isZero = false)
    {l u : Rational} (hLt : l < u) {t : Rational} (hIn : l ≤ t ∧ t ≤ u) {δ : Rational} (δPos : 0 < δ) :
    ∃ t', l ≤ t' ∧ t' ≤ u ∧ (t' - t) ^ 2 ≤ δ ^ 2 ∧ g.eval t' ≠ 0 := by
  let a : Rational := max l (t - δ)
  let b : Rational := min u (t + δ)
  have hLa : l ≤ a := Basic.le_max_left l (t - δ)
  have hBu : b ≤ u := Basic.min_le_left u (t + δ)
  have hSubLt : t - δ < t := by
    have h := add_lt_add_left_direct (neg_lt_neg_direct δPos) t
    rw [neg_zero, add_zero] at h
    exact (show t - δ = t + -δ by ring1).trans_lt h
  have hLtAdd : t < t + δ := by
    have h := add_lt_add_left_direct δPos t
    rwa [add_zero] at h
  have hAB : a < b := by
    apply Basic.lt_min
    · exact Basic.max_lt hLt (hSubLt.trans_le hIn.2)
    · exact Basic.max_lt (hIn.1.trans_lt hLtAdd) (hSubLt.trans hLtAdd)
  obtain ⟨⟨t', hAt', hT'b, hGNz⟩, _, _, _⟩ :=
    findClearCut_eq_some_of_nonzero (liftRatPoly g) (liftRatPoly_isZero_false hNz) a b hAB
  refine ⟨t', hLa.trans hAt'.le, hT'b.le.trans hBu, ?_, ?_⟩
  · have hLo : t - δ ≤ t' := (Basic.le_max_right l (t - δ)).trans hAt'.le
    have hHi : t' ≤ t + δ := hT'b.le.trans (Basic.min_le_right u (t + δ))
    by_cases hPos : 0 ≤ t' - t
    · have hLe : t' - t ≤ δ := by
        have h := add_le_add_right_direct hHi (-t)
        exact (show t' - t = t' + -t by ring1).trans_le (h.trans_eq (by ring1))
      exact pow_le_pow_direct hPos hLe 2
    · have hNegNN : 0 ≤ t - t' := by
        have h := neg_lt_neg_direct (lt_of_not_ge_direct hPos)
        rw [neg_zero] at h; exact h.le.trans_eq (by ring1)
      have hLe : t - t' ≤ δ := by
        have h := add_le_add_direct (Basic.le_refl t) (neg_le_neg_direct hLo)
        exact (show t - t' = t + -t' by ring1).trans_le (h.trans_eq (by ring1))
      exact (show (t' - t) ^ 2 = (t - t') ^ 2 by ring1).trans_le (pow_le_pow_direct hNegNN hLe 2)
  · intro hZero
    apply hGNz
    rw [eval_liftRatPoly, hZero]
    rfl

/-- Uniform positive Frobenius-norm upper bound on a polynomial rectangular matrix over `[l, u]`. -/
private theorem polyRect_uniform_norm_bound {r c : Nat} (M : PolyRect r c) {l u : Rational} (ord : l ≤ u) :
    ∃ B : Rational, 0 < B ∧ ∀ t, l ≤ t → t ≤ u →
      sumFin (fun i : Fin r => sumFin (fun j : Fin c =>
        Gaussian.Norm.Basic.normSq ((M i j).eval ⟨t, 0⟩))) ≤ B := by
  let box := parameterBox l u ord
  let entryBound (i : Fin r) (j : Fin c) : Rational :=
    2 * Gaussian.Norm.Basic.normSq ((M i j).eval ⟨l, 0⟩) +
      2 * denseLipschitzBound (M i j) box * (u - l) ^ 2
  let B : Rational := sumFin (fun i : Fin r => sumFin (fun j : Fin c => entryBound i j)) + 1
  have hNN : 0 ≤ sumFin (fun i : Fin r => sumFin (fun j : Fin c => entryBound i j)) := by
    have hZero : (0 : Rational) = sumFin (fun _ : Fin r => sumFin (fun _ : Fin c => (0 : Rational))) := by
      have hIn : ∀ _ : Fin r, sumFin (fun _ : Fin c => (0 : Rational)) = 0 := fun _ => sumFin_zero
      rw [sumFin_congr hIn, sumFin_zero]
    rw [hZero]
    apply sumFin_le; intro i
    apply sumFin_le; intro j
    exact add_nonneg (mul_nonneg_direct (by decide) (Gaussian.Norm.Basic.normSq_nonneg _))
      (mul_nonneg_direct (mul_nonneg_direct (by decide) (denseLipschitzBound_pos _ _).le) (sq_nonneg_direct _))
  have BPos : 0 < B := by
    have hSh := add_lt_add_left_direct (by decide : (0 : Rational) < 1)
      (sumFin fun i : Fin r => sumFin fun j : Fin c => entryBound i j)
    rw [add_zero] at hSh; exact hNN.trans_lt hSh
  refine ⟨B, BPos, fun t hLt hTu => ?_⟩
  have hTBox : box.Contains (⟨t, 0⟩ : Canonical) := ⟨hLt, hTu, Basic.le_refl _, Basic.le_refl _⟩
  have hLBox : box.Contains (⟨l, 0⟩ : Canonical) := ⟨Basic.le_refl l, ord, Basic.le_refl _, Basic.le_refl _⟩
  have hSumLe : sumFin (fun i : Fin r => sumFin (fun j : Fin c =>
      Gaussian.Norm.Basic.normSq ((M i j).eval ⟨t, 0⟩))) ≤
      sumFin (fun i : Fin r => sumFin (fun j : Fin c => entryBound i j)) := by
    apply sumFin_le; intro i
    apply sumFin_le; intro j
    have hTri := Gaussian.Norm.Bounds.normSq_add_le_two ((M i j).eval ⟨l, 0⟩)
      ((M i j).eval ⟨t, 0⟩ - (M i j).eval ⟨l, 0⟩)
    have hSum : (M i j).eval ⟨l, 0⟩ + ((M i j).eval ⟨t, 0⟩ - (M i j).eval ⟨l, 0⟩) = (M i j).eval ⟨t, 0⟩ := by ring1
    rw [hSum] at hTri
    have hLip := normSq_eval_sub_eval_le_denseLipschitzBound (M i j) hTBox hLBox
    have hDist : Gaussian.Norm.Basic.normSq ((⟨t, 0⟩ : Canonical) - ⟨l, 0⟩) ≤ (u - l) ^ 2 := by
      have hEq : Gaussian.Norm.Basic.normSq ((⟨t, 0⟩ : Canonical) - ⟨l, 0⟩) = (t - l) ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        change (t - l) * (t - l) + (0 - 0) * (0 - 0) = (t - l) ^ 2; ring1
      rw [hEq]
      exact rat_sub_sq_le_width_sq ⟨hLt, hTu⟩ ⟨Basic.le_refl l, ord⟩
    have hLip2 := hLip.trans (mul_le_mul_of_nonneg_left_direct hDist (denseLipschitzBound_pos _ _).le)
    have hStep := add_le_add_direct (Basic.le_refl (Gaussian.Norm.Basic.normSq ((M i j).eval ⟨l, 0⟩))) hLip2
    have hMul := mul_le_mul_of_nonneg_left_direct hStep (by decide : (0 : Rational) ≤ 2)
    have hEqB : 2 * (Gaussian.Norm.Basic.normSq ((M i j).eval ⟨l, 0⟩) +
          denseLipschitzBound (M i j) box * (u - l) ^ 2) = entryBound i j := by
      dsimp only [entryBound]
      rw [mul_add, mul_assoc]
    exact hTri.trans (hMul.trans_eq hEqB)
  have hPlus1 : sumFin (fun i : Fin r => sumFin (fun j : Fin c => entryBound i j)) ≤ B := by
    have h := add_le_add_direct (Basic.le_refl (sumFin fun i : Fin r => sumFin fun j : Fin c => entryBound i j))
      (by decide : (0 : Rational) ≤ 1)
    rwa [add_zero] at h
  exact hSumLe.trans hPlus1

/-- For a real polynomial `p`, `(realPart p).eval t = (p.eval ⟨t, 0⟩).re`. -/
private theorem eval_realPart_eq (p : DensePolynomial Canonical) (t : Rational) :
    (realPart p).eval t = (p.eval ⟨t, 0⟩).re :=
  eval_realPart p t

/-- For a real polynomial `p`, `p.eval ⟨t, 0⟩ = ⟨(realPart p).eval t, 0⟩`. -/
private theorem eval_eq_of_isRealPoly {p : DensePolynomial Canonical} (hReal : IsRealPoly p) (t : Rational) :
    p.eval ⟨t, 0⟩ = ⟨(realPart p).eval t, 0⟩ := by
  apply Gaussian.Basic.ext
  · exact (eval_realPart_eq p t).symm
  · exact hReal.eval_im_zero t

/-- Helper: `‖B * y‖² ≤ d * BNorm * ‖y‖²` for a rectangular matrix `B : k × d`. -/
private theorem rect_apply_norm_le {k d : Nat} (B : Rectangular Canonical k d) (y : Data.Vector Canonical d) :
    Gaussian.Norm.vector (Rectangular.apply B y) ≤
      (d : Rational) * (sumFin fun i : Fin k => sumFin fun j : Fin d => Gaussian.Norm.Basic.normSq (B i j)) *
        Gaussian.Norm.vector y := by
  unfold Gaussian.Norm.vector
  have hRow (i : Fin k) :
      Gaussian.Norm.Basic.normSq (Rectangular.apply B y i) ≤
        (d : Rational) * (sumFin fun j : Fin d => Gaussian.Norm.Basic.normSq (B i j)) *
          sumFin (fun j : Fin d => Gaussian.Norm.Basic.normSq (y j)) := by
    rw [Rectangular.apply_at]
    have hTerm (j : Fin d) :
        Gaussian.Norm.Basic.normSq (B i j * y j) ≤
          Gaussian.Norm.Basic.normSq (B i j) * sumFin (fun l : Fin d => Gaussian.Norm.Basic.normSq (y l)) := by
      rw [Gaussian.Norm.Basic.normSq_mul]
      exact mul_le_mul_of_nonneg_left_direct
        (Gaussian.Norm.coordinate_le_vector y j) (Gaussian.Norm.Basic.normSq_nonneg _)
    have hSum := Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin
      (fun j => B i j * y j)
      (fun j => Gaussian.Norm.Basic.normSq (B i j) * sumFin (fun l : Fin d => Gaussian.Norm.Basic.normSq (y l)))
      hTerm
    rw [sumFin_mul_right] at hSum
    exact hSum.trans_eq (by ring1)
  have hTot := sumFin_le hRow
  have hFactor : sumFin (fun i : Fin k =>
        (d : Rational) * (sumFin fun j : Fin d => Gaussian.Norm.Basic.normSq (B i j)) *
          sumFin (fun j : Fin d => Gaussian.Norm.Basic.normSq (y j))) =
      (d : Rational) * (sumFin fun i : Fin k => sumFin fun j : Fin d => Gaussian.Norm.Basic.normSq (B i j)) *
        sumFin (fun j : Fin d => Gaussian.Norm.Basic.normSq (y j)) := by
    rw [sumFin_mul_right, sumFin_mul_left]
  rwa [hFactor] at hTot

/-- Vector norm triangle inequality `‖a + b‖² ≤ 2 * (‖a‖² + ‖b‖²)`. -/
private theorem vector_norm_add_le_two_alg {k : Nat} (a b : Data.Vector Canonical k) :
    Gaussian.Norm.vector (vectorOfFn fun i => a i + b i) ≤
      2 * (Gaussian.Norm.vector a + Gaussian.Norm.vector b) := by
  unfold Gaussian.Norm.vector
  have hRow (i : Fin k) :
      Gaussian.Norm.Basic.normSq ((vectorOfFn fun j => a j + b j) i) ≤
        2 * (Gaussian.Norm.Basic.normSq (a i) + Gaussian.Norm.Basic.normSq (b i)) := by
    rw [vectorOfFn_apply]
    exact Gaussian.Norm.Bounds.normSq_add_le_two (a i) (b i)
  have hSum := sumFin_le hRow
  rw [sumFin_mul_left, sumFin_add] at hSum
  exact hSum

/-- Helper: a matrix with a positive vector action gap has trivial right kernel. -/
private theorem rightKernelTrivial_of_gap {n : Nat} {B : SquareMatrix Canonical n}
    {g : Rational} (gPos : 0 < g)
    (gap : ∀ v, g * Gaussian.Norm.vector v ≤ Gaussian.Norm.vector (matrixVector B v)) :
    ∀ v : Data.Vector Canonical n, (∀ i, matrixVector B v i = 0) → ∀ i, v i = 0 := by
  intro v hZero i
  have hNormZero : Gaussian.Norm.vector (matrixVector B v) = 0 := by
    unfold Gaussian.Norm.vector
    have hEq : sumFin (fun r => Gaussian.Norm.Basic.normSq (matrixVector B v r)) =
        sumFin (fun _ : Fin n => (0 : Rational)) :=
      sumFin_congr fun r => by rw [hZero r, Gaussian.Norm.Basic.normSq_zero]
    rw [hEq, sumFin_zero]
  have hLe0 : g * Gaussian.Norm.vector v ≤ 0 := (gap v).trans_eq hNormZero
  have hInvPos : 0 < g⁻¹ := inv_pos_direct gPos
  have hVLe0 : Gaussian.Norm.vector v ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left_direct hLe0 hInvPos.le
    rw [mul_zero, ← _root_.mul_assoc, Rat.Fraction.Field.inv_mul_cancel _ gPos.ne.symm, one_mul] at h
    exact h
  have hVZero : Gaussian.Norm.vector v = 0 :=
    Basic.le_antisymm _ _ hVLe0 (Gaussian.Norm.vector_nonnegative v)
  have hEntryNonneg : ∀ j : Fin n, 0 ≤ Gaussian.Norm.Basic.normSq (v j) :=
    fun j => Gaussian.Norm.Basic.normSq_nonneg (v j)
  have hEntryLe : Gaussian.Norm.Basic.normSq (v i) ≤ 0 := by
    have hLe := weight_le_sum
      (fun j => Gaussian.Norm.Basic.normSq (v j)) hEntryNonneg i
    exact hLe.trans_eq hVZero
  have hEntryZero : Gaussian.Norm.Basic.normSq (v i) = 0 :=
    Basic.le_antisymm _ _ hEntryLe (hEntryNonneg i)
  exact Gaussian.Norm.Basic.normSq_eq_zero.mp hEntryZero

/-- Any `TransverseModel` admits rational points `t ∈ [lower, upper]` where `δ(t) ≠ 0` and
the reduced Schur ratio `normSq (q(t) / δ(t))` is smaller than any prescribed `ε > 0`. -/
private theorem transverseModel_reduced_ratio_small {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (m : TransverseModel piece hermitian lower upper ordered) {ε : Rational} (εPos : 0 < ε) :
    ∃ t, lower ≤ t ∧ t ≤ upper ∧ m.invData.scalar.eval ⟨t, 0⟩ ≠ 0 ∧
      Gaussian.Norm.Basic.normSq (m.factor.eval ⟨t, 0⟩ * (m.invData.scalar.eval ⟨t, 0⟩)⁻¹) < ε := by
  let qR := realPart m.factor
  let dR := realPart m.invData.scalar
  have hOppQ : qR.eval lower * qR.eval upper < 0 := by
    have hSigns := m.factorSigns
    rw [eval_realPart_eq, eval_realPart_eq]
    cases hRise : m.factorRising with
    | true =>
        rw [hRise, ite_eq_left rfl] at hSigns
        have h := mul_lt_mul_of_pos_right_direct hSigns.1 hSigns.2
        rwa [zero_mul] at h
    | false =>
        rw [hRise, ite_eq_right (by decide : ¬false = true)] at hSigns
        have h := mul_lt_mul_of_pos_left_direct hSigns.1 hSigns.2
        rwa [mul_zero] at h
  have hLtLU : lower < upper := by
    by_cases hEq : lower = upper
    · exfalso
      rw [hEq] at hOppQ
      have hNN : 0 ≤ qR.eval upper * qR.eval upper := by
        have h := sq_nonneg_direct (qR.eval upper); rwa [pow_two] at h
      exact not_lt_of_ge hNN hOppQ
    · exact lt_of_le_of_ne ordered hEq
  have hDRLowerPos : 0 < dR.eval lower := by rw [eval_realPart_eq]; exact m.scalarPosLower
  have hDRUpperPos : 0 < dR.eval upper := by rw [eval_realPart_eq]; exact m.scalarPosUpper
  have hDRNz : dR.isZero = false := by
    cases hZ : dR.isZero with
    | false => rfl
    | true =>
        have h0 := DensePolynomial.eval_eq_zero_of_isZero hZ lower
        rw [h0] at hDRLowerPos
        exact (lt_irrefl 0 hDRLowerPos).elim
  let res := extendedGCD qR dR
  have hGcdNz : res.gcd.isZero = false := res.nonzero (Or.inr hDRNz)
  obtain ⟨gR, gRPos, hGapR⟩ := m.reducedClear.uniformActionGap
  obtain ⟨gD, gDPos, hGapD⟩ := m.complementClear.uniformActionGap
  let permMat := polyPermute m.bijection piece.entries
  obtain ⟨bA, bAPos, hBA⟩ := polyRect_uniform_norm_bound (blockAA permMat) ordered
  obtain ⟨bB, bBPos, hBB⟩ := polyRect_uniform_norm_bound (blockAB permMat) ordered
  obtain ⟨bBA, bBAPos, hBBA⟩ := polyRect_uniform_norm_bound (blockBA permMat) ordered
  obtain ⟨mU, mUPos, hMU⟩ := ratPoly_uniform_sq_bound res.factorLeft ordered
  obtain ⟨mV, mVPos, hMV⟩ := ratPoly_uniform_sq_bound res.factorRight ordered
  let dRat : Rational := (m.complement : Rational)
  let kRat : Rational := (m.multiplicity : Rational)
  have dNN : 0 ≤ dRat := natCast_nonneg_rat m.complement
  have kNN : 0 ≤ kRat := natCast_nonneg_rat m.multiplicity
  let mS : Rational := 2 * (kRat * bA + dRat * bB * (kRat * bBA / gD))
  have mSNN : 0 ≤ mS := by
    dsimp only [mS]
    exact mul_nonneg_direct (by decide) (add_nonneg (mul_nonneg_direct kNN bAPos.le)
      (mul_nonneg_direct (mul_nonneg_direct dNN bBPos.le)
        (div_nonneg_direct (mul_nonneg_direct kNN bBAPos.le) gDPos.le)))
  -- At every `t ∈ [lower, upper]` with `res.gcd.eval t ≠ 0`, `gR * (res.pFactor t)^2 ≤ mS * (res.qFactor t)^2`.
  have hRatioBound : ∀ t, lower ≤ t → t ≤ upper → res.gcd.eval t ≠ 0 →
      gR * (res.pFactor.eval t) ^ 2 ≤ mS * (res.qFactor.eval t) ^ 2 := by
    intro t hLt hTu hGNz
    let e0 : Data.Vector Canonical m.multiplicity := Vector.Unit.unitVector ⟨0, m.multiplicity_pos⟩
    have hE0Norm : Gaussian.Norm.vector e0 = 1 := by
      unfold Gaussian.Norm.vector e0
      have hEq : sumFin (fun i : Fin m.multiplicity =>
            Gaussian.Norm.Basic.normSq (Vector.Unit.unitVector ⟨0, m.multiplicity_pos⟩ i)) =
          sumFin (fun i : Fin m.multiplicity => if i = ⟨0, m.multiplicity_pos⟩ then (1 : Rational) else 0) := by
        apply sumFin_congr; intro i
        rw [Vector.Unit.unitVector_apply]
        by_cases h : i = ⟨0, m.multiplicity_pos⟩
        · rw [ite_eq_left h, ite_eq_left h, Gaussian.Norm.Basic.normSq_one]
        · rw [ite_eq_right h, ite_eq_right h, Gaussian.Norm.Basic.normSq_zero]
      rw [hEq, sumFin_ite_eq]
    by_cases hQFac0 : res.qFactor.eval t = 0
    · exfalso
      have hD0 : m.invData.scalar.eval ⟨t, 0⟩ = 0 := by
        rw [eval_eq_of_isRealPoly m.scalarReal t, res.qIdentity t, hQFac0, mul_zero]; rfl
      have hM0 : ∀ i j, Evaluation.evalMatrix ⟨t, 0⟩ m.invData.inverse i j = 0 := by
        have hSpec := (m.invProducts.specializations ⟨t, 0⟩).2
        rw [hD0] at hSpec
        have hTrivD := rightKernelTrivial_of_gap gDPos (hGapD t hLt hTu)
        intro i j
        let colVec : Data.Vector Canonical m.complement :=
          vectorOfFn fun r => Evaluation.evalMatrix ⟨t, 0⟩ m.invData.inverse r j
        have hZeroCol : ∀ r, matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ (blockBB permMat)) colVec r = 0 := by
          intro r
          have hEntry := congrArg (fun M : SquareMatrix Canonical m.complement => M r j) hSpec
          rw [Multiplication.mul_apply, scaleIdentity_apply] at hEntry
          have hIte0 : (if r = j then (0 : Canonical) else 0) = 0 := by
            by_cases h : r = j
            · exact ite_eq_left h
            · exact ite_eq_right h
          rw [hIte0] at hEntry
          rw [matrixVector_apply]
          exact (sumFin_congr fun c => by dsimp only [colVec]; rw [vectorOfFn_apply]).trans hEntry
        have hCol0 := hTrivD colVec hZeroCol i
        dsimp only [colVec] at hCol0
        rwa [vectorOfFn_apply] at hCol0
      have hN0 : ∀ i j, Evaluation.evalMatrix ⟨t, 0⟩ (polySchurNumerator permMat m.invData) i j = 0 := by
        intro i j
        rw [Evaluation.evalMatrix_apply, polySchurNumerator, SquareMatrix.matrixOfFn_apply,
          DensePolynomial.eval_sub, DensePolynomial.eval_mul, hD0, zero_mul, zero_sub]
        have hProd :
            (polyRectMul (blockAB permMat)
              (polyRectMul m.invData.inverse (blockBA permMat)) i j).eval ⟨t, 0⟩ = 0 := by
          have h1 := congrArg (fun M : Rectangular Canonical m.multiplicity m.multiplicity => M i j)
            (evalRect_polyRectMul ⟨t, 0⟩ (blockAB permMat) (polyRectMul m.invData.inverse (blockBA permMat)))
          rw [evalRect_apply] at h1
          rw [h1, evalRect_polyRectMul, Rectangular.mul_at]
          have hInner : ∀ c : Fin m.complement,
              evalRect ⟨t, 0⟩ (blockAB permMat) i c *
                Rectangular.mul (evalRect ⟨t, 0⟩ m.invData.inverse) (evalRect ⟨t, 0⟩ (blockBA permMat)) c j = 0 := by
            intro c
            rw [Rectangular.mul_at]
            have hZ : sumFin (fun l => evalRect ⟨t, 0⟩ m.invData.inverse c l *
                  evalRect ⟨t, 0⟩ (blockBA permMat) l j) = 0 := by
              have hEq : sumFin (fun l : Fin m.complement => evalRect ⟨t, 0⟩ m.invData.inverse c l *
                    evalRect ⟨t, 0⟩ (blockBA permMat) l j) =
                  sumFin (fun _ : Fin m.complement => (0 : Canonical)) :=
                sumFin_congr fun l => by
                  rw [evalRect_apply, ← Evaluation.evalMatrix_apply, hM0 c l, zero_mul]
              rw [hEq, sumFin_zero]
            rw [hZ, mul_zero]
          rw [sumFin_congr hInner, sumFin_zero]
        rw [hProd, neg_zero]
      have hRZero : (∀ i, matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ m.reduced) e0 i = 0) → False := by
        intro hAll
        have hTrivR := rightKernelTrivial_of_gap gRPos (hGapR t hLt hTu)
        have h0 := hTrivR e0 hAll ⟨0, m.multiplicity_pos⟩
        dsimp only [e0] at h0
        rw [Vector.Unit.unitVector_apply, ite_eq_left rfl] at h0
        exact (by decide : (1 : Canonical) ≠ 0) h0
      have hQ0 : m.factor.eval ⟨t, 0⟩ = 0 := by
        by_cases hQNe : m.factor.eval ⟨t, 0⟩ = 0
        · exact hQNe
        · exfalso
          apply hRZero
          intro i
          rw [matrixVector_apply]
          have hEq : sumFin (fun j => Evaluation.evalMatrix ⟨t, 0⟩ m.reduced i j * e0 j) = 0 := by
            have hZeroTerm (j : Fin m.multiplicity) : Evaluation.evalMatrix ⟨t, 0⟩ m.reduced i j = 0 := by
              have hDiv := congrArg (fun M : SquareMatrix Canonical m.multiplicity => M i j)
                (m.exactDiv.eval_eq ⟨t, 0⟩)
              rw [hN0 i j, SquareMatrix.Arithmetic.scale_apply] at hDiv
              exact ExplicitField.eq_zero_of_mul_eq_zero_left hQNe hDiv.symm
            rw [sumFin_congr fun j => by rw [hZeroTerm j, zero_mul], sumFin_zero]
          exact hEq
      have hPFac0 : res.pFactor.eval t = 0 := by
        have hRe0 : qR.eval t = 0 := by rw [eval_realPart_eq, hQ0]; rfl
        rw [res.pIdentity t] at hRe0
        exact ExplicitField.eq_zero_of_mul_eq_zero_left hGNz hRe0
      have hBez := res.factorIdentity t
      rw [hPFac0, hQFac0, mul_zero, mul_zero, add_zero] at hBez
      exact (by decide : (1 : Rational) ≠ 0) hBez
    · have hDNe : m.invData.scalar.eval ⟨t, 0⟩ ≠ 0 := by
        intro hD0
        have hRe0 : dR.eval t = 0 := by rw [eval_realPart_eq, hD0]; rfl
        rw [res.qIdentity t] at hRe0
        exact hQFac0 (ExplicitField.eq_zero_of_mul_eq_zero_left hGNz hRe0)
      have hSchur := eval_polySchurNumerator permMat m.invData m.invProducts ⟨t, 0⟩ hDNe
      have hDiv := m.exactDiv.eval_eq ⟨t, 0⟩
      let spec := m.invProducts.specializations ⟨t, 0⟩
      let scaledInv : ScaledInverse (Evaluation.evalMatrix ⟨t, 0⟩ (blockBB permMat)) :=
        ⟨m.invData.scalar.eval ⟨t, 0⟩, Evaluation.evalMatrix ⟨t, 0⟩ m.invData.inverse, spec.1, spec.2⟩
      let unitInv := scaledInv.normalize hDNe
      let S : SquareMatrix Canonical m.multiplicity := Rectangular.ofFn fun i j =>
        Evaluation.evalMatrix ⟨t, 0⟩ (blockAA permMat) i j -
          Rectangular.mul (evalRect ⟨t, 0⟩ (blockAB permMat))
            (Rectangular.mul unitInv.inverse (evalRect ⟨t, 0⟩ (blockBA permMat))) i j
      have hEqMat : SquareMatrix.Arithmetic.scale (m.factor.eval ⟨t, 0⟩) (Evaluation.evalMatrix ⟨t, 0⟩ m.reduced) =
          SquareMatrix.Arithmetic.scale (m.invData.scalar.eval ⟨t, 0⟩) S := hDiv.symm.trans hSchur
      have hCancelMat : SquareMatrix.Arithmetic.scale (⟨res.pFactor.eval t, 0⟩ : Canonical)
            (Evaluation.evalMatrix ⟨t, 0⟩ m.reduced) =
          SquareMatrix.Arithmetic.scale (⟨res.qFactor.eval t, 0⟩ : Canonical) S := by
        apply SquareMatrix.matrix_ext; intro i j
        have hEntry := congrArg (fun M : SquareMatrix Canonical m.multiplicity => M i j) hEqMat
        rw [SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply,
          eval_eq_of_isRealPoly m.factorReal t, eval_eq_of_isRealPoly m.scalarReal t,
          res.pIdentity t, res.qIdentity t] at hEntry
        have hGCanNe : (⟨res.gcd.eval t, 0⟩ : Canonical) ≠ 0 := fun h => hGNz (congrArg Canonical.re h)
        have hMulL : (⟨res.gcd.eval t * res.pFactor.eval t, 0⟩ : Canonical) =
            (⟨res.gcd.eval t, 0⟩ : Canonical) * ⟨res.pFactor.eval t, 0⟩ := by
          apply Gaussian.Basic.ext
          · change res.gcd.eval t * res.pFactor.eval t = res.gcd.eval t * res.pFactor.eval t - 0 * 0; ring1
          · change (0 : Rational) = res.gcd.eval t * 0 + 0 * res.pFactor.eval t; ring1
        have hMulR : (⟨res.gcd.eval t * res.qFactor.eval t, 0⟩ : Canonical) =
            (⟨res.gcd.eval t, 0⟩ : Canonical) * ⟨res.qFactor.eval t, 0⟩ := by
          apply Gaussian.Basic.ext
          · change res.gcd.eval t * res.qFactor.eval t = res.gcd.eval t * res.qFactor.eval t - 0 * 0; ring1
          · change (0 : Rational) = res.gcd.eval t * 0 + 0 * res.qFactor.eval t; ring1
        rw [hMulL, hMulR, mul_assoc, mul_assoc] at hEntry
        have hDiff : (⟨res.gcd.eval t, 0⟩ : Canonical) *
            ((⟨res.pFactor.eval t, 0⟩ : Canonical) * Evaluation.evalMatrix ⟨t, 0⟩ m.reduced i j -
             (⟨res.qFactor.eval t, 0⟩ : Canonical) * S i j) = 0 := by
          rw [mul_sub, hEntry, sub_self]
        have hZero := ExplicitField.eq_zero_of_mul_eq_zero_left hGCanNe hDiff
        rw [SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply]
        calc (⟨res.pFactor.eval t, 0⟩ : Canonical) * Evaluation.evalMatrix ⟨t, 0⟩ m.reduced i j
            = ((⟨res.pFactor.eval t, 0⟩ : Canonical) * Evaluation.evalMatrix ⟨t, 0⟩ m.reduced i j -
                (⟨res.qFactor.eval t, 0⟩ : Canonical) * S i j) +
                (⟨res.qFactor.eval t, 0⟩ : Canonical) * S i j := by ring1
          _ = 0 + (⟨res.qFactor.eval t, 0⟩ : Canonical) * S i j := by rw [hZero]
          _ = (⟨res.qFactor.eval t, 0⟩ : Canonical) * S i j := zero_add _
      have hVecEq : Gaussian.Norm.vector (matrixVector (SquareMatrix.Arithmetic.scale
            (⟨res.pFactor.eval t, 0⟩ : Canonical) (Evaluation.evalMatrix ⟨t, 0⟩ m.reduced)) e0) =
          Gaussian.Norm.vector (matrixVector (SquareMatrix.Arithmetic.scale
            (⟨res.qFactor.eval t, 0⟩ : Canonical) S) e0) :=
        congrArg (fun M => Gaussian.Norm.vector (matrixVector M e0)) hCancelMat
      have hScaleVec : ∀ (c : Rational) (M : SquareMatrix Canonical m.multiplicity),
          Gaussian.Norm.vector (matrixVector (SquareMatrix.Arithmetic.scale (⟨c, 0⟩ : Canonical) M) e0) =
            c ^ 2 * Gaussian.Norm.vector (matrixVector M e0) := by
        intro c M
        unfold Gaussian.Norm.vector
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro i
        rw [matrixVector_apply, matrixVector_apply]
        have hPull : sumFin (fun j => SquareMatrix.Arithmetic.scale (⟨c, 0⟩ : Canonical) M i j * e0 j) =
            (⟨c, 0⟩ : Canonical) * sumFin (fun j => M i j * e0 j) := by
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro j
          rw [SquareMatrix.Arithmetic.scale_apply, mul_assoc]
        rw [hPull, Gaussian.Norm.Basic.normSq_mul]
        have hCNorm : Gaussian.Norm.Basic.normSq (⟨c, 0⟩ : Canonical) = c ^ 2 := by
          rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change c * c + 0 * 0 = c ^ 2; ring1
        rw [hCNorm]
      rw [hScaleVec, hScaleVec] at hVecEq
      have hLhsGe : gR * (res.pFactor.eval t) ^ 2 ≤
          (res.pFactor.eval t) ^ 2 *
            Gaussian.Norm.vector (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ m.reduced) e0) := by
        have h := hGapR t hLt hTu e0
        rw [hE0Norm, mul_one] at h
        exact (mul_le_mul_of_nonneg_left_direct h (sq_nonneg_direct _)).trans_eq' (by ring1)
      -- Bound `‖S e0‖² ≤ mS`
      have hSLe : Gaussian.Norm.vector (matrixVector S e0) ≤ mS := by
        let vA : Data.Vector Canonical m.multiplicity :=
          Rectangular.apply (Evaluation.evalMatrix ⟨t, 0⟩ (blockAA permMat)) e0
        let vBA : Data.Vector Canonical m.complement :=
          Rectangular.apply (evalRect ⟨t, 0⟩ (blockBA permMat)) e0
        let vInv : Data.Vector Canonical m.complement := matrixVector unitInv.inverse vBA
        let vB : Data.Vector Canonical m.multiplicity :=
          Rectangular.apply (evalRect ⟨t, 0⟩ (blockAB permMat)) vInv
        have hSplitS : matrixVector S e0 = vectorOfFn fun i => vA i + -(vB i) := by
          apply vector_ext; intro i
          rw [vectorOfFn_apply, matrixVector_apply]
          dsimp only [S, vA, vB, vInv, vBA]
          have hSub : sumFin (fun j => Rectangular.ofFn (fun i' j' =>
                Evaluation.evalMatrix ⟨t, 0⟩ (blockAA permMat) i' j' -
                  Rectangular.mul (evalRect ⟨t, 0⟩ (blockAB permMat))
                    (Rectangular.mul unitInv.inverse (evalRect ⟨t, 0⟩ (blockBA permMat))) i' j') i j * e0 j) =
              sumFin (fun j => Evaluation.evalMatrix ⟨t, 0⟩ (blockAA permMat) i j * e0 j) -
              sumFin (fun j => Rectangular.mul (evalRect ⟨t, 0⟩ (blockAB permMat))
                (Rectangular.mul unitInv.inverse (evalRect ⟨t, 0⟩ (blockBA permMat))) i j * e0 j) := by
            rw [← sumFin_sub]
            apply sumFin_congr; intro j
            rw [Rectangular.ofFn_apply]; ring1
          rw [hSub]
          have hTerm1 : sumFin (fun j => Evaluation.evalMatrix ⟨t, 0⟩ (blockAA permMat) i j * e0 j) =
              Rectangular.apply (Evaluation.evalMatrix ⟨t, 0⟩ (blockAA permMat)) e0 i := by
            rw [Rectangular.apply_at]
          have hTerm2 : sumFin (fun j => Rectangular.mul (evalRect ⟨t, 0⟩ (blockAB permMat))
                (Rectangular.mul unitInv.inverse (evalRect ⟨t, 0⟩ (blockBA permMat))) i j * e0 j) =
              Rectangular.apply (evalRect ⟨t, 0⟩ (blockAB permMat))
                (matrixVector unitInv.inverse (Rectangular.apply (evalRect ⟨t, 0⟩ (blockBA permMat)) e0)) i := by
            rw [← Rectangular.apply_at, Rectangular.apply_mul, Rectangular.apply_mul]
            rfl
          rw [hTerm1, hTerm2]; ring1
        have hNegNorm : Gaussian.Norm.vector (vectorOfFn fun i => -(vB i)) = Gaussian.Norm.vector vB := by
          unfold Gaussian.Norm.vector; apply sumFin_congr; intro i
          rw [vectorOfFn_apply, Gaussian.Norm.Basic.normSq_neg]
        have hTri := vector_norm_add_le_two_alg vA (vectorOfFn fun i => -(vB i))
        have hVecEq' : matrixVector S e0 = vectorOfFn fun i => vA i + (vectorOfFn fun j => -(vB j)) i := by
          rw [hSplitS]; apply vector_ext; intro i; rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
        rw [hVecEq', hNegNorm] at *
        have hVALe : Gaussian.Norm.vector vA ≤ kRat * bA := by
          have h1 := rect_apply_norm_le (Evaluation.evalMatrix ⟨t, 0⟩ (blockAA permMat)) e0
          rw [hE0Norm, mul_one] at h1
          have hEq : sumFin (fun i => sumFin fun j =>
                Gaussian.Norm.Basic.normSq (Evaluation.evalMatrix ⟨t, 0⟩ (blockAA permMat) i j)) =
              sumFin (fun i => sumFin fun j => Gaussian.Norm.Basic.normSq ((blockAA permMat i j).eval ⟨t, 0⟩)) :=
            sumFin_congr fun i => sumFin_congr fun j => by rw [Evaluation.evalMatrix_apply]
          rw [hEq] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left_direct (hBA t hLt hTu) kNN)
        have hVBALe : Gaussian.Norm.vector vBA ≤ kRat * bBA := by
          have h1 := rect_apply_norm_le (evalRect ⟨t, 0⟩ (blockBA permMat)) e0
          rw [hE0Norm, mul_one] at h1
          have hEq : sumFin (fun i => sumFin fun j =>
                Gaussian.Norm.Basic.normSq (evalRect ⟨t, 0⟩ (blockBA permMat) i j)) =
              sumFin (fun i => sumFin fun j => Gaussian.Norm.Basic.normSq ((blockBA permMat i j).eval ⟨t, 0⟩)) :=
            sumFin_congr fun i => sumFin_congr fun j => by rw [evalRect_apply]
          rw [hEq] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left_direct (hBBA t hLt hTu) kNN)
        have hVInvLe : Gaussian.Norm.vector vInv ≤ kRat * bBA / gD := by
          have hDAct : matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ (blockBB permMat)) vInv = vBA := by
            dsimp only [vInv]
            rw [← matrixVector_mul, unitInv.right_identity]
            have hSc : unitInv.scalar = 1 := rfl
            rw [hSc, Multiplication.matrixVector_scaleIdentity]
            apply vector_ext; intro i; rw [vectorOfFn_apply, one_mul]
          have hGap : gD * Gaussian.Norm.vector vInv ≤
              Gaussian.Norm.vector (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ (blockBB permMat)) vInv) :=
            hGapD t hLt hTu vInv
          rw [hDAct] at hGap
          apply (le_div_iff_pos gDPos).mpr
          exact (hGap.trans hVBALe).trans_eq' (by ring1)
        have hVBLe : Gaussian.Norm.vector vB ≤ dRat * bB * (kRat * bBA / gD) := by
          have h1 := rect_apply_norm_le (evalRect ⟨t, 0⟩ (blockAB permMat)) vInv
          have hEq : sumFin (fun i => sumFin fun j =>
                Gaussian.Norm.Basic.normSq (evalRect ⟨t, 0⟩ (blockAB permMat) i j)) =
              sumFin (fun i => sumFin fun j => Gaussian.Norm.Basic.normSq ((blockAB permMat i j).eval ⟨t, 0⟩)) :=
            sumFin_congr fun i => sumFin_congr fun j => by rw [evalRect_apply]
          rw [hEq] at h1
          have h2 := mul_le_mul_of_nonneg_left_direct (hBB t hLt hTu) dNN
          have h3 := mul_le_mul_direct h2 hVInvLe (Gaussian.Norm.vector_nonnegative vInv)
            (mul_nonneg_direct dNN bBPos.le)
          exact h1.trans h3
        exact hTri.trans (mul_le_mul_of_nonneg_left_direct (add_le_add_direct hVALe hVBLe) (by decide))
      exact hLhsGe.trans (hVecEq.trans_le
        ((mul_le_mul_of_nonneg_left_direct hSLe (sq_nonneg_direct _)).trans_eq (by ring1)))
  -- Derive uniform positive lower bound `cD > 0` on `(res.qFactor t)^2` whenever `res.gcd t ≠ 0`, then everywhere.
  let cDen : Rational := 2 * mU * (mS / gR) + 2 * mV
  have cDenPos : 0 < cDen := by
    have h1 : 0 ≤ 2 * mU * (mS / gR) :=
      mul_nonneg_direct (mul_nonneg_direct (by decide) mUPos.le)
        (div_nonneg_direct mSNN gRPos.le)
    have h2 : 0 < 2 * mV := mul_pos_direct (by decide) mVPos
    have hSh := add_lt_add_left_direct h2 (2 * mU * (mS / gR))
    rw [add_zero] at hSh; exact h1.trans_lt hSh
  let cD : Rational := 1 / cDen
  have cDPos : 0 < cD := div_pos_direct (by decide) cDenPos
  have hQFacLowerNz : ∀ t, lower ≤ t → t ≤ upper → res.gcd.eval t ≠ 0 → cD ≤ (res.qFactor.eval t) ^ 2 := by
    intro t hLt hTu hGNz
    have hBez := res.factorIdentity t
    have hOneLe : (1 : Rational) ≤ 2 * (res.factorLeft.eval t * res.pFactor.eval t) ^ 2 +
        2 * (res.factorRight.eval t * res.qFactor.eval t) ^ 2 := by
      have hSq1 : (1 : Rational) = (res.factorLeft.eval t * res.pFactor.eval t +
          res.factorRight.eval t * res.qFactor.eval t) ^ 2 := by rw [← hBez]; decide
      rw [hSq1]
      have hDiff : 2 * (res.factorLeft.eval t * res.pFactor.eval t) ^ 2 +
          2 * (res.factorRight.eval t * res.qFactor.eval t) ^ 2 -
          (res.factorLeft.eval t * res.pFactor.eval t + res.factorRight.eval t * res.qFactor.eval t) ^ 2 =
          (res.factorLeft.eval t * res.pFactor.eval t - res.factorRight.eval t * res.qFactor.eval t) ^ 2 := by ring1
      have hNN' : 0 ≤ 2 * (res.factorLeft.eval t * res.pFactor.eval t) ^ 2 +
          2 * (res.factorRight.eval t * res.qFactor.eval t) ^ 2 -
          (res.factorLeft.eval t * res.pFactor.eval t + res.factorRight.eval t * res.qFactor.eval t) ^ 2 := by
        rw [hDiff]; exact sq_nonneg_direct _
      have hAdd := add_le_add_right_direct hNN'
        ((res.factorLeft.eval t * res.pFactor.eval t + res.factorRight.eval t * res.qFactor.eval t) ^ 2)
      rw [zero_add] at hAdd
      exact hAdd.trans_eq (by ring1)
    have hPLe : (res.pFactor.eval t) ^ 2 ≤ (mS / gR) * (res.qFactor.eval t) ^ 2 := by
      have hR := hRatioBound t hLt hTu hGNz
      have hDiv := mul_le_mul_of_nonneg_right_direct hR (inv_pos_direct gRPos).le
      have hL : gR * (res.pFactor.eval t) ^ 2 * gR⁻¹ = (res.pFactor.eval t) ^ 2 := by
        calc gR * (res.pFactor.eval t) ^ 2 * gR⁻¹ = (res.pFactor.eval t) ^ 2 * (gR * gR⁻¹) := by ring1
          _ = (res.pFactor.eval t) ^ 2 * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel gR gRPos.ne.symm]
          _ = (res.pFactor.eval t) ^ 2 := mul_one _
      have hR' : mS * (res.qFactor.eval t) ^ 2 * gR⁻¹ = (mS / gR) * (res.qFactor.eval t) ^ 2 := by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
      rwa [hL, hR'] at hDiv
    have hTerm1 : 2 * (res.factorLeft.eval t * res.pFactor.eval t) ^ 2 ≤
        2 * mU * (mS / gR) * (res.qFactor.eval t) ^ 2 := by
      have hEq : (res.factorLeft.eval t * res.pFactor.eval t) ^ 2 =
          (res.factorLeft.eval t) ^ 2 * (res.pFactor.eval t) ^ 2 := by ring1
      rw [hEq]
      have h1 := mul_le_mul_direct (hMU t hLt hTu) hPLe (sq_nonneg_direct _) mUPos.le
      exact (mul_le_mul_of_nonneg_left_direct h1 (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1)
    have hTerm2 : 2 * (res.factorRight.eval t * res.qFactor.eval t) ^ 2 ≤
        2 * mV * (res.qFactor.eval t) ^ 2 := by
      have hEq : (res.factorRight.eval t * res.qFactor.eval t) ^ 2 =
          (res.factorRight.eval t) ^ 2 * (res.qFactor.eval t) ^ 2 := by ring1
      rw [hEq]
      have h1 := mul_le_mul_of_nonneg_right_direct (hMV t hLt hTu) (sq_nonneg_direct (res.qFactor.eval t))
      exact (mul_le_mul_of_nonneg_left_direct h1 (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1)
    have hComb : (1 : Rational) ≤ cDen * (res.qFactor.eval t) ^ 2 :=
      hOneLe.trans ((add_le_add_direct hTerm1 hTerm2).trans_eq (by dsimp only [cDen]; ring1))
    apply (div_le_iff_pos cDenPos).mpr
    exact hComb.trans_eq (by ring1)
  obtain ⟨lQ, lQPos, hLipQ⟩ := ratPoly_lipschitz_bound res.qFactor ordered
  have hQFacLowerAll : ∀ t, lower ≤ t → t ≤ upper → cD / 4 ≤ (res.qFactor.eval t) ^ 2 := by
    intro t hLt hTu
    let δ : Rational := min 1 (cD / (4 * lQ))
    have h4LQPos : 0 < 4 * lQ := mul_pos_direct (by decide) lQPos
    have δPos : 0 < δ := Basic.lt_min (by decide) (div_pos_direct cDPos h4LQPos)
    obtain ⟨t', hLt', hT'u, hDist, hGNz⟩ := ratPoly_ne_zero_near res.gcd hGcdNz hLtLU ⟨hLt, hTu⟩ δPos
    have hAtT' := hQFacLowerNz t' hLt' hT'u hGNz
    have hDiffLe : (res.qFactor.eval t' - res.qFactor.eval t) ^ 2 ≤ cD / 4 := by
      have h1 := (hLipQ t' t hLt' hT'u hLt hTu).trans (mul_le_mul_of_nonneg_left_direct hDist lQPos.le)
      have hδSq : δ ^ 2 ≤ cD / (4 * lQ) := by
        have hLe1 : δ ≤ 1 := Basic.min_le_left 1 _
        have hLe2 : δ ≤ cD / (4 * lQ) := Basic.min_le_right 1 _
        have h := mul_le_mul_direct hLe1 hLe2 δPos.le (by decide : (0 : Rational) ≤ 1)
        rwa [one_mul, ← pow_two] at h
      have h2 := mul_le_mul_of_nonneg_left_direct hδSq lQPos.le
      have hEq : lQ * (cD / (4 * lQ)) = cD / 4 := by
        apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (4 : Rational) ≠ 0)
        rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 4 (by decide)]
        calc lQ * (cD / (4 * lQ)) * 4 = (cD / (4 * lQ)) * (4 * lQ) := by ring1
          _ = cD := Rat.Fraction.Field.div_mul_cancel_of_ne _ _ h4LQPos.ne.symm
      exact h1.trans (h2.trans_eq hEq)
    have hTri : (res.qFactor.eval t') ^ 2 ≤ 2 * (res.qFactor.eval t) ^ 2 +
        2 * (res.qFactor.eval t' - res.qFactor.eval t) ^ 2 := by
      have hDiff : 2 * (res.qFactor.eval t) ^ 2 + 2 * (res.qFactor.eval t' - res.qFactor.eval t) ^ 2 -
          (res.qFactor.eval t') ^ 2 = (res.qFactor.eval t' - 2 * res.qFactor.eval t) ^ 2 := by ring1
      have hNN' : 0 ≤ 2 * (res.qFactor.eval t) ^ 2 + 2 * (res.qFactor.eval t' - res.qFactor.eval t) ^ 2 -
          (res.qFactor.eval t') ^ 2 := by rw [hDiff]; exact sq_nonneg_direct _
      have hAdd := add_le_add_right_direct hNN' ((res.qFactor.eval t') ^ 2)
      rw [zero_add] at hAdd; exact hAdd.trans_eq (by ring1)
    have hStep : cD ≤ 2 * (res.qFactor.eval t) ^ 2 + cD / 2 := by
      have h2 := mul_le_mul_of_nonneg_left_direct hDiffLe (by decide : (0 : Rational) ≤ 2)
      have hEq : 2 * (cD / 4) = cD / 2 := by
        apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (4 : Rational) ≠ 0)
        calc 2 * (cD / 4) * 4 = 2 * ((cD / 4) * 4) := by ring1
          _ = 2 * cD := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 4 (by decide)]
          _ = ((cD / 2) * 2) * 2 := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]; ring1
          _ = cD / 2 * 4 := by ring1
      rw [hEq] at h2
      exact hAtT'.trans (hTri.trans (add_le_add_direct (Basic.le_refl _) h2))
    have hHalf : cD / 2 ≤ 2 * (res.qFactor.eval t) ^ 2 := by
      have hSub := sub_le_sub_right_direct hStep (cD / 2)
      have hL : cD - cD / 2 = cD / 2 := by
        apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
        calc (cD - cD / 2) * 2 = cD * 2 - (cD / 2) * 2 := by ring1
          _ = cD * 2 - cD := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
          _ = cD := by ring1
          _ = (cD / 2) * 2 := (Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)).symm
      have hR : 2 * (res.qFactor.eval t) ^ 2 + cD / 2 - cD / 2 = 2 * (res.qFactor.eval t) ^ 2 := by ring1
      rwa [hL, hR] at hSub
    have hFin := mul_le_mul_of_nonneg_left_direct hHalf (by decide : (0 : Rational) ≤ (1 : Rational) / 2)
    have hL : (1 : Rational) / 2 * (cD / 2) = cD / 4 := by
      apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (4 : Rational) ≠ 0)
      calc (1 : Rational) / 2 * (cD / 2) * 4 = (((1 : Rational) / 2) * 2) * ((cD / 2) * 2) := by ring1
        _ = 1 * cD := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide),
            Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
        _ = cD := one_mul cD
        _ = (cD / 4) * 4 := (Rat.Fraction.Field.div_mul_cancel_of_ne _ 4 (by decide)).symm
    have hR : (1 : Rational) / 2 * (2 * (res.qFactor.eval t) ^ 2) = (res.qFactor.eval t) ^ 2 := by
      calc (1 : Rational) / 2 * (2 * (res.qFactor.eval t) ^ 2)
          = (((1 : Rational) / 2) * 2) * (res.qFactor.eval t) ^ 2 := by ring1
        _ = 1 * (res.qFactor.eval t) ^ 2 := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
        _ = (res.qFactor.eval t) ^ 2 := one_mul _
    rwa [hL, hR] at hFin
  -- Therefore `res.qFactor` has the same sign at `lower` and `upper`, so `res.pFactor` changes sign!
  have hQFacSameSign : 0 < res.qFactor.eval lower * res.qFactor.eval upper := by
    by_cases hOppD : res.qFactor.eval lower * res.qFactor.eval upper ≤ 0
    · exfalso
      obtain ⟨t0, hLt0, hT0u, hSmall⟩ := ratPoly_small_of_sign_change res.qFactor ordered hOppD
        (div_pos_direct cDPos (by decide : (0 : Rational) < 4))
      exact not_lt_of_ge (hQFacLowerAll t0 hLt0 hT0u) hSmall
    · exact lt_of_not_ge_direct hOppD
  have hPFacOpp : res.pFactor.eval lower * res.pFactor.eval upper ≤ 0 := by
    have hProdNeg : (res.gcd.eval lower * res.gcd.eval upper) *
        (res.pFactor.eval lower * res.pFactor.eval upper) < 0 := by
      have hEq : (res.gcd.eval lower * res.gcd.eval upper) * (res.pFactor.eval lower * res.pFactor.eval upper) =
          qR.eval lower * qR.eval upper := by
        rw [res.pIdentity lower, res.pIdentity upper]; ring1
      rwa [hEq]
    have hGcdSamePos : 0 < res.gcd.eval lower * res.gcd.eval upper := by
      have hProdPos : 0 < (res.gcd.eval lower * res.gcd.eval upper) *
          (res.qFactor.eval lower * res.qFactor.eval upper) := by
        have hEq : (res.gcd.eval lower * res.gcd.eval upper) * (res.qFactor.eval lower * res.qFactor.eval upper) =
            dR.eval lower * dR.eval upper := by
          rw [res.qIdentity lower, res.qIdentity upper]; ring1
        rw [hEq]
        exact mul_pos_direct hDRLowerPos hDRUpperPos
      have hInv := mul_lt_mul_of_pos_right_direct hProdPos
        (inv_pos_direct hQFacSameSign)
      rw [zero_mul, _root_.mul_assoc, Rat.Fraction.Field.mul_inv_cancel _ hQFacSameSign.ne.symm, mul_one] at hInv
      exact hInv
    have hInv := mul_lt_mul_of_pos_left_direct (inv_pos_direct hGcdSamePos) hProdNeg
    rw [mul_zero, ← _root_.mul_assoc, Rat.Fraction.Field.inv_mul_cancel _ hGcdSamePos.ne.symm, one_mul] at hInv
    exact hInv.le
  -- Bisect `res.pFactor` to make `(res.pFactor t0)^2 < ε * cD / 4`, then nudge to `res.gcd t' ≠ 0`!
  let target : Rational := ε * cD / 4
  have targetPos : 0 < target :=
    div_pos_direct (mul_pos_direct εPos cDPos) (by decide)
  obtain ⟨t0, hLt0, hT0u, hSmall0⟩ := ratPoly_small_of_sign_change res.pFactor ordered hPFacOpp targetPos
  obtain ⟨lP, lPPos, hLipP⟩ := ratPoly_lipschitz_bound res.pFactor ordered
  let δP : Rational := min 1 (target / lP)
  have δPPos : 0 < δP := Basic.lt_min (by decide) (div_pos_direct targetPos lPPos)
  obtain ⟨t', hLt', hT'u, hDist', hGNz'⟩ := ratPoly_ne_zero_near res.gcd hGcdNz hLtLU ⟨hLt0, hT0u⟩ δPPos
  have hQFacAtT' : cD ≤ (res.qFactor.eval t') ^ 2 := hQFacLowerNz t' hLt' hT'u hGNz'
  have hQFacNe' : res.qFactor.eval t' ≠ 0 := by
    intro h0; rw [h0] at hQFacAtT'
    have h0Sq : (0 : Rational) ^ 2 = 0 := by decide
    rw [h0Sq] at hQFacAtT'
    exact not_lt_of_ge hQFacAtT' cDPos
  have hDNe' : m.invData.scalar.eval ⟨t', 0⟩ ≠ 0 := by
    intro h0
    have hRe0 : dR.eval t' = 0 := by rw [eval_realPart_eq, h0]; rfl
    rw [res.qIdentity t'] at hRe0
    exact hQFacNe' (ExplicitField.eq_zero_of_mul_eq_zero_left hGNz' hRe0)
  refine ⟨t', hLt', hT'u, hDNe', ?_⟩
  have hDiffP : (res.pFactor.eval t' - res.pFactor.eval t0) ^ 2 ≤ target := by
    have h1 := (hLipP t' t0 hLt' hT'u hLt0 hT0u).trans (mul_le_mul_of_nonneg_left_direct hDist' lPPos.le)
    have hδSq : δP ^ 2 ≤ target / lP := by
      have h := mul_le_mul_direct (Basic.min_le_left 1 (target / lP)) (Basic.min_le_right 1 (target / lP))
        δPPos.le (by decide)
      rwa [one_mul, ← pow_two] at h
    have h2 := mul_le_mul_of_nonneg_left_direct hδSq lPPos.le
    have hEq : lP * (target / lP) = target := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, mul_comm target, ← _root_.mul_assoc,
        Rat.Fraction.Field.mul_inv_cancel lP lPPos.ne.symm, one_mul]
    exact h1.trans (h2.trans_eq hEq)
  have hPAtT' : (res.pFactor.eval t') ^ 2 < 4 * target := by
    have hTri : (res.pFactor.eval t') ^ 2 ≤ 2 * (res.pFactor.eval t0) ^ 2 +
        2 * (res.pFactor.eval t' - res.pFactor.eval t0) ^ 2 := by
      have hDiff : 2 * (res.pFactor.eval t0) ^ 2 + 2 * (res.pFactor.eval t' - res.pFactor.eval t0) ^ 2 -
          (res.pFactor.eval t') ^ 2 = (res.pFactor.eval t' - 2 * res.pFactor.eval t0) ^ 2 := by ring1
      have hNN' : 0 ≤ 2 * (res.pFactor.eval t0) ^ 2 + 2 * (res.pFactor.eval t' - res.pFactor.eval t0) ^ 2 -
          (res.pFactor.eval t') ^ 2 := by rw [hDiff]; exact sq_nonneg_direct _
      have hAdd := add_le_add_right_direct hNN' ((res.pFactor.eval t') ^ 2)
      rw [zero_add] at hAdd; exact hAdd.trans_eq (by ring1)
    have h1 := mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2) hSmall0
    have h2 := mul_le_mul_of_nonneg_left_direct hDiffP (by decide : (0 : Rational) ≤ 2)
    have hSum : 2 * (res.pFactor.eval t0) ^ 2 + 2 * (res.pFactor.eval t' - res.pFactor.eval t0) ^ 2 <
        2 * target + 2 * target :=
      (add_lt_add_right_direct h1 (2 * (res.pFactor.eval t' - res.pFactor.eval t0) ^ 2)).trans_le
        (add_le_add_direct (Basic.le_refl (2 * target)) h2)
    exact hTri.trans_lt (hSum.trans_eq (by ring1))
  have h4Target : 4 * target = ε * cD := by
    dsimp only [target]
    rw [mul_comm (4 : Rational), Rat.Fraction.Field.div_mul_cancel_of_ne _ 4 (by decide)]
  rw [h4Target] at hPAtT'
  have hRatioEq : Gaussian.Norm.Basic.normSq (m.factor.eval ⟨t', 0⟩ * (m.invData.scalar.eval ⟨t', 0⟩)⁻¹) =
      (res.pFactor.eval t') ^ 2 / (res.qFactor.eval t') ^ 2 := by
    have hNormInv : Gaussian.Norm.Basic.normSq (m.invData.scalar.eval ⟨t', 0⟩)⁻¹ =
        (Gaussian.Norm.Basic.normSq (m.invData.scalar.eval ⟨t', 0⟩))⁻¹ := by
      have h1 : Gaussian.Norm.Basic.normSq (m.invData.scalar.eval ⟨t', 0⟩) *
          Gaussian.Norm.Basic.normSq (m.invData.scalar.eval ⟨t', 0⟩)⁻¹ = 1 := by
        rw [← Gaussian.Norm.Basic.normSq_mul, ExplicitField.mul_inv_cancel _ hDNe', Gaussian.Norm.Basic.normSq_one]
      have hNormNe : Gaussian.Norm.Basic.normSq (m.invData.scalar.eval ⟨t', 0⟩) ≠ 0 :=
        fun h => hDNe' (Gaussian.Norm.Basic.normSq_eq_zero.mp h)
      calc Gaussian.Norm.Basic.normSq (m.invData.scalar.eval ⟨t', 0⟩)⁻¹
          = (Gaussian.Norm.Basic.normSq (m.invData.scalar.eval ⟨t', 0⟩))⁻¹ *
              (Gaussian.Norm.Basic.normSq (m.invData.scalar.eval ⟨t', 0⟩) *
                Gaussian.Norm.Basic.normSq (m.invData.scalar.eval ⟨t', 0⟩)⁻¹) := by
              rw [← _root_.mul_assoc, Rat.Fraction.Field.inv_mul_cancel _ hNormNe, one_mul]
        _ = (Gaussian.Norm.Basic.normSq (m.invData.scalar.eval ⟨t', 0⟩))⁻¹ := by rw [h1, mul_one]
    rw [Gaussian.Norm.Basic.normSq_mul, hNormInv,
      eval_eq_of_isRealPoly m.factorReal t', eval_eq_of_isRealPoly m.scalarReal t',
      res.pIdentity t', res.qIdentity t']
    have hRealNorm : ∀ r : Rational, Gaussian.Norm.Basic.normSq (⟨r, 0⟩ : Canonical) = r ^ 2 := fun r => by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change r * r + 0 * 0 = r ^ 2; ring1
    rw [hRealNorm, hRealNorm, Rat.Fraction.Field.div_eq_mul_inv_direct]
    have hG2Pos : 0 < (res.gcd.eval t') ^ 2 := by
      cases Basic.le_total (res.gcd.eval t') 0 with
      | inl hLe =>
          have hNeg : res.gcd.eval t' < 0 := lt_of_le_of_ne hLe hGNz'
          have hN := neg_lt_neg_direct hNeg; rw [neg_zero] at hN
          exact (mul_pos_direct hN hN).trans_eq (by ring1)
      | inr hGe =>
          have hPos : 0 < res.gcd.eval t' := lt_of_le_of_ne hGe hGNz'.symm
          exact (mul_pos_direct hPos hPos).trans_eq (by ring1)
    have hQ2Pos : 0 < (res.qFactor.eval t') ^ 2 := cDPos.trans_le hQFacAtT'
    have hGQ2Pos : 0 < (res.gcd.eval t' * res.qFactor.eval t') ^ 2 := by
      have hEq : (res.gcd.eval t' * res.qFactor.eval t') ^ 2 =
          (res.gcd.eval t') ^ 2 * (res.qFactor.eval t') ^ 2 := by ring1
      rw [hEq]; exact mul_pos_direct hG2Pos hQ2Pos
    apply Rat.Fraction.Field.mul_right_cancel_of_ne hGQ2Pos.ne.symm
    calc (res.gcd.eval t' * res.pFactor.eval t') ^ 2 * ((res.gcd.eval t' * res.qFactor.eval t') ^ 2)⁻¹ *
            (res.gcd.eval t' * res.qFactor.eval t') ^ 2
        = (res.gcd.eval t' * res.pFactor.eval t') ^ 2 *
            (((res.gcd.eval t' * res.qFactor.eval t') ^ 2)⁻¹ * (res.gcd.eval t' * res.qFactor.eval t') ^ 2) := by ring1
      _ = (res.gcd.eval t' * res.pFactor.eval t') ^ 2 * 1 := by
            rw [Rat.Fraction.Field.inv_mul_cancel _ hGQ2Pos.ne.symm]
      _ = (res.gcd.eval t') ^ 2 * (res.pFactor.eval t') ^ 2 := by ring1
      _ = (res.pFactor.eval t') ^ 2 * (res.gcd.eval t') ^ 2 * 1 := by ring1
      _ = (res.pFactor.eval t') ^ 2 * (res.gcd.eval t') ^ 2 *
            (((res.qFactor.eval t') ^ 2)⁻¹ * (res.qFactor.eval t') ^ 2) := by
            rw [Rat.Fraction.Field.inv_mul_cancel _ hQ2Pos.ne.symm]
      _ = (res.pFactor.eval t') ^ 2 * ((res.qFactor.eval t') ^ 2)⁻¹ *
            (res.gcd.eval t' * res.qFactor.eval t') ^ 2 := by ring1
  rw [hRatioEq]
  have hQ2Pos : 0 < (res.qFactor.eval t') ^ 2 := cDPos.trans_le hQFacAtT'
  apply (div_lt_iff_pos hQ2Pos).mpr
  exact hPAtT'.trans_le (mul_le_mul_of_nonneg_left_direct hQFacAtT' εPos.le)

/-- Core multiplicity comparison: if two Hermitian pieces have equal action norms on `[lower, upper]`
and carry `TransverseModel`s `m1` and `m2`, then `m2.multiplicity ≤ m1.multiplicity`. -/
private theorem transverseModel_multiplicity_le {n : Nat}
    {piece1 piece2 : RawPiece n} {h1 : CoefficientHermitian piece1} {h2 : CoefficientHermitian piece2}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (hNormEq : ∀ t, lower ≤ t → t ≤ upper → ∀ v : Data.Vector Canonical n,
      Gaussian.Norm.vector (matrixVector (piece2.eval t) v) =
        Gaussian.Norm.vector (matrixVector (piece1.eval t) v))
    (m1 : TransverseModel piece1 h1 lower upper ordered)
    (m2 : TransverseModel piece2 h2 lower upper ordered) :
    m2.multiplicity ≤ m1.multiplicity := by
  by_cases hLe : m2.multiplicity ≤ m1.multiplicity
  · exact hLe
  · exfalso
    have hWide : m1.multiplicity < m2.multiplicity := Nat.lt_of_not_ge hLe
    obtain ⟨g1, g1Pos, hGap1⟩ := m1.complementClear.uniformActionGap
    obtain ⟨bR2, bR2Pos, hBR2⟩ := polyRect_uniform_norm_bound m2.reduced ordered
    let k2Rat : Rational := (m2.multiplicity : Rational)
    have k2NN : 0 ≤ k2Rat := natCast_nonneg_rat m2.multiplicity
    let denom : Rational := k2Rat * bR2 + 1
    have denomPos : 0 < denom := by
      have hSh := add_lt_add_left_direct (by decide : (0 : Rational) < 1) (k2Rat * bR2)
      rw [add_zero] at hSh; exact (mul_nonneg_direct k2NN bR2Pos.le).trans_lt hSh
    obtain ⟨t, hLt, hTu, hD2Ne, hRatioLt⟩ :=
      transverseModel_reduced_ratio_small m2 (div_pos_direct g1Pos denomPos)
    -- Build normalized kernel basis `K̃2 = [I_{k2} ; -D2(t)⁻¹ B2(t)*]` in `m2`-permuted coordinates.
    let perm2 := polyPermute m2.bijection piece2.entries
    let spec2 := m2.invProducts.specializations ⟨t, 0⟩
    let scaledInv2 : ScaledInverse (Evaluation.evalMatrix ⟨t, 0⟩ (blockBB perm2)) :=
      ⟨m2.invData.scalar.eval ⟨t, 0⟩, Evaluation.evalMatrix ⟨t, 0⟩ m2.invData.inverse, spec2.1, spec2.2⟩
    let unitInv2 := scaledInv2.normalize hD2Ne
    let lowerK : Rectangular Canonical m2.complement m2.multiplicity :=
      Rectangular.mul unitInv2.inverse (evalRect ⟨t, 0⟩ (blockBA perm2))
    let kTilde : Rectangular Canonical (m2.multiplicity + m2.complement) m2.multiplicity :=
      Rectangular.ofFn fun row col =>
        addCases (fun i => if i = col then (1 : Canonical) else 0) (fun j => -(lowerK j col)) row
    -- Map `kTilde` to original coordinates and restrict to the `m1.multiplicity` rows outside `D1`.
    let L : Rectangular Canonical m1.multiplicity m2.multiplicity :=
      Rectangular.ofFn fun i col =>
        kTilde (m2.bijection.backward (m1.bijection.forward (Fin.castAdd m1.complement i))) col
    let x : Data.Vector Canonical m2.multiplicity := NormalForm.computeWideKernel L hWide
    have hLx : Rectangular.apply L x = vectorOfFn (fun _ => 0) := NormalForm.matrix_computeWideKernel L hWide
    have hXNe : x ≠ vectorOfFn (fun _ => 0) := NormalForm.computeWideKernel_ne_zero L hWide (by decide)
    have hXPos : 0 < Gaussian.Norm.vector x := by
      by_cases hPos : 0 < Gaussian.Norm.vector x
      · exact hPos
      · exfalso
        have hZ : Gaussian.Norm.vector x = 0 :=
          Basic.le_antisymm _ _ (le_of_not_gt_direct hPos) (Gaussian.Norm.vector_nonnegative x)
        apply hXNe
        apply vector_ext; intro i
        rw [vectorOfFn_apply]
        have hLe := weight_le_sum
          (fun j => Gaussian.Norm.Basic.normSq (x j)) (fun j => Gaussian.Norm.Basic.normSq_nonneg (x j)) i
        have hZeroI : Gaussian.Norm.Basic.normSq (x i) = 0 :=
          Basic.le_antisymm _ _ (hLe.trans_eq hZ) (Gaussian.Norm.Basic.normSq_nonneg _)
        exact Gaussian.Norm.Basic.normSq_eq_zero.mp hZeroI
    let wPerm2 : Data.Vector Canonical (m2.multiplicity + m2.complement) := Rectangular.apply kTilde x
    let w : Data.Vector Canonical n := vectorOfFn fun idx => wPerm2 (m2.bijection.backward idx)
    -- Step 1: `‖x‖² ≤ ‖w‖²` because the top `m2.multiplicity` entries of `wPerm2` are `x`.
    have hXLeW : Gaussian.Norm.vector x ≤ Gaussian.Norm.vector w := by
      have hPermNorm : Gaussian.Norm.vector w = Gaussian.Norm.vector wPerm2 := by
        unfold Gaussian.Norm.vector
        have hEq : sumFin (fun idx : Fin n => Gaussian.Norm.Basic.normSq (w idx)) =
            sumFin (fun idx : Fin n => Gaussian.Norm.Basic.normSq (wPerm2 (m2.bijection.backward idx))) :=
          sumFin_congr fun idx => by dsimp only [w]; rw [vectorOfFn_apply]
        rw [hEq]
        exact sumFin_bijection
          ⟨m2.bijection.backward, m2.bijection.forward, m2.bijection.forward_backward, m2.bijection.backward_forward⟩
          (fun p => Gaussian.Norm.Basic.normSq (wPerm2 p))
      rw [hPermNorm]
      unfold Gaussian.Norm.vector
      rw [sumFin_split]
      have hTop : sumFin (fun i : Fin m2.multiplicity =>
            Gaussian.Norm.Basic.normSq (wPerm2 (Fin.castAdd m2.complement i))) =
          sumFin (fun i : Fin m2.multiplicity => Gaussian.Norm.Basic.normSq (x i)) := by
        apply sumFin_congr; intro i
        dsimp only [wPerm2]; rw [Rectangular.apply_at]
        have hEntry : sumFin (fun j => kTilde (Fin.castAdd m2.complement i) j * x j) = x i := by
          have hEq : sumFin (fun j => kTilde (Fin.castAdd m2.complement i) j * x j) =
              sumFin (fun j => if j = i then x i else 0) := by
            apply sumFin_congr; intro j
            dsimp only [kTilde]; rw [Rectangular.ofFn_apply, addCases_left]
            by_cases h : i = j
            · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
            · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_mul]
          rw [hEq, sumFin_ite_eq]
        rw [hEntry]
      rw [hTop]
      have hBotNN : 0 ≤ sumFin (fun j : Fin m2.complement =>
          Gaussian.Norm.Basic.normSq (wPerm2 (Fin.natAdd m2.multiplicity j))) := by
        have h0 : (0 : Rational) = sumFin (fun _ : Fin m2.complement => (0 : Rational)) := sumFin_zero.symm
        rw [h0]
        exact sumFin_le (fun j => Gaussian.Norm.Basic.normSq_nonneg _)
      have hAdd := add_le_add_direct
        (Basic.le_refl (sumFin fun i : Fin m2.multiplicity => Gaussian.Norm.Basic.normSq (x i))) hBotNN
      rwa [add_zero] at hAdd
    -- Step 2: `w` vanishes on the `m1.multiplicity` non-`D1` coordinates, so `g1 * ‖w‖² ≤ ‖H1(t) w‖²`.
    have hWTop1Zero : ∀ i : Fin m1.multiplicity, w (m1.bijection.forward (Fin.castAdd m1.complement i)) = 0 := by
      intro i
      have hRow := congrArg (fun v : Data.Vector Canonical m1.multiplicity => v i) hLx
      rw [vectorOfFn_apply, Rectangular.apply_at] at hRow
      dsimp only [w, wPerm2]; rw [vectorOfFn_apply, Rectangular.apply_at]
      have hEq : sumFin (fun j =>
            kTilde (m2.bijection.backward (m1.bijection.forward (Fin.castAdd m1.complement i))) j * x j) =
          sumFin (fun j => L i j * x j) :=
        sumFin_congr fun j => by
          have hLij : L i j =
              kTilde (m2.bijection.backward (m1.bijection.forward (Fin.castAdd m1.complement i))) j :=
            Rectangular.ofFn_apply _ i j
          rw [hLij]
      rw [hEq]; exact hRow
    have hLowerH1 : g1 * Gaussian.Norm.vector w ≤ Gaussian.Norm.vector (matrixVector (piece1.eval t) w) := by
      let wD1 : Data.Vector Canonical m1.complement :=
        vectorOfFn fun j => w (m1.bijection.forward (Fin.natAdd m1.multiplicity j))
      have hWD1Norm : Gaussian.Norm.vector wD1 = Gaussian.Norm.vector w := by
        have hBi := sumFin_bijection m1.bijection
          (fun idx => Gaussian.Norm.Basic.normSq (w idx))
        unfold Gaussian.Norm.vector
        rw [← hBi, sumFin_split]
        have hZeroTop : sumFin (fun i : Fin m1.multiplicity =>
              Gaussian.Norm.Basic.normSq (w (m1.bijection.forward (Fin.castAdd m1.complement i)))) = 0 := by
          rw [sumFin_congr fun i => by rw [hWTop1Zero i, Gaussian.Norm.Basic.normSq_zero], sumFin_zero]
        rw [hZeroTop, zero_add]
        exact sumFin_congr fun j => by dsimp only [wD1]; rw [vectorOfFn_apply]
      have hGap := hGap1 t hLt hTu wD1
      rw [hWD1Norm] at hGap
      have hD1LeH1 : Gaussian.Norm.vector (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩
            (blockBB (polyPermute m1.bijection piece1.entries))) wD1) ≤
          Gaussian.Norm.vector (matrixVector (piece1.eval t) w) := by
        have hBi := sumFin_bijection m1.bijection
          (fun idx => Gaussian.Norm.Basic.normSq (matrixVector (piece1.eval t) w idx))
        unfold Gaussian.Norm.vector
        rw [← hBi, sumFin_split]
        have hBotEq : sumFin (fun j : Fin m1.complement =>
              Gaussian.Norm.Basic.normSq (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩
                (blockBB (polyPermute m1.bijection piece1.entries))) wD1 j)) =
            sumFin (fun j : Fin m1.complement =>
              Gaussian.Norm.Basic.normSq (matrixVector (piece1.eval t) w
                (m1.bijection.forward (Fin.natAdd m1.multiplicity j)))) := by
          apply sumFin_congr; intro j
          congr 1
          rw [matrixVector_apply, matrixVector_apply]
          have hSplitCol := sumFin_bijection m1.bijection
            (fun col => piece1.eval t (m1.bijection.forward (Fin.natAdd m1.multiplicity j)) col * w col)
          rw [← hSplitCol, sumFin_split]
          have hTop0 : sumFin (fun i : Fin m1.multiplicity =>
                piece1.eval t (m1.bijection.forward (Fin.natAdd m1.multiplicity j))
                  (m1.bijection.forward (Fin.castAdd m1.complement i)) *
                  w (m1.bijection.forward (Fin.castAdd m1.complement i))) = 0 := by
            rw [sumFin_congr fun i => by rw [hWTop1Zero i, mul_zero], sumFin_zero]
          rw [hTop0, zero_add]
          apply sumFin_congr; intro c
          dsimp only [wD1]; rw [vectorOfFn_apply]
          change (Evaluation.evalMatrix ⟨t, 0⟩ (blockBB (polyPermute m1.bijection piece1.entries)) j c) * _ = _
          rw [Evaluation.evalMatrix_apply, blockBB, SquareMatrix.matrixOfFn_apply, polyPermute,
            SquareMatrix.matrixOfFn_apply, RawPiece.eval, Evaluation.evalMatrix_apply]
        rw [hBotEq]
        have hTopNN : 0 ≤ sumFin (fun i : Fin m1.multiplicity =>
            Gaussian.Norm.Basic.normSq (matrixVector (piece1.eval t) w
              (m1.bijection.forward (Fin.castAdd m1.complement i)))) := by
          have h0 : (0 : Rational) = sumFin (fun _ : Fin m1.multiplicity => (0 : Rational)) := sumFin_zero.symm
          rw [h0]
          exact sumFin_le (fun _ => Gaussian.Norm.Basic.normSq_nonneg _)
        have hAdd := add_le_add_right_direct hTopNN
          (sumFin fun j : Fin m1.complement =>
            Gaussian.Norm.Basic.normSq (matrixVector (piece1.eval t) w
              (m1.bijection.forward (Fin.natAdd m1.multiplicity j))))
        rwa [zero_add] at hAdd
      exact hGap.trans hD1LeH1
    -- Step 3: `‖H2(t) w‖² = normSq(q2(t)/δ2(t)) * ‖R2(t) x‖² < g1 * ‖x‖² ≤ g1 * ‖w‖²`, contradiction!
    have hUpperH2 : Gaussian.Norm.vector (matrixVector (piece2.eval t) w) < g1 * Gaussian.Norm.vector x := by
      let ratio : Canonical := m2.factor.eval ⟨t, 0⟩ * (m2.invData.scalar.eval ⟨t, 0⟩)⁻¹
      have hPermAct : ∀ row : Fin (m2.multiplicity + m2.complement),
          matrixVector (piece2.eval t) w (m2.bijection.forward row) =
            addCases (fun i => ratio * matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ m2.reduced) x i)
              (fun _ => (0 : Canonical)) row := by
        intro row
        have hKer := eval_matrix_mul_kernelBasis perm2 m2.invData m2.invProducts ⟨t, 0⟩ row
        have hRowSum : matrixVector (piece2.eval t) w (m2.bijection.forward row) =
            Rectangular.apply (Rectangular.mul (Evaluation.evalMatrix ⟨t, 0⟩ perm2) kTilde) x row := by
          rw [Rectangular.apply_mul, Rectangular.apply_at, matrixVector_apply]
          have hBi := sumFin_bijection m2.bijection
            (fun col => piece2.eval t (m2.bijection.forward row) col * w col)
          rw [← hBi]
          apply sumFin_congr; intro col
          dsimp only [w, perm2]; rw [vectorOfFn_apply, m2.bijection.backward_forward, RawPiece.eval,
            Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply, polyPermute, SquareMatrix.matrixOfFn_apply]
        rw [hRowSum, Rectangular.apply_at]
        have hColEq : ∀ col : Fin m2.multiplicity,
            Rectangular.mul (Evaluation.evalMatrix ⟨t, 0⟩ perm2) kTilde row col =
              addCases (fun i => ratio * Evaluation.evalMatrix ⟨t, 0⟩ m2.reduced i col)
                (fun _ => (0 : Canonical)) row := by
          intro col
          have hScaleK : ∀ p : Fin (m2.multiplicity + m2.complement),
              evalRect ⟨t, 0⟩ (polyKernelBasis perm2 m2.invData) p col =
                m2.invData.scalar.eval ⟨t, 0⟩ * kTilde p col := by
            intro p
            rw [evalRect_apply, polyKernelBasis, Rectangular.ofFn_apply]
            dsimp only [kTilde]; rw [Rectangular.ofFn_apply]
            rcases addCases_split p with ⟨i, rfl⟩ | ⟨j, rfl⟩
            · rw [addCases_left, addCases_left]
              by_cases h : i = col
              · rw [ite_eq_left h, ite_eq_left h, mul_one]
              · rw [ite_eq_right h, ite_eq_right h, DensePolynomial.eval_zero, mul_zero]
            · rw [addCases_right, addCases_right, DensePolynomial.eval_neg, mul_neg]
              congr 1
              have hProd := congrArg (fun M : Rectangular Canonical m2.complement m2.multiplicity => M j col)
                (evalRect_polyRectMul ⟨t, 0⟩ m2.invData.inverse (blockBA perm2))
              rw [evalRect_apply] at hProd
              rw [hProd]
              dsimp only [lowerK, unitInv2, scaledInv2]
              rw [Rectangular.mul_at, Rectangular.mul_at, ← sumFin_mul_left]
              apply sumFin_congr; intro c
              rw [evalRect_apply, ← Evaluation.evalMatrix_apply]
              change Evaluation.evalMatrix ⟨t, 0⟩ m2.invData.inverse j c * _ =
                m2.invData.scalar.eval ⟨t, 0⟩ *
                  (SquareMatrix.Arithmetic.scale (m2.invData.scalar.eval ⟨t, 0⟩)⁻¹
                    (Evaluation.evalMatrix ⟨t, 0⟩ m2.invData.inverse) j c * _)
              rw [SquareMatrix.Arithmetic.scale_apply, ← mul_assoc, ← mul_assoc,
                ExplicitField.mul_inv_cancel _ hD2Ne, one_mul]
          have hKerCol := hKer col
          have hPullD : Rectangular.mul (Evaluation.evalMatrix ⟨t, 0⟩ perm2)
                (evalRect ⟨t, 0⟩ (polyKernelBasis perm2 m2.invData)) row col =
              m2.invData.scalar.eval ⟨t, 0⟩ *
                Rectangular.mul (Evaluation.evalMatrix ⟨t, 0⟩ perm2) kTilde row col := by
            rw [Rectangular.mul_at, Rectangular.mul_at, ← sumFin_mul_left]
            apply sumFin_congr; intro p; rw [hScaleK p]; ring1
          rw [hPullD] at hKerCol
          have hInvMul := congrArg (fun z => (m2.invData.scalar.eval ⟨t, 0⟩)⁻¹ * z) hKerCol
          rw [← mul_assoc, mul_comm _ (m2.invData.scalar.eval ⟨t, 0⟩),
            ExplicitField.mul_inv_cancel _ hD2Ne, one_mul] at hInvMul
          rw [hInvMul]
          rcases addCases_split row with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · rw [addCases_left, addCases_left]
            have hDiv := congrArg (fun M : SquareMatrix Canonical m2.multiplicity => M i col)
              (m2.exactDiv.eval_eq ⟨t, 0⟩)
            rw [hDiv, SquareMatrix.Arithmetic.scale_apply]
            dsimp only [ratio]; ring1
          · rw [addCases_right, addCases_right, mul_zero]
        rw [sumFin_congr fun col => by rw [hColEq col]]
        rcases addCases_split row with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · rw [addCases_left]
          rw [matrixVector_apply, ← sumFin_mul_left]
          exact sumFin_congr fun col => by rw [addCases_left, mul_assoc]
        · rw [addCases_right]
          exact (sumFin_congr fun col => by rw [addCases_right, zero_mul]).trans sumFin_zero
      have hH2Norm : Gaussian.Norm.vector (matrixVector (piece2.eval t) w) =
          Gaussian.Norm.Basic.normSq ratio *
            Gaussian.Norm.vector (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ m2.reduced) x) := by
        have hBi := sumFin_bijection m2.bijection
          (fun idx => Gaussian.Norm.Basic.normSq (matrixVector (piece2.eval t) w idx))
        unfold Gaussian.Norm.vector
        rw [← hBi, sumFin_split]
        have hTop : sumFin (fun i : Fin m2.multiplicity =>
              Gaussian.Norm.Basic.normSq (matrixVector (piece2.eval t) w
                (m2.bijection.forward (Fin.castAdd m2.complement i)))) =
            Gaussian.Norm.Basic.normSq ratio *
              sumFin (fun i : Fin m2.multiplicity =>
                Gaussian.Norm.Basic.normSq (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ m2.reduced) x i)) := by
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro i
          rw [hPermAct (Fin.castAdd m2.complement i), addCases_left, Gaussian.Norm.Basic.normSq_mul]
        have hBot : sumFin (fun j : Fin m2.complement =>
              Gaussian.Norm.Basic.normSq (matrixVector (piece2.eval t) w
                (m2.bijection.forward (Fin.natAdd m2.multiplicity j)))) = 0 := by
          rw [sumFin_congr fun j => by
            rw [hPermAct (Fin.natAdd m2.multiplicity j), addCases_right, Gaussian.Norm.Basic.normSq_zero],
            sumFin_zero]
        rw [hTop, hBot, add_zero]
      rw [hH2Norm]
      have hR2ActLe : Gaussian.Norm.vector (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ m2.reduced) x) ≤
          denom * Gaussian.Norm.vector x := by
        have h1 := rect_apply_norm_le (Evaluation.evalMatrix ⟨t, 0⟩ m2.reduced) x
        have hEq : sumFin (fun i => sumFin fun j =>
              Gaussian.Norm.Basic.normSq (Evaluation.evalMatrix ⟨t, 0⟩ m2.reduced i j)) =
            sumFin (fun i => sumFin fun j => Gaussian.Norm.Basic.normSq ((m2.reduced i j).eval ⟨t, 0⟩)) :=
          sumFin_congr fun i => sumFin_congr fun j => by rw [Evaluation.evalMatrix_apply]
        rw [hEq] at h1
        have h2 := mul_le_mul_of_nonneg_left_direct (hBR2 t hLt hTu) k2NN
        have h3 : k2Rat * bR2 ≤ denom := by
          have h := add_le_add_direct (Basic.le_refl (k2Rat * bR2)) (by decide : (0 : Rational) ≤ 1)
          rwa [add_zero] at h
        exact h1.trans (mul_le_mul_of_nonneg_right_direct (h2.trans h3) hXPos.le)
      have hStep1 := mul_le_mul_of_nonneg_left_direct hR2ActLe (Gaussian.Norm.Basic.normSq_nonneg ratio)
      have hStep2 := mul_lt_mul_of_pos_right_direct hRatioLt (mul_pos_direct denomPos hXPos)
      have hEqR : g1 / denom * (denom * Gaussian.Norm.vector x) = g1 * Gaussian.Norm.vector x := by
        calc g1 / denom * (denom * Gaussian.Norm.vector x)
            = (g1 / denom * denom) * Gaussian.Norm.vector x := by ring1
          _ = g1 * Gaussian.Norm.vector x := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne g1 denom denomPos.ne.symm]
      exact hStep1.trans_lt (hStep2.trans_eq hEqR)
    have hContra : g1 * Gaussian.Norm.vector x < g1 * Gaussian.Norm.vector x := by
      have hG1XLeW := mul_le_mul_of_nonneg_left_direct hXLeW g1Pos.le
      have hEq12 := hNormEq t hLt hTu w
      exact (hG1XLeW.trans hLowerH1).trans_lt (hEq12 ▸ hUpperH2)
    exact lt_irrefl _ hContra

/-- Any two `TransverseModel`s for Hermitian pieces with equal action norms across `[lower, upper]`
have the exact same crossing multiplicity. -/
theorem transverseModel_multiplicity_eq {n : Nat}
    {piece1 piece2 : RawPiece n} {h1 : CoefficientHermitian piece1} {h2 : CoefficientHermitian piece2}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (hNormEq : ∀ t, lower ≤ t → t ≤ upper → ∀ v : Data.Vector Canonical n,
      Gaussian.Norm.vector (matrixVector (piece2.eval t) v) =
        Gaussian.Norm.vector (matrixVector (piece1.eval t) v))
    (m1 : TransverseModel piece1 h1 lower upper ordered)
    (m2 : TransverseModel piece2 h2 lower upper ordered) :
    m2.multiplicity = m1.multiplicity :=
  Nat.le_antisymm
    (transverseModel_multiplicity_le hNormEq m1 m2)
    (transverseModel_multiplicity_le (fun t hL hU v => (hNormEq t hL hU v).symm) m2 m1)

/-- Negating a Hermitian piece swaps the upward and downward crossing multiplicities of any matching
local `TransverseModel` pair on the same `[lower, upper]` cell (multiplicity equality is derived
automatically from the two models). -/
theorem transverseModel_neg_swaps_counts {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (m : TransverseModel piece hermitian lower upper ordered)
    (mNeg : TransverseModel (negPiece piece) (negPiece_hermitian hermitian) lower upper ordered) :
    mNeg.upward = m.downward ∧ mNeg.downward = m.upward := by
  have sameMult : mNeg.multiplicity = m.multiplicity := by
    apply transverseModel_multiplicity_eq _ m mNeg
    intro t _ _ v
    rw [negPiece_eval]
    unfold Gaussian.Norm.vector
    apply sumFin_congr; intro i
    rw [matrixVector_apply, matrixVector_apply]
    have hNeg : sumFin (fun j => SquareMatrix.Arithmetic.scale (⟨-1, 0⟩ : Canonical) (piece.eval t) i j * v j) =
        -(sumFin (fun j => piece.eval t i j * v j)) := by
      rw [← sumFin_neg]
      apply sumFin_congr; intro j
      rw [SquareMatrix.Arithmetic.scale_apply]
      change (⟨-1, 0⟩ : Canonical) * piece.eval t i j * v j = -(piece.eval t i j * v j)
      have hM1 : (⟨-1, 0⟩ : Canonical) = -(1 : Canonical) := by decide
      rw [hM1]; ring1
    rw [hNeg, Gaussian.Norm.Basic.normSq_neg]
  have h1 := m.local_jump
  have h2 := mNeg.local_jump
  have hS := neg_eval_signCounts piece hermitian lower
  have hE := neg_eval_signCounts piece hermitian upper
  have hZ1 := m.lower_zero_eq_zero
  have hZ2 := m.upper_zero_eq_zero
  have tot1 := (Diagonalization.build (piece.eval lower) (piece.eval_hermitian hermitian lower)).signCounts_total
  have tot2 := (Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts_total
  have hSum1 := m.upward_add_downward
  have hSum2 := mNeg.upward_add_downward
  have hJumpNeg : mNeg.signedJump = -m.signedJump := by
    rw [← h1, ← h2]
    have hNegL : (Diagonalization.build ((negPiece piece).eval lower)
        ((negPiece piece).eval_hermitian (negPiece_hermitian hermitian) lower)).signCounts.negative =
        (Diagonalization.build (piece.eval lower) (piece.eval_hermitian hermitian lower)).signCounts.positive :=
      congrArg SignCounts.negative hS
    have hNegU : (Diagonalization.build ((negPiece piece).eval upper)
        ((negPiece piece).eval_hermitian (negPiece_hermitian hermitian) upper)).signCounts.negative =
        (Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts.positive :=
      congrArg SignCounts.negative hE
    rw [hNegL, hNegU]
    omega0
  unfold TransverseModel.signedJump at hJumpNeg
  constructor <;> omega0

/-- Negation law for independent rectangular suspension winding (action-gap formulation). -/
theorem suspensionWinding_neg_eq_neg {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    (c : Chain (p :: tail))
    (gA gB gAN gBN : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB) (gANPos : 0 < gAN) (gBNPos : 0 < gBN)
    (gapA : ∀ v, gA * Gaussian.Norm.vector v ≤ Gaussian.Norm.vector (matrixVector (p.eval p.start) v))
    (gapB : ∀ v, gB * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (matrixVector (c.lastPiece.eval c.lastPiece.stop) v))
    (gapAN : ∀ v, gAN * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (matrixVector ((negPiece p).eval (negPiece p).start) v))
    (gapBN : ∀ v, gBN * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (matrixVector ((negChain c).lastPiece.eval (negChain c).lastPiece.stop) v))
    (ε1 ε2 : Rational) (ε1Pos : 0 < ε1) (ε2Pos : 0 < ε2) :
    suspensionWinding (negChain c) gAN gBN gANPos gBNPos gapAN gapBN ε2 ε2Pos =
      -suspensionWinding c gA gB gAPos gBPos gapA gapB ε1 ε1Pos := by
  rw [suspensionWinding_eq_inertia_diff (negChain c), suspensionWinding_eq_inertia_diff c]
  have zS := clearInverse_signCounts_zero_eq_zero (p.eval_hermitian c.headHermitian p.start)
    (clearInverseOfActionGap (Diagonalization.build (p.eval p.start) (p.eval_hermitian c.headHermitian p.start))
      gA gAPos gapA)
  have zE := clearInverse_signCounts_zero_eq_zero (c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop)
    (clearInverseOfActionGap
      (Diagonalization.build (c.lastPiece.eval c.lastPiece.stop)
        (c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop))
      gB gBPos gapB)
  exact neg_inertia_diff c zS zE

/-- Negation law for `suspensionWindingOfClear`. -/
theorem suspensionWindingOfClear_neg_eq_neg {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    (c : Chain (p :: tail))
    (sC : EndpointClear (Diagonalization.build (p.eval p.start) (p.eval_hermitian c.headHermitian p.start)))
    (eC : EndpointClear (Diagonalization.build (c.lastPiece.eval c.lastPiece.stop)
      (c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop)))
    (sCN : EndpointClear (Diagonalization.build ((negPiece p).eval (negPiece p).start)
      ((negPiece p).eval_hermitian (negChain c).headHermitian (negPiece p).start)))
    (eCN : EndpointClear (Diagonalization.build ((negChain c).lastPiece.eval (negChain c).lastPiece.stop)
      ((negChain c).lastPiece.eval_hermitian (negChain c).lastHermitian (negChain c).lastPiece.stop)))
    (ε1 ε2 : Rational) (ε1Pos : 0 < ε1) (ε2Pos : 0 < ε2) :
    suspensionWindingOfClear (negChain c) sCN eCN ε2 ε2Pos =
      -suspensionWindingOfClear c sC eC ε1 ε1Pos := by
  have hNeg := suspensionWindingOfClear_eq_inertia_diff (negChain c) sCN eCN ε2 ε2Pos
  have h1 := suspensionWindingOfClear_eq_inertia_diff c sC eC ε1 ε1Pos
  have zS := clearInverse_signCounts_zero_eq_zero (p.eval_hermitian c.headHermitian p.start) sC.inverse
  have zE := clearInverse_signCounts_zero_eq_zero (c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop)
    eC.inverse
  exact hNeg.trans ((neg_inertia_diff c zS zE).trans (congrArg Neg.neg h1.symm))

/-- Negation law for the compared rational-circle Laurent boundary index when endpoints have zero nullity. -/
theorem boundaryIndex_neg_eq_neg {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    (c : Chain (p :: tail))
    (zStart : (Diagonalization.build (p.eval p.start) (p.eval_hermitian c.headHermitian p.start)).signCounts.zero = 0)
    (zEnd : (Diagonalization.build (c.lastPiece.eval c.lastPiece.stop)
      (c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop)).signCounts.zero = 0) :
    (SuspensionLaurentModel.prepareOfClear (negChain c)).boundaryIndex =
      -(SuspensionLaurentModel.prepareOfClear c).boundaryIndex := by
  rw [SuspensionLaurentModel.boundaryIndex_eq_neg_signDiff,
    SuspensionLaurentModel.boundaryIndex_eq_neg_signDiff,
    boolNegCount_diagSigns, boolNegCount_diagSigns, boolNegCount_diagSigns, boolNegCount_diagSigns]
  have h := neg_inertia_diff c zStart zEnd
  exact congrArg Neg.neg h

/-! ## 3. Closed-loop and congruence-closed vanishing -/

/-- Helper: a matrix with a unit-scaled inverse has trivial right kernel. -/
private theorem rightKernelTrivial_of_unitInverse {n : Nat} {B : SquareMatrix Canonical n}
    (invB : ScaledInverse B) (unitB : invB.scalar = 1) :
    ∀ v : Data.Vector Canonical n, (∀ i, matrixVector B v i = 0) → ∀ i, v i = 0 := by
  intro v hZero i
  have hAct := invB.action_component v i
  rw [unitB, one_mul] at hAct
  rw [hAct, matrixVector_apply]
  have hEq : sumFin (fun j => invB.inverse i j * matrixVector B v j) =
      sumFin (fun _ : Fin n => (0 : Canonical)) :=
    sumFin_congr fun j => by rw [hZero j, mul_zero]
  rw [hEq, sumFin_zero]

/-- Helper: right-kernel triviality of `U* H U` forces right-kernel triviality of `U`. -/
private theorem rightKernelTrivial_factor_of_congruence {n : Nat} {H U : SquareMatrix Canonical n}
    (triv : ∀ v : Data.Vector Canonical n,
      (∀ i, matrixVector (mul (mul (adjoint U) H) U) v i = 0) → ∀ i, v i = 0) :
    ∀ v : Data.Vector Canonical n, (∀ i, matrixVector U v i = 0) → ∀ i, v i = 0 := by
  intro v hUv
  apply triv v
  intro i
  rw [matrixVector_mul, matrixVector_apply]
  have hEq : sumFin (fun j => mul (adjoint U) H i j * matrixVector U v j) =
      sumFin (fun _ : Fin n => (0 : Canonical)) :=
    sumFin_congr fun j => by rw [hUv j, mul_zero]
  rw [hEq, sumFin_zero]

/-- Helper: construct a unit-scaled two-sided inverse of `U` directly from right-kernel triviality. -/
private def unitInverseOfRightKernelTrivial {n : Nat} (U : SquareMatrix Canonical n)
    (triv : ∀ v : Data.Vector Canonical n, (∀ i, matrixVector U v i = 0) → ∀ i, v i = 0) :
    { inv : ScaledInverse U // inv.scalar = 1 } :=
  have leftTriv : Inverse.PivotedScaledInverse.LeftKernelTrivial (adjoint U) := by
    intro v hLeft
    let w : Data.Vector Canonical n := vectorOfFn fun j => conj (v j)
    have hUw : ∀ i, matrixVector U w i = 0 := by
      intro i
      have hConj : conj (matrixVector U w i) = 0 := by
        rw [matrixVector_apply, conj_sumFin]
        have hEq : sumFin (fun j => conj (U i j * w j)) =
            sumFin (fun j => v j * adjoint U j i) := by
          apply sumFin_congr; intro j
          dsimp only [w]
          rw [vectorOfFn_apply, Gaussian.Basic.conj_mul, Gaussian.Basic.conj_conj,
            adjoint_apply, mul_comm]
        rw [hEq, ← Multiplication.vectorMatrix_apply]
        exact hLeft i
      have hBack := congrArg conj hConj
      rwa [Gaussian.Basic.conj_conj, Gaussian.Basic.conj_zero] at hBack
    intro i
    have hWi : w i = 0 := triv w hUw i
    dsimp only [w] at hWi
    rw [vectorOfFn_apply] at hWi
    have hBack := congrArg conj hWi
    rwa [Gaussian.Basic.conj_conj, Gaussian.Basic.conj_zero] at hBack
  let raw := Inverse.ExactPivotInverse.invert (adjoint U) leftTriv
  let invAdj := raw.inverse.normalize raw.scalar_nonzero
  have hAdjScal : invAdj.scalar = 1 := rfl
  ⟨{ scalar := 1
     inverse := adjoint invAdj.inverse
     left_identity := by
       apply SquareMatrix.matrix_ext; intro r c
       rw [Multiplication.mul_apply, scaleIdentity_apply]
       have hRight := congrArg (fun M : SquareMatrix Canonical n => M c r) invAdj.right_identity
       rw [Multiplication.mul_apply, scaleIdentity_apply, hAdjScal] at hRight
       have hConj : sumFin (fun k => adjoint invAdj.inverse r k * U k c) =
           conj (sumFin (fun k => adjoint U c k * invAdj.inverse k r)) := by
         rw [conj_sumFin]
         apply sumFin_congr; intro k
         rw [adjoint_apply, adjoint_apply, Gaussian.Basic.conj_mul, Gaussian.Basic.conj_conj, mul_comm]
       rw [hConj, hRight]
       by_cases h : r = c
       · rw [ite_eq_left h, ite_eq_left h.symm]; rfl
       · have hNe : c ≠ r := fun h' => h h'.symm
         rw [ite_eq_right h, ite_eq_right hNe, Gaussian.Basic.conj_zero]
     right_identity := by
       apply SquareMatrix.matrix_ext; intro r c
       rw [Multiplication.mul_apply, scaleIdentity_apply]
       have hLeft := congrArg (fun M : SquareMatrix Canonical n => M c r) invAdj.left_identity
       rw [Multiplication.mul_apply, scaleIdentity_apply, hAdjScal] at hLeft
       have hConj : sumFin (fun k => U r k * adjoint invAdj.inverse k c) =
           conj (sumFin (fun k => invAdj.inverse c k * adjoint U k r)) := by
         rw [conj_sumFin]
         apply sumFin_congr; intro k
         rw [adjoint_apply, adjoint_apply, Gaussian.Basic.conj_mul, Gaussian.Basic.conj_conj, mul_comm]
       rw [hConj, hLeft]
       by_cases h : r = c
       · rw [ite_eq_left h, ite_eq_left h.symm]; rfl
       · have hNe : c ≠ r := fun h' => h h'.symm
         rw [ite_eq_right h, ite_eq_right hNe, Gaussian.Basic.conj_zero] }, rfl⟩

/-- Congruence-closed vanishing for signed spectral flow: if `H(b) = U* H(a) U`, then `inv.signedFlow = 0`
(invertibility of `U` is derived automatically from endpoint invertibility of `H(b)`). -/
theorem signedFlow_congruenceClosed_eq_zero {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    {c : Chain (p :: tail)} (inv : PathInventory c)
    (U : SquareMatrix Canonical n)
    (endEq : c.lastPiece.eval c.lastPiece.stop = mul (mul (adjoint U) (p.eval p.start)) U) :
    inv.signedFlow = 0 := by
  have trivB := rightKernelTrivial_of_unitInverse inv.endClear.inverse.inverse.1 inv.endClear.inverse.inverse.2
  have trivCong : ∀ v, (∀ i, matrixVector (mul (mul (adjoint U) (p.eval p.start)) U) v i = 0) → ∀ i, v i = 0 := by
    intro v hZero
    apply trivB v
    intro i
    rw [endEq]
    exact hZero i
  obtain ⟨invU, unitU⟩ := unitInverseOfRightKernelTrivial U (rightKernelTrivial_factor_of_congruence trivCong)
  rw [inv.signedFlow_eq_inertia_diff]
  have hA := p.eval_hermitian c.headHermitian p.start
  have hCong : IsHermitian (mul (mul (adjoint U) (p.eval p.start)) U) := isHermitian_congruence hA U
  have hEq := signCounts_build_eq endEq (c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop) hCong
  have hSame := Diagonalization.signCounts_congruence hA invU unitU
    (Diagonalization.build (p.eval p.start) hA)
    (Diagonalization.build (mul (mul (adjoint U) (p.eval p.start)) U) hCong)
  rw [congrArg SignCounts.negative hEq, ← congrArg SignCounts.negative hSame]
  omega0

/-- Closed-loop vanishing for signed spectral flow: if `H(a) = H(b)`, then `inv.signedFlow = 0`. -/
theorem signedFlow_closed_eq_zero {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    {c : Chain (p :: tail)} (inv : PathInventory c)
    (closed : p.eval p.start = c.lastPiece.eval c.lastPiece.stop) :
    inv.signedFlow = 0 := by
  apply signedFlow_congruenceClosed_eq_zero inv (scaleIdentity 1)
  rw [adjoint_unit, Multiplication.unit_mul, Multiplication.mul_unit, closed]

/-- Congruence-closed vanishing for suspension winding (invertibility of `U` is derived automatically
from the terminal gap `gapB`). -/
theorem suspensionWinding_congruenceClosed_eq_zero {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    (c : Chain (p :: tail))
    (U : SquareMatrix Canonical n)
    (endEq : c.lastPiece.eval c.lastPiece.stop = mul (mul (adjoint U) (p.eval p.start)) U)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Gaussian.Norm.vector v ≤ Gaussian.Norm.vector (matrixVector (p.eval p.start) v))
    (gapB : ∀ v, gB * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (matrixVector (c.lastPiece.eval c.lastPiece.stop) v))
    (ε : Rational) (εPos : 0 < ε) :
    suspensionWinding c gA gB gAPos gBPos gapA gapB ε εPos = 0 := by
  have trivB := rightKernelTrivial_of_gap gBPos gapB
  have trivCong : ∀ v, (∀ i, matrixVector (mul (mul (adjoint U) (p.eval p.start)) U) v i = 0) → ∀ i, v i = 0 := by
    intro v hZero
    apply trivB v
    intro i
    rw [endEq]
    exact hZero i
  obtain ⟨invU, unitU⟩ := unitInverseOfRightKernelTrivial U (rightKernelTrivial_factor_of_congruence trivCong)
  rw [suspensionWinding_eq_inertia_diff c]
  have hA := p.eval_hermitian c.headHermitian p.start
  have hCong := isHermitian_congruence hA U
  have hEq := signCounts_build_eq endEq (c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop) hCong
  have hSame := Diagonalization.signCounts_congruence hA invU unitU
    (Diagonalization.build (p.eval p.start) hA)
    (Diagonalization.build _ hCong)
  rw [congrArg SignCounts.negative hEq, ← congrArg SignCounts.negative hSame]
  omega0

/-- Congruence-closed vanishing for the compared Laurent boundary index (accepting any nonzero-scalar
`ScaledInverse U` without pre-normalization). -/
theorem boundaryIndex_congruenceClosed_eq_zero {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    (c : Chain (p :: tail))
    (U : SquareMatrix Canonical n) (invU : ScaledInverse U) (nzU : invU.scalar ≠ 0)
    (endEq : c.lastPiece.eval c.lastPiece.stop = mul (mul (adjoint U) (p.eval p.start)) U) :
    (SuspensionLaurentModel.prepareOfClear c).boundaryIndex = 0 := by
  rw [SuspensionLaurentModel.boundaryIndex_eq_neg_signDiff, boolNegCount_diagSigns, boolNegCount_diagSigns]
  have hA := p.eval_hermitian c.headHermitian p.start
  have hCong := isHermitian_congruence hA U
  have hEq := signCounts_build_eq endEq (c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop) hCong
  have hSame := Diagonalization.signCounts_congruence hA (invU.normalize nzU) rfl
    (Diagonalization.build (p.eval p.start) hA)
    (Diagonalization.build _ hCong)
  rw [congrArg SignCounts.negative hEq, ← congrArg SignCounts.negative hSame]
  omega0

/-! ## 4. General 1D pointwise-invertible polynomial congruence invariance (`P* H P`) -/

/-- Entrywise polynomial conjugate transpose `P*` (conjugating coefficients and transposing indices). -/
@[expose] def polyAdjoint {n : Nat} (P : PolyMatrix n) : PolyMatrix n :=
  matrixOfFn fun r c => Conjugate.polynomial (P c r)

/-- Finite sum of `k` dense Gaussian polynomials. -/
@[expose] def polySumFin : {k : Nat} → (Fin k → DensePolynomial Canonical) → DensePolynomial Canonical
  | 0, _ => 0
  | _ + 1, f => f 0 + polySumFin fun i => f i.succ

/-- Evaluating `polySumFin f` at `z` equals `sumFin` of the pointwise evaluations. -/
private theorem eval_polySumFin : ∀ {k : Nat} (f : Fin k → DensePolynomial Canonical) (z : Canonical),
    (polySumFin f).eval z = sumFin (fun i => (f i).eval z)
  | 0, _, _ => rfl
  | _ + 1, f, z => by
      rw [sumFin_succ]
      change (f 0 + polySumFin fun i => f i.succ).eval z =
        (f 0).eval z + sumFin fun i => (f i.succ).eval z
      rw [DensePolynomial.eval_add, eval_polySumFin]

/-- Exact product of two polynomial matrices over `DensePolynomial Canonical`. -/
@[expose] def polyMatMul {n : Nat} (A B : PolyMatrix n) : PolyMatrix n :=
  matrixOfFn fun r c => polySumFin fun k : Fin n => A r k * B k c

/-- Polynomial Hermitian congruence `P* H P`. -/
@[expose] def polyCongruence {n : Nat} (P H : PolyMatrix n) : PolyMatrix n :=
  polyMatMul (polyMatMul (polyAdjoint P) H) P

/-- Evaluating `polyAdjoint P` at a real rational `t` gives `adjoint (evalMatrix ⟨t, 0⟩ P)`. -/
theorem eval_polyAdjoint {n : Nat} (P : PolyMatrix n) (t : Rational) :
    Evaluation.evalMatrix ⟨t, 0⟩ (polyAdjoint P) = adjoint (Evaluation.evalMatrix ⟨t, 0⟩ P) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [Evaluation.evalMatrix_apply, adjoint_apply, Evaluation.evalMatrix_apply]
  unfold polyAdjoint
  rw [matrixOfFn_apply, Conjugate.eval, conj_real_dot]
  rfl

/-- Evaluating `polyMatMul A B` at any `z : Canonical` gives the scalar matrix product. -/
theorem eval_polyMatMul {n : Nat} (A B : PolyMatrix n) (z : Canonical) :
    Evaluation.evalMatrix z (polyMatMul A B) =
      mul (Evaluation.evalMatrix z A) (Evaluation.evalMatrix z B) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [Evaluation.evalMatrix_apply, Multiplication.mul_apply]
  unfold polyMatMul
  rw [matrixOfFn_apply, eval_polySumFin]
  apply sumFin_congr
  intro k
  rw [DensePolynomial.eval_mul, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]

/-- Evaluating `polyCongruence P H` at a real rational `t` gives `P(t)* H(t) P(t)`. -/
theorem eval_polyCongruence {n : Nat} (P H : PolyMatrix n) (t : Rational) :
    Evaluation.evalMatrix ⟨t, 0⟩ (polyCongruence P H) =
      mul (mul (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ P)) (Evaluation.evalMatrix ⟨t, 0⟩ H))
        (Evaluation.evalMatrix ⟨t, 0⟩ P) := by
  unfold polyCongruence
  rw [eval_polyMatMul, eval_polyMatMul, eval_polyAdjoint]

/-- Apply a polynomial basis change `P` to a single `RawPiece n`: `t ↦ P(t)* H(t) P(t)`. -/
@[expose] def congruencePiece {n : Nat} (P : PolyMatrix n) (piece : RawPiece n) : RawPiece n where
  start := piece.start
  stop := piece.stop
  entries := polyCongruence P piece.entries

/-- Evaluating `congruencePiece P piece` at `t` gives `P(t)* (piece.eval t) P(t)`. -/
theorem congruencePiece_eval {n : Nat} (P : PolyMatrix n) (piece : RawPiece n) (t : Rational) :
    (congruencePiece P piece).eval t =
      mul (mul (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ P)) (piece.eval t))
        (Evaluation.evalMatrix ⟨t, 0⟩ P) :=
  eval_polyCongruence P piece.entries t

/-- `polyCongruence P H` preserves `CoefficientHermitian` for arbitrary `P : PolyMatrix n`. -/
theorem congruencePiece_hermitian {n : Nat} (P : PolyMatrix n) {piece : RawPiece n}
    (h : CoefficientHermitian piece) :
    CoefficientHermitian (congruencePiece P piece) := by
  intro r c
  apply gaussian_normalized_eq_of_eval_eq
    (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
  intro z
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, Conjugate.eval]
  have evalPolyAdj (Q : PolyMatrix n) (w : Canonical) :
      Evaluation.evalMatrix w (polyAdjoint Q) = adjoint (Evaluation.evalMatrix w.conj Q) := by
    apply SquareMatrix.matrix_ext
    intro i j
    rw [Evaluation.evalMatrix_apply, adjoint_apply, Evaluation.evalMatrix_apply]
    unfold polyAdjoint
    rw [matrixOfFn_apply, Conjugate.eval]
    rfl
  have evalHConj : Evaluation.evalMatrix z piece.entries =
      adjoint (Evaluation.evalMatrix z.conj piece.entries) := by
    apply SquareMatrix.matrix_ext
    intro i j
    rw [Evaluation.evalMatrix_apply, adjoint_apply, Evaluation.evalMatrix_apply]
    have he := congrArg (fun q : DensePolynomial Canonical => q.eval z) (h i j)
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, Conjugate.eval] at he
    exact he
  have hMat : Evaluation.evalMatrix z (polyCongruence P piece.entries) =
      adjoint (Evaluation.evalMatrix z.conj (polyCongruence P piece.entries)) := by
    have hcc : z.conj.conj = z := Gaussian.Basic.conj_conj z
    unfold polyCongruence
    rw [eval_polyMatMul, eval_polyMatMul, eval_polyMatMul, eval_polyMatMul,
      evalPolyAdj, evalPolyAdj, evalHConj,
      adjoint_mul, adjoint_mul, adjoint_adjoint, hcc, Multiplication.mul_assoc]
  have hRC := congrArg (fun M : SquareMatrix Canonical n => M r c) hMat
  rw [Evaluation.evalMatrix_apply, adjoint_apply, Evaluation.evalMatrix_apply] at hRC
  exact hRC

set_option genInjectivity false in
/-- Matching piecewise polynomial basis family `P_i` aligned with a piece list and agreeing at joins. -/
inductive CongruenceFamily {n : Nat} : List (RawPiece n) → List (PolyMatrix n) → Type where
  /-- Single piece paired with a single polynomial basis matrix. -/
  | single (p : RawPiece n) (P : PolyMatrix n) : CongruenceFamily [p] [P]
  /-- Adjacent pieces paired with basis matrices agreeing at the shared join parameter. -/
  | cons {p nxt : RawPiece n} {tail : List (RawPiece n)} {P Q : PolyMatrix n} {rest : List (PolyMatrix n)}
      (joinBasis : Evaluation.evalMatrix ⟨p.stop, 0⟩ P = Evaluation.evalMatrix ⟨nxt.start, 0⟩ Q)
      (tailFam : CongruenceFamily (nxt :: tail) (Q :: rest)) :
      CongruenceFamily (p :: nxt :: tail) (P :: Q :: rest)

constructive_injectivity CongruenceFamily

/-- Apply a matching list of polynomial basis matrices entrywise to a piece list. -/
@[expose] def zipCongruence {n : Nat} : List (RawPiece n) → List (PolyMatrix n) → List (RawPiece n)
  | p :: ps, P :: Ps => congruencePiece P p :: zipCongruence ps Ps
  | _, _ => []

/-- Last polynomial basis matrix of a nonempty list. -/
@[expose] def lastBasis {n : Nat} : (P : PolyMatrix n) → List (PolyMatrix n) → PolyMatrix n
  | P, [] => P
  | _, Q :: rest => lastBasis Q rest

/-- Transform a checked Hermitian chain by a matching piecewise polynomial congruence `P* H P`. -/
@[expose] def congruenceChain {n : Nat} :
    {ps : List (RawPiece n)} → {Ps : List (PolyMatrix n)} →
    Chain ps → CongruenceFamily ps Ps → Chain (zipCongruence ps Ps)
  | [p], [P], .single ord h, .single _ _ =>
      .single ord (congruencePiece_hermitian P h)
  | p :: nxt :: tail, P :: Q :: rest, .cons ord h b e restChain, .cons joinBasis tailFam =>
      .cons ord (congruencePiece_hermitian P h) b
        (fun r c => by
          change ((congruencePiece P p).eval p.stop) r c = ((congruencePiece Q nxt).eval nxt.start) r c
          rw [congruencePiece_eval, congruencePiece_eval, joinBasis]
          have hMat : p.eval p.stop = nxt.eval nxt.start := SquareMatrix.matrix_ext e
          rw [hMat])
        (congruenceChain restChain tailFam)

/-- The last piece of `congruenceChain c fam` is `congruencePiece (lastBasis P Ps) c.lastPiece`. -/
theorem congruenceChain_lastPiece {n : Nat} :
    {p : RawPiece n} → {tail : List (RawPiece n)} → {P : PolyMatrix n} → {Ps : List (PolyMatrix n)} →
    (c : Chain (p :: tail)) → (fam : CongruenceFamily (p :: tail) (P :: Ps)) →
    (congruenceChain c fam).lastPiece = congruencePiece (lastBasis P Ps) c.lastPiece
  | _, [], _, [], .single _ _, .single _ _ => rfl
  | _, _ :: _, _, _ :: _, .cons _ _ _ _ restChain, .cons _ tailFam =>
      congruenceChain_lastPiece restChain tailFam

/-- Helper: endpoint inertia difference is invariant under general 1D endpoint-invertible congruence. -/
private theorem congruence_inertia_diff {n : Nat}
    {p : RawPiece n} {tail : List (RawPiece n)} {P : PolyMatrix n} {Ps : List (PolyMatrix n)}
    (c : Chain (p :: tail)) (fam : CongruenceFamily (p :: tail) (P :: Ps))
    (invStart : ScaledInverse (Evaluation.evalMatrix ⟨p.start, 0⟩ P)) (nzStart : invStart.scalar ≠ 0)
    (invEnd : ScaledInverse (Evaluation.evalMatrix ⟨c.lastPiece.stop, 0⟩ (lastBasis P Ps)))
    (nzEnd : invEnd.scalar ≠ 0) :
    ((Diagonalization.build ((congruencePiece P p).eval (congruencePiece P p).start)
        ((congruencePiece P p).eval_hermitian (congruenceChain c fam).headHermitian
          (congruencePiece P p).start)).signCounts.negative : Int) -
      ((Diagonalization.build ((congruenceChain c fam).lastPiece.eval (congruenceChain c fam).lastPiece.stop)
        ((congruenceChain c fam).lastPiece.eval_hermitian (congruenceChain c fam).lastHermitian
          (congruenceChain c fam).lastPiece.stop)).signCounts.negative : Int) =
    ((Diagonalization.build (p.eval p.start)
        (p.eval_hermitian c.headHermitian p.start)).signCounts.negative : Int) -
      ((Diagonalization.build (c.lastPiece.eval c.lastPiece.stop)
        (c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop)).signCounts.negative : Int) := by
  have hA := p.eval_hermitian c.headHermitian p.start
  have hB := c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop
  have hStartEv : (congruencePiece P p).eval (congruencePiece P p).start =
      mul (mul (adjoint (Evaluation.evalMatrix ⟨p.start, 0⟩ P)) (p.eval p.start))
        (Evaluation.evalMatrix ⟨p.start, 0⟩ P) := congruencePiece_eval P p p.start
  have hStartEq := signCounts_build_eq hStartEv
    ((congruencePiece P p).eval_hermitian (congruenceChain c fam).headHermitian (congruencePiece P p).start)
    (isHermitian_congruence hA _)
  have hStartCong := Diagonalization.signCounts_congruence hA (invStart.normalize nzStart) rfl
    (Diagonalization.build (p.eval p.start) hA)
    (Diagonalization.build _ (isHermitian_congruence hA _))
  have hLastEq := congruenceChain_lastPiece c fam
  have hEndEv : (congruenceChain c fam).lastPiece.eval (congruenceChain c fam).lastPiece.stop =
      mul (mul (adjoint (Evaluation.evalMatrix ⟨c.lastPiece.stop, 0⟩ (lastBasis P Ps)))
        (c.lastPiece.eval c.lastPiece.stop))
        (Evaluation.evalMatrix ⟨c.lastPiece.stop, 0⟩ (lastBasis P Ps)) := by
    rw [hLastEq]
    exact congruencePiece_eval (lastBasis P Ps) c.lastPiece c.lastPiece.stop
  have hEndEq := signCounts_build_eq hEndEv
    ((congruenceChain c fam).lastPiece.eval_hermitian (congruenceChain c fam).lastHermitian
      (congruenceChain c fam).lastPiece.stop)
    (isHermitian_congruence hB _)
  have hEndCong := Diagonalization.signCounts_congruence hB (invEnd.normalize nzEnd) rfl
    (Diagonalization.build (c.lastPiece.eval c.lastPiece.stop) hB)
    (Diagonalization.build _ (isHermitian_congruence hB _))
  rw [congrArg SignCounts.negative hStartEq, ← congrArg SignCounts.negative hStartCong,
    congrArg SignCounts.negative hEndEq, ← congrArg SignCounts.negative hEndCong]

/-- General 1D polynomial congruence invariance of signed spectral flow:
`signedFlow (P* H P) = signedFlow H` (endpoint invertibility of `P` is derived automatically from `invCong`). -/
theorem signedFlow_congruence {n : Nat}
    {p : RawPiece n} {tail : List (RawPiece n)} {P : PolyMatrix n} {Ps : List (PolyMatrix n)}
    {c : Chain (p :: tail)} (fam : CongruenceFamily (p :: tail) (P :: Ps))
    (inv : PathInventory c) (invCong : PathInventory (congruenceChain c fam)) :
    invCong.signedFlow = inv.signedFlow := by
  have trivStart0 := rightKernelTrivial_of_unitInverse
    invCong.startClear.inverse.inverse.1 invCong.startClear.inverse.inverse.2
  have trivStartCong : ∀ v, (∀ i, matrixVector (mul (mul (adjoint (Evaluation.evalMatrix ⟨p.start, 0⟩ P))
      (p.eval p.start)) (Evaluation.evalMatrix ⟨p.start, 0⟩ P)) v i = 0) → ∀ i, v i = 0 := by
    intro v hZero
    apply trivStart0 v
    intro i
    change matrixVector ((congruencePiece P p).eval p.start) v i = 0
    rw [congruencePiece_eval]
    exact hZero i
  obtain ⟨invStart, unitStart⟩ := unitInverseOfRightKernelTrivial (Evaluation.evalMatrix ⟨p.start, 0⟩ P)
    (rightKernelTrivial_factor_of_congruence trivStartCong)
  have trivEnd0 := rightKernelTrivial_of_unitInverse
    invCong.endClear.inverse.inverse.1 invCong.endClear.inverse.inverse.2
  have hLastEq := congruenceChain_lastPiece c fam
  have trivEndCong : ∀ v, (∀ i, matrixVector (mul (mul (adjoint (Evaluation.evalMatrix ⟨c.lastPiece.stop, 0⟩
      (lastBasis P Ps))) (c.lastPiece.eval c.lastPiece.stop))
      (Evaluation.evalMatrix ⟨c.lastPiece.stop, 0⟩ (lastBasis P Ps))) v i = 0) → ∀ i, v i = 0 := by
    intro v hZero
    apply trivEnd0 v
    intro i
    have hEv : (congruenceChain c fam).lastPiece.eval (congruenceChain c fam).lastPiece.stop =
        mul (mul (adjoint (Evaluation.evalMatrix ⟨c.lastPiece.stop, 0⟩ (lastBasis P Ps)))
          (c.lastPiece.eval c.lastPiece.stop))
          (Evaluation.evalMatrix ⟨c.lastPiece.stop, 0⟩ (lastBasis P Ps)) := by
      rw [hLastEq]
      exact congruencePiece_eval (lastBasis P Ps) c.lastPiece c.lastPiece.stop
    exact (congrArg (fun M => matrixVector M v i) hEv).trans (hZero i)
  obtain ⟨invEnd, unitEnd⟩ := unitInverseOfRightKernelTrivial
    (Evaluation.evalMatrix ⟨c.lastPiece.stop, 0⟩ (lastBasis P Ps))
    (rightKernelTrivial_factor_of_congruence trivEndCong)
  rw [invCong.signedFlow_eq_inertia_diff, inv.signedFlow_eq_inertia_diff]
  exact congruence_inertia_diff c fam invStart (by rw [unitStart]; decide) invEnd (by rw [unitEnd]; decide)

/-- General 1D polynomial congruence invariance of independent rectangular suspension winding
(endpoint invertibility of `P` is derived automatically from `gapAC` and `gapBC`). -/
theorem suspensionWinding_congruence {n : Nat}
    {p : RawPiece n} {tail : List (RawPiece n)} {P : PolyMatrix n} {Ps : List (PolyMatrix n)}
    (c : Chain (p :: tail)) (fam : CongruenceFamily (p :: tail) (P :: Ps))
    (gA gB gAC gBC : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB) (gACPos : 0 < gAC) (gBCPos : 0 < gBC)
    (gapA : ∀ v, gA * Gaussian.Norm.vector v ≤ Gaussian.Norm.vector (matrixVector (p.eval p.start) v))
    (gapB : ∀ v, gB * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (matrixVector (c.lastPiece.eval c.lastPiece.stop) v))
    (gapAC : ∀ v, gAC * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (matrixVector ((congruencePiece P p).eval (congruencePiece P p).start) v))
    (gapBC : ∀ v, gBC * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (matrixVector ((congruenceChain c fam).lastPiece.eval
        (congruenceChain c fam).lastPiece.stop) v))
    (ε1 ε2 : Rational) (ε1Pos : 0 < ε1) (ε2Pos : 0 < ε2) :
    suspensionWinding (congruenceChain c fam) gAC gBC gACPos gBCPos gapAC gapBC ε2 ε2Pos =
      suspensionWinding c gA gB gAPos gBPos gapA gapB ε1 ε1Pos := by
  have trivStart0 := rightKernelTrivial_of_gap gACPos gapAC
  have trivStartCong : ∀ v, (∀ i, matrixVector (mul (mul (adjoint (Evaluation.evalMatrix ⟨p.start, 0⟩ P))
      (p.eval p.start)) (Evaluation.evalMatrix ⟨p.start, 0⟩ P)) v i = 0) → ∀ i, v i = 0 := by
    intro v hZero
    apply trivStart0 v
    intro i
    change matrixVector ((congruencePiece P p).eval p.start) v i = 0
    rw [congruencePiece_eval]
    exact hZero i
  obtain ⟨invStart, unitStart⟩ := unitInverseOfRightKernelTrivial (Evaluation.evalMatrix ⟨p.start, 0⟩ P)
    (rightKernelTrivial_factor_of_congruence trivStartCong)
  have trivEnd0 := rightKernelTrivial_of_gap gBCPos gapBC
  have hLastEq := congruenceChain_lastPiece c fam
  have trivEndCong : ∀ v, (∀ i, matrixVector (mul (mul (adjoint (Evaluation.evalMatrix ⟨c.lastPiece.stop, 0⟩
      (lastBasis P Ps))) (c.lastPiece.eval c.lastPiece.stop))
      (Evaluation.evalMatrix ⟨c.lastPiece.stop, 0⟩ (lastBasis P Ps))) v i = 0) → ∀ i, v i = 0 := by
    intro v hZero
    apply trivEnd0 v
    intro i
    have hEv : (congruenceChain c fam).lastPiece.eval (congruenceChain c fam).lastPiece.stop =
        mul (mul (adjoint (Evaluation.evalMatrix ⟨c.lastPiece.stop, 0⟩ (lastBasis P Ps)))
          (c.lastPiece.eval c.lastPiece.stop))
          (Evaluation.evalMatrix ⟨c.lastPiece.stop, 0⟩ (lastBasis P Ps)) := by
      rw [hLastEq]
      exact congruencePiece_eval (lastBasis P Ps) c.lastPiece c.lastPiece.stop
    exact (congrArg (fun M => matrixVector M v i) hEv).trans (hZero i)
  obtain ⟨invEnd, unitEnd⟩ := unitInverseOfRightKernelTrivial
    (Evaluation.evalMatrix ⟨c.lastPiece.stop, 0⟩ (lastBasis P Ps))
    (rightKernelTrivial_factor_of_congruence trivEndCong)
  have hC := suspensionWinding_eq_inertia_diff (piece := congruencePiece P p) (tail := zipCongruence tail Ps)
    (congruenceChain c fam) gAC gBC gACPos gBCPos gapAC gapBC ε2 ε2Pos
  have h0 := suspensionWinding_eq_inertia_diff c gA gB gAPos gBPos gapA gapB ε1 ε1Pos
  exact hC.trans ((congruence_inertia_diff c fam invStart (by rw [unitStart]; decide)
    invEnd (by rw [unitEnd]; decide)).trans h0.symm)

/-- General 1D polynomial congruence invariance of the compared Laurent boundary index
(accepting any nonzero-scalar endpoint `ScaledInverse`s without pre-normalization). -/
theorem boundaryIndex_congruence {n : Nat}
    {p : RawPiece n} {tail : List (RawPiece n)} {P : PolyMatrix n} {Ps : List (PolyMatrix n)}
    (c : Chain (p :: tail)) (fam : CongruenceFamily (p :: tail) (P :: Ps))
    (invStart : ScaledInverse (Evaluation.evalMatrix ⟨p.start, 0⟩ P)) (nzStart : invStart.scalar ≠ 0)
    (invEnd : ScaledInverse (Evaluation.evalMatrix ⟨c.lastPiece.stop, 0⟩ (lastBasis P Ps)))
    (nzEnd : invEnd.scalar ≠ 0) :
    (SuspensionLaurentModel.prepareOfClear (congruenceChain c fam)).boundaryIndex =
      (SuspensionLaurentModel.prepareOfClear c).boundaryIndex := by
  rw [SuspensionLaurentModel.boundaryIndex_eq_neg_signDiff,
    SuspensionLaurentModel.boundaryIndex_eq_neg_signDiff,
    boolNegCount_diagSigns, boolNegCount_diagSigns, boolNegCount_diagSigns, boolNegCount_diagSigns]
  have h := congruence_inertia_diff c fam invStart nzStart invEnd nzEnd
  change -((Diagonalization.build ((congruencePiece P p).eval (congruencePiece P p).start) _).signCounts.negative -
      (Diagonalization.build ((congruenceChain c fam).lastPiece.eval
        (congruenceChain c fam).lastPiece.stop) _).signCounts.negative : Int) = _
  rw [h]

/-- Construct the quadratic-in-`u` 2D `RawDeformationCell` representing the affine basis congruence
`P(u, t)* H(t) P(u, t)` where `P(u, t) = P₀(t) + u * P₁(t)` on `u ∈ [uStart, uStop]`. -/
@[expose] def affineCongruenceDeformationCell {n : Nat} (uStart uStop : Rational)
    (piece : RawPiece n) (P0 P1 : PolyMatrix n) : RawDeformationCell n where
  uStart := uStart
  uStop := uStop
  tStart := piece.start
  tStop := piece.stop
  uCoeffs :=
    [ polyCongruence P1 piece.entries,
      matrixOfFn fun r c =>
        polyMatMul (polyMatMul (polyAdjoint P0) piece.entries) P1 r c +
          polyMatMul (polyMatMul (polyAdjoint P1) piece.entries) P0 r c,
      polyCongruence P0 piece.entries ]

/-- Lift a single-piece affine congruence homotopy `P(u, t) = P₀(t) + u * P₁(t)` into a 2D `RawDeformation`. -/
@[expose] def affineCongruenceDeformation {n : Nat} (uStart uStop : Rational)
    (piece : RawPiece n) (P0 P1 : PolyMatrix n) : RawDeformation n :=
  RawDeformation.singleCell (affineCongruenceDeformationCell uStart uStop piece P0 P1)

/-- Evaluating `affineCongruenceDeformationCell` at any `u` and `t` yields
`(P₀(t) + u P₁(t))* H(t) (P₀(t) + u P₁(t))`. -/
theorem affineCongruenceDeformationCell_eval {n : Nat} (uStart uStop : Rational)
    (piece : RawPiece n) (P0 P1 : PolyMatrix n) (u t : Rational) :
    ((affineCongruenceDeformationCell uStart uStop piece P0 P1).evalSlice u).eval t =
      let Pu := SquareMatrix.Arithmetic.add (Evaluation.evalMatrix ⟨t, 0⟩ P0)
        (SquareMatrix.Arithmetic.scale ⟨u, 0⟩ (Evaluation.evalMatrix ⟨t, 0⟩ P1))
      mul (mul (adjoint Pu) (piece.eval t)) Pu := by
  let A0 := Evaluation.evalMatrix ⟨t, 0⟩ P0
  let A1 := Evaluation.evalMatrix ⟨t, 0⟩ P1
  let H := piece.eval t
  let uC : Canonical := ⟨u, 0⟩
  let Pu := SquareMatrix.Arithmetic.add A0 (SquareMatrix.Arithmetic.scale uC A1)
  have hAdj : adjoint Pu =
      SquareMatrix.Arithmetic.add (adjoint A0) (SquareMatrix.Arithmetic.scale uC (adjoint A1)) := by
    apply SquareMatrix.matrix_ext
    intro r c
    rw [adjoint_apply, SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
      SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply,
      Gaussian.Basic.conj_add, Gaussian.Basic.conj_mul, conj_real, adjoint_apply, adjoint_apply]
  have hExpand : mul (mul (adjoint Pu) H) Pu =
      SquareMatrix.Arithmetic.add
        (SquareMatrix.Arithmetic.add
          (SquareMatrix.Arithmetic.scale (uC * uC) (mul (mul (adjoint A1) H) A1))
          (SquareMatrix.Arithmetic.scale uC
            (SquareMatrix.Arithmetic.add (mul (mul (adjoint A0) H) A1) (mul (mul (adjoint A1) H) A0))))
        (mul (mul (adjoint A0) H) A0) := by
    rw [hAdj, SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.scale_mul]
    rw [SquareMatrix.Arithmetic.mul_add, SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.add_mul]
    rw [SquareMatrix.Arithmetic.mul_scale, SquareMatrix.Arithmetic.mul_scale,
      SquareMatrix.Arithmetic.scale_mul, SquareMatrix.Arithmetic.scale_mul]
    apply SquareMatrix.matrix_ext
    intro r c
    simp only [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.scale_apply]
    ring1
  rw [hExpand]
  apply SquareMatrix.matrix_ext
  intro r c
  rw [RawPiece.eval, Evaluation.evalMatrix_apply]
  unfold affineCongruenceDeformationCell RawDeformationCell.evalSlice evalPolyMatrixList
  dsimp only [List.foldl]
  have step1 (M : PolyMatrix n) :
      ((matrixOfFn fun i j =>
        (matrixOfFn (n := n) fun _ _ => (0 : DensePolynomial Canonical)) i j *
          DensePolynomial.constant uC + M i j) r c).eval ⟨t, 0⟩ =
      (M r c).eval ⟨t, 0⟩ := by
    rw [matrixOfFn_apply, DensePolynomial.eval_add, DensePolynomial.eval_mul, matrixOfFn_apply]
    change (0 : Canonical) * _ + _ = _
    ring1
  rw [matrixOfFn_apply, DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_constant,
    matrixOfFn_apply, DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_constant,
    step1]
  have hC1 : (polyCongruence P1 piece.entries r c).eval ⟨t, 0⟩ = mul (mul (adjoint A1) H) A1 r c := by
    have h := congrArg (fun M : SquareMatrix Canonical n => M r c) (eval_polyCongruence P1 piece.entries t)
    rw [Evaluation.evalMatrix_apply] at h
    exact h
  have hC0 : (polyCongruence P0 piece.entries r c).eval ⟨t, 0⟩ = mul (mul (adjoint A0) H) A0 r c := by
    have h := congrArg (fun M : SquareMatrix Canonical n => M r c) (eval_polyCongruence P0 piece.entries t)
    rw [Evaluation.evalMatrix_apply] at h
    exact h
  have hMid : ((matrixOfFn fun i j =>
      polyMatMul (polyMatMul (polyAdjoint P0) piece.entries) P1 i j +
        polyMatMul (polyMatMul (polyAdjoint P1) piece.entries) P0 i j) r c).eval ⟨t, 0⟩ =
      (mul (mul (adjoint A0) H) A1 r c) + (mul (mul (adjoint A1) H) A0 r c) := by
    rw [matrixOfFn_apply, DensePolynomial.eval_add]
    have h1 := congrArg (fun M : SquareMatrix Canonical n => M r c)
      (by rw [eval_polyMatMul, eval_polyMatMul, eval_polyAdjoint]; rfl :
        Evaluation.evalMatrix ⟨t, 0⟩ (polyMatMul (polyMatMul (polyAdjoint P0) piece.entries) P1) =
          mul (mul (adjoint A0) H) A1)
    have h2 := congrArg (fun M : SquareMatrix Canonical n => M r c)
      (by rw [eval_polyMatMul, eval_polyMatMul, eval_polyAdjoint]; rfl :
        Evaluation.evalMatrix ⟨t, 0⟩ (polyMatMul (polyMatMul (polyAdjoint P1) piece.entries) P0) =
          mul (mul (adjoint A1) H) A0)
    rw [Evaluation.evalMatrix_apply] at h1 h2
    rw [h1, h2]
  rw [hC1, hC0, hMid]
  simp only [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.scale_apply]
  ring1

/-! ## 5. Constructive Hermitian Loewner order and Weyl monotonicity -/

/-- Constructive Hermitian Loewner order `A ⪯ B`: the quadratic form of `B - A` has nonnegative real part
on every finite Gaussian vector. -/
@[expose] def LoewnerLe {n : Nat} (A B : SquareMatrix Canonical n) : Prop :=
  ∀ v : Data.Vector Canonical n,
    (0 : Rational) ≤ (quadraticForm (SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A)) v).re

/-- Quadratic form distributes over entrywise addition of matrices. -/
theorem quadraticForm_add {n : Nat} (A B : SquareMatrix Canonical n) (v : Data.Vector Canonical n) :
    quadraticForm (SquareMatrix.Arithmetic.add A B) v = quadraticForm A v + quadraticForm B v := by
  unfold quadraticForm Vector.Dot.dot
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  rw [matrixVector_apply, matrixVector_apply, matrixVector_apply]
  have hMul : sumFin (fun j => SquareMatrix.Arithmetic.add A B i j * v j) =
      sumFin (fun j => A i j * v j) + sumFin (fun j => B i j * v j) := by
    rw [← sumFin_add]
    apply sumFin_congr
    intro j
    rw [SquareMatrix.Arithmetic.add_apply]
    ring1
  rw [hMul]
  ring1

/-- Quadratic form commutes with entrywise negation of matrices. -/
theorem quadraticForm_neg {n : Nat} (A : SquareMatrix Canonical n) (v : Data.Vector Canonical n) :
    quadraticForm (SquareMatrix.Arithmetic.neg A) v = -(quadraticForm A v) := by
  unfold quadraticForm Vector.Dot.dot
  rw [← sumFin_neg]
  apply sumFin_congr
  intro i
  rw [matrixVector_apply, matrixVector_apply]
  have hNeg : sumFin (fun j => SquareMatrix.Arithmetic.neg A i j * v j) =
      -(sumFin fun j => A i j * v j) := by
    rw [← sumFin_neg]
    apply sumFin_congr
    intro j
    rw [SquareMatrix.Arithmetic.neg_apply]
    ring1
  rw [hNeg]
  ring1

/-- `LoewnerLe A B` is equivalent to `∀ v, (quadraticForm A v).re ≤ (quadraticForm B v).re`. -/
theorem loewnerLe_iff_quadraticForm_le {n : Nat} (A B : SquareMatrix Canonical n) :
    LoewnerLe A B ↔ ∀ v : Data.Vector Canonical n, (quadraticForm A v).re ≤ (quadraticForm B v).re := by
  constructor
  · intro h v
    have hv := h v
    rw [quadraticForm_add, quadraticForm_neg] at hv
    have hEq : (quadraticForm B v + -(quadraticForm A v)).re =
        (quadraticForm B v).re - (quadraticForm A v).re := by
      rw [Gaussian.Basic.add_re, Gaussian.Basic.neg_re]; ring1
    rw [hEq] at hv
    exact le_of_sub_nonneg_direct hv
  · intro h v
    rw [quadraticForm_add, quadraticForm_neg]
    have hEq : (quadraticForm B v + -(quadraticForm A v)).re =
        (quadraticForm B v).re - (quadraticForm A v).re := by
      rw [Gaussian.Basic.add_re, Gaussian.Basic.neg_re]; ring1
    rw [hEq]
    exact sub_nonneg_direct (h v)

/-- Helper: if `(SignCounts.ofFamily f).negative = 0`, then every entry `f i` is nonnegative. -/
private theorem ofFamily_nonneg_of_negative_zero {n : Nat} (f : Fin n → Rational)
    (hZero : (SignCounts.ofFamily f).negative = 0) (i : Fin n) : 0 ≤ f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      refine Fin.cases_induction ?_ (fun i' => ?_) i
      · by_cases hNeg : f 0 < 0
        · change (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).negative = 0 at hZero
          rw [ite_eq_left hNeg] at hZero
          exact (Nat.succ_ne_zero _ hZero).elim
        · exact nonneg_of_not_lt_zero hNeg
      · apply ih (fun j => f j.succ) _ i'
        change (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).negative = 0 at hZero
        by_cases hNeg : f 0 < 0
        · rw [ite_eq_left hNeg] at hZero; exact (Nat.succ_ne_zero _ hZero).elim
        · rw [ite_eq_right hNeg] at hZero
          by_cases hPos : 0 < f 0
          · rw [ite_eq_left hPos] at hZero; exact hZero
          · rw [ite_eq_right hPos] at hZero; exact hZero

/-- Constructive equivalence: `LoewnerLe A B` holds if and only if the Hermitian diagonalization of `B - A`
has zero negative inertia. -/
theorem loewnerLe_iff_negInertia_zero {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) :
    LoewnerLe A B ↔
      (Diagonalization.build (SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A))
        (isHermitian_sub hB hA)).signCounts.negative = 0 := by
  let D := SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A)
  let hD := isHermitian_sub hB hA
  let diag := Diagonalization.build D hD
  constructor
  · intro hLe
    by_cases hNeg0 : diag.signCounts.negative = 0
    · exact hNeg0
    · let negIdx : Fin n → Nat := fun i => if (diag.diagonal i i).re < 0 then 1 else 0
      cases Matrix.Pivot.scanRow negIdx with
      | zero allZero =>
          have allNonneg : ∀ i : Fin n, 0 ≤ (diag.diagonal i i).re := by
            intro i
            by_cases hLt : (diag.diagonal i i).re < 0
            · have hz := allZero i
              change (if (diag.diagonal i i).re < 0 then (1 : Nat) else 0) = 0 at hz
              rw [ite_eq_left hLt] at hz
              exact Nat.noConfusion hz
            · exact nonneg_of_not_lt_zero hLt
          have auxZero : ∀ {k : Nat} (f : Fin k → Rational),
              (∀ j, 0 ≤ f j) → (SignCounts.ofFamily f).negative = 0 := by
            intro k f hNon
            induction k with
            | zero => rfl
            | succ k ih =>
                change (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).negative = 0
                have hNotNeg : ¬ f 0 < 0 := not_lt_of_ge (hNon 0)
                rw [ite_eq_right hNotNeg]
                by_cases hPos : 0 < f 0
                · rw [ite_eq_left hPos]; exact ih (fun j => f j.succ) (fun j => hNon j.succ)
                · rw [ite_eq_right hPos]; exact ih (fun j => f j.succ) (fun j => hNon j.succ)
          exact (hNeg0 (auxZero (fun i => (diag.diagonal i i).re) allNonneg)).elim
      | found idx hNz =>
          have hLt : (diag.diagonal idx idx).re < 0 := by
            by_cases h : (diag.diagonal idx idx).re < 0
            · exact h
            · exact (hNz (by
                change (if (diag.diagonal idx idx).re < 0 then (1 : Nat) else 0) = 0
                rw [ite_eq_right h])).elim
          let e : Data.Vector Canonical n := vectorOfFn fun j => if j = idx then 1 else 0
          let v : Data.Vector Canonical n := matrixVector diag.basis e
          have hQuad : quadraticForm D v = quadraticForm diag.diagonal e := by
            dsimp only [v]
            rw [← quadraticForm_congruence, diag.congruence]
          have hSupp : ∀ j, (diag.diagonal j j).re ≤ 0 ∨ e j = 0 := by
            intro j
            by_cases h : j = idx
            · subst h; exact Or.inl hLt.le
            · right; dsimp only [e]; rw [vectorOfFn_apply, ite_eq_right h]
          have hEnz : e idx ≠ 0 := by
            dsimp only [e]; rw [vectorOfFn_apply, ite_eq_left rfl]; decide
          have hNegQ : (quadraticForm D v).re < 0 := by
            rw [hQuad]
            exact quadraticForm_diagonal_neg_support diag.diagonal_valid (diag.diagonal_entry_im_zero hD) e
              hSupp idx hLt hEnz
          exact (not_lt_of_ge (hLe v) hNegQ).elim
  · intro hZero v
    have hNonneg : ∀ i : Fin n, 0 ≤ (diag.diagonal i i).re :=
      ofFamily_nonneg_of_negative_zero (fun i => (diag.diagonal i i).re) hZero
    let u := matrixVector diag.basisInverse.inverse v
    have hQuad : quadraticForm D v = quadraticForm diag.diagonal u := by
      have hInv := diag.inverse_congruence
      conv_lhs => rw [← hInv]
      exact quadraticForm_congruence diag.diagonal diag.basisInverse.inverse v
    rw [hQuad]
    exact quadraticForm_diagonal_nonneg diag.diagonal_valid (diag.diagonal_entry_im_zero hD) hNonneg u

/-- Weyl positive-inertia monotonicity under the Hermitian Loewner order:
if `A ⪯ B`, then `posInertia A ≤ posInertia B`. -/
theorem posInertia_mono_of_loewnerLe {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (hLe : LoewnerLe A B) :
    (Diagonalization.build A hA).signCounts.positive ≤
      (Diagonalization.build B hB).signCounts.positive := by
  let dA := Diagonalization.build A hA
  let dB := Diagonalization.build B hB
  let fA : Fin n → Rational := fun i => (dA.diagonal i i).re
  let fB : Fin n → Rational := fun i => (dB.diagonal i i).re
  by_cases hBound : dA.signCounts.positive ≤ dB.signCounts.positive
  · exact hBound
  · have hWide : dB.signCounts.positive < dA.signCounts.positive := Nat.lt_of_not_ge hBound
    let embA : Rectangular Canonical n dA.signCounts.positive := SignCounts.positiveEmbedding fA
    let projB : Rectangular Canonical dB.signCounts.positive n := SignCounts.positiveProjection fB
    let basis := mul dB.basisInverse.inverse dA.basis
    let composite := Rectangular.mul projB (Rectangular.mul basis embA)
    let coords := NormalForm.computeWideKernel composite hWide
    have coordsNz : coords ≠ vectorOfFn (fun _ => 0) :=
      NormalForm.computeWideKernel_ne_zero composite hWide (by decide +kernel)
    let u := Rectangular.apply embA coords
    have uNz : u ≠ vectorOfFn (fun _ => 0) := by
      intro h0
      apply coordsNz
      apply SignCounts.positiveEmbedding_injective fA
      exact h0.trans (Rectangular.apply_zero embA).symm
    let v := matrixVector dA.basis u
    let w := matrixVector dB.basisInverse.inverse v
    have wEq : w = matrixVector basis u := by
      dsimp only [w, v, basis]
      rw [matrixVector_mul]
    have hKer := NormalForm.matrix_computeWideKernel composite hWide
    change Rectangular.apply (Rectangular.mul projB (Rectangular.mul basis embA)) coords = _ at hKer
    rw [Rectangular.apply_mul, Rectangular.apply_mul, ← matrixVector_eq_rectangular] at hKer
    change Rectangular.apply projB (matrixVector basis u) = _ at hKer
    rw [← wEq] at hKer
    have wSupp := SignCounts.positiveProjection_kernel_support fB w hKer
    have hQuadB : (quadraticForm B v).re ≤ 0 := by
      have hInvB := dB.inverse_congruence
      have hEqB : quadraticForm B v = quadraticForm dB.diagonal w := by
        conv_lhs => rw [← hInvB]
        exact quadraticForm_congruence dB.diagonal dB.basisInverse.inverse v
      rw [hEqB]
      exact quadraticForm_diagonal_nonpos_support dB.diagonal_valid (dB.diagonal_entry_im_zero hB) w wSupp
    cases Matrix.Pivot.scanRow (fun i => u i) with
    | zero allZero =>
        exact (uNz (vector_ext fun i => by rw [vectorOfFn_apply]; exact allZero i)).elim
    | found idx hIdxNz =>
        have hPosIdx : 0 < (dA.diagonal idx idx).re := by
          cases SignCounts.positiveEmbedding_support fA coords idx with
          | inl hp => exact hp
          | inr hz => exact (hIdxNz hz).elim
        have uSupp : ∀ i, 0 ≤ (dA.diagonal i i).re ∨ u i = 0 := by
          intro i
          cases SignCounts.positiveEmbedding_support fA coords i with
          | inl hp => exact Or.inl hp.le
          | inr hz => exact Or.inr hz
        have hQuadA : 0 < (quadraticForm A v).re := by
          have hEqA : quadraticForm A v = quadraticForm dA.diagonal u := by
            dsimp only [v]
            rw [← quadraticForm_congruence, dA.congruence]
          rw [hEqA]
          exact quadraticForm_diagonal_pos_support dA.diagonal_valid (dA.diagonal_entry_im_zero hA) u uSupp
            idx hPosIdx hIdxNz
        have hOrder := (loewnerLe_iff_quadraticForm_le A B).mp hLe v
        exact (not_lt_of_ge (hOrder.trans hQuadB) hQuadA).elim

/-- Weyl negative-inertia antitonicity under the Hermitian Loewner order:
if `A ⪯ B`, then `negInertia B ≤ negInertia A`. -/
theorem negInertia_anti_of_loewnerLe {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (hLe : LoewnerLe A B) :
    (Diagonalization.build B hB).signCounts.negative ≤
      (Diagonalization.build A hA).signCounts.negative := by
  let negA := SquareMatrix.Arithmetic.scale (⟨-1, 0⟩ : Canonical) A
  let negB := SquareMatrix.Arithmetic.scale (⟨-1, 0⟩ : Canonical) B
  have hNegA := isHermitian_scale_real hA (-1)
  have hNegB := isHermitian_scale_real hB (-1)
  have hScaleNeg (M : SquareMatrix Canonical n) :
      SquareMatrix.Arithmetic.scale (⟨-1, 0⟩ : Canonical) M = SquareMatrix.Arithmetic.neg M := by
    apply SquareMatrix.matrix_ext
    intro r c
    rw [SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.neg_apply]
    have hM1 : (⟨-1, 0⟩ : Canonical) = -1 := by decide +kernel
    rw [hM1]; ring1
  have hNegLe : LoewnerLe negB negA :=
    (loewnerLe_iff_quadraticForm_le negB negA).mpr fun v => by
      dsimp only [negA, negB]
      rw [hScaleNeg A, hScaleNeg B, quadraticForm_neg, quadraticForm_neg,
        Gaussian.Basic.neg_re, Gaussian.Basic.neg_re]
      exact neg_le_neg_direct ((loewnerLe_iff_quadraticForm_le A B).mp hLe v)
  have hPosMono := posInertia_mono_of_loewnerLe hNegB hNegA hNegLe
  have hCntB := Diagonalization.signCounts_scale_neg hB (by decide : (-1 : Rational) < 0)
    (Diagonalization.build B hB) (Diagonalization.build negB hNegB)
  have hCntA := Diagonalization.signCounts_scale_neg hA (by decide : (-1 : Rational) < 0)
    (Diagonalization.build A hA) (Diagonalization.build negA hNegA)
  rw [congrArg SignCounts.positive hCntB, congrArg SignCounts.positive hCntA] at hPosMono
  exact hPosMono

/-- Weyl spectral-flow comparison bound: if `H₂(a) ⪯ H₁(a)` and `H₁(b) ⪯ H₂(b)`,
then `signedFlow H₁ ≤ signedFlow H₂`. -/
theorem signedFlow_le_of_loewner {n : Nat}
    {p1 p2 : RawPiece n} {t1 t2 : List (RawPiece n)}
    {c1 : Chain (p1 :: t1)} {c2 : Chain (p2 :: t2)}
    (inv1 : PathInventory c1) (inv2 : PathInventory c2)
    (startLe : LoewnerLe (p2.eval p2.start) (p1.eval p1.start))
    (endLe : LoewnerLe (c1.lastPiece.eval c1.lastPiece.stop) (c2.lastPiece.eval c2.lastPiece.stop)) :
    inv1.signedFlow ≤ inv2.signedFlow := by
  rw [inv1.signedFlow_eq_inertia_diff, inv2.signedFlow_eq_inertia_diff]
  have hStart := negInertia_anti_of_loewnerLe
    (p2.eval_hermitian c2.headHermitian p2.start) (p1.eval_hermitian c1.headHermitian p1.start) startLe
  have hEnd := negInertia_anti_of_loewnerLe
    (c1.lastPiece.eval_hermitian c1.lastHermitian c1.lastPiece.stop)
    (c2.lastPiece.eval_hermitian c2.lastHermitian c2.lastPiece.stop) endLe
  omega0

/-- Weyl suspension-winding comparison bound: if `H₂(a) ⪯ H₁(a)` and `H₁(b) ⪯ H₂(b)`,
then `suspensionWinding H₁ ≤ suspensionWinding H₂`. -/
theorem suspensionWinding_le_of_loewner {n : Nat}
    {p1 p2 : RawPiece n} {t1 t2 : List (RawPiece n)}
    (c1 : Chain (p1 :: t1)) (c2 : Chain (p2 :: t2))
    (startLe : LoewnerLe (p2.eval p2.start) (p1.eval p1.start))
    (endLe : LoewnerLe (c1.lastPiece.eval c1.lastPiece.stop) (c2.lastPiece.eval c2.lastPiece.stop))
    (gA1 gB1 gA2 gB2 : Rational) (gA1Pos : 0 < gA1) (gB1Pos : 0 < gB1) (gA2Pos : 0 < gA2) (gB2Pos : 0 < gB2)
    (gapA1 : ∀ v, gA1 * Gaussian.Norm.vector v ≤ Gaussian.Norm.vector (matrixVector (p1.eval p1.start) v))
    (gapB1 : ∀ v, gB1 * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (matrixVector (c1.lastPiece.eval c1.lastPiece.stop) v))
    (gapA2 : ∀ v, gA2 * Gaussian.Norm.vector v ≤ Gaussian.Norm.vector (matrixVector (p2.eval p2.start) v))
    (gapB2 : ∀ v, gB2 * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (matrixVector (c2.lastPiece.eval c2.lastPiece.stop) v))
    (ε1 ε2 : Rational) (ε1Pos : 0 < ε1) (ε2Pos : 0 < ε2) :
    suspensionWinding c1 gA1 gB1 gA1Pos gB1Pos gapA1 gapB1 ε1 ε1Pos ≤
      suspensionWinding c2 gA2 gB2 gA2Pos gB2Pos gapA2 gapB2 ε2 ε2Pos := by
  rw [suspensionWinding_eq_inertia_diff c1, suspensionWinding_eq_inertia_diff c2]
  have hStart := negInertia_anti_of_loewnerLe
    (p2.eval_hermitian c2.headHermitian p2.start) (p1.eval_hermitian c1.headHermitian p1.start) startLe
  have hEnd := negInertia_anti_of_loewnerLe
    (c1.lastPiece.eval_hermitian c1.lastHermitian c1.lastPiece.stop)
    (c2.lastPiece.eval_hermitian c2.lastHermitian c2.lastPiece.stop) endLe
  omega0

/-! ## 6. Arbitrary rational threshold `λ`-flow and spectral-window counting -/

/-- Shift a polynomial matrix piece by a rational threshold `λ`: `t ↦ H(t) - λ I`. -/
@[expose] def shiftScalarPiece {n : Nat} (p : RawPiece n) (lam : Rational) : RawPiece n where
  start := p.start
  stop := p.stop
  entries := matrixOfFn fun r c =>
    if r = c then p.entries r c - DensePolynomial.constant ⟨lam, 0⟩ else p.entries r c

/-- Evaluating `shiftScalarPiece p lam` at any `t` equals `p.eval t - lam * I`. -/
theorem shiftScalarPiece_eval {n : Nat} (p : RawPiece n) (lam t : Rational) :
    (shiftScalarPiece p lam).eval t =
      SquareMatrix.Arithmetic.add (p.eval t)
        (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨lam, 0⟩)) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [RawPiece.eval, RawPiece.eval, Evaluation.evalMatrix_apply,
    SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    Evaluation.evalMatrix_apply, scaleIdentity_apply]
  unfold shiftScalarPiece
  dsimp only
  rw [matrixOfFn_apply]
  by_cases h : r = c
  · rw [ite_eq_left h, ite_eq_left h, DensePolynomial.eval_sub, DensePolynomial.eval_constant]
    ring1
  · rw [ite_eq_right h, ite_eq_right h]
    ring1

/-- Coefficientwise Hermiticity is preserved under rational threshold shift `H - λ I`. -/
theorem shiftScalarPiece_hermitian {n : Nat} {p : RawPiece n} (h : CoefficientHermitian p) (lam : Rational) :
    CoefficientHermitian (shiftScalarPiece p lam) := by
  intro r c
  apply gaussian_normalized_eq_of_eval_eq
    (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
  intro z
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, Conjugate.eval]
  unfold shiftScalarPiece
  dsimp only
  rw [matrixOfFn_apply, matrixOfFn_apply]
  have he := congrArg (fun q : DensePolynomial Canonical => q.eval z) (h r c)
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, Conjugate.eval] at he
  by_cases eq : r = c
  · subst eq
    rw [ite_eq_left rfl, DensePolynomial.eval_sub, DensePolynomial.eval_sub,
      DensePolynomial.eval_constant, DensePolynomial.eval_constant,
      conj_sub_canonical, conj_real_dot, he]
  · have hSym : c ≠ r := fun h' => eq h'.symm
    rw [ite_eq_right eq, ite_eq_right hSym, he]

/-- Shift every piece of a checked Hermitian chain by a rational threshold `λ`: `H - λ I`. -/
@[expose] def shiftScalarChain {n : Nat} (lam : Rational) :
    {ps : List (RawPiece n)} → Chain ps → Chain (ps.map (fun p => shiftScalarPiece p lam))
  | [p], .single ord h => .single ord (shiftScalarPiece_hermitian h lam)
  | p :: nxt :: tail, .cons ord h b e rest =>
      .cons ord (shiftScalarPiece_hermitian h lam) b
        (fun r c => by
          change ((shiftScalarPiece p lam).eval p.stop) r c = ((shiftScalarPiece nxt lam).eval nxt.start) r c
          rw [shiftScalarPiece_eval, shiftScalarPiece_eval,
            SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply, e r c])
        (shiftScalarChain lam rest)

/-- The last piece of `shiftScalarChain lam c` is `shiftScalarPiece c.lastPiece lam`. -/
theorem shiftScalarChain_lastPiece {n : Nat} (lam : Rational) :
    {ps : List (RawPiece n)} → (c : Chain ps) →
    (shiftScalarChain lam c).lastPiece = shiftScalarPiece c.lastPiece lam
  | [_], .single _ _ => rfl
  | _ :: _ :: _, .cons _ _ _ _ rest => shiftScalarChain_lastPiece lam rest

/-- Signed spectral flow of a checked Hermitian chain across a rational threshold `λ`,
read from a certified `PathInventory` of `shiftScalarChain lam c`. -/
@[expose] def spectralFlowAt {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    {c : Chain (p :: tail)} (lam : Rational) (inv : PathInventory (shiftScalarChain lam c)) : Int :=
  inv.signedFlow

/-- Exact inertia-difference identity for threshold `λ`-flow:
`spectralFlowAt λ inv = negInertia(H(a) - λ I) - negInertia(H(b) - λ I)`. -/
theorem spectralFlowAt_eq_inertia_diff {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    {c : Chain (p :: tail)} (lam : Rational) (inv : PathInventory (shiftScalarChain lam c)) :
    spectralFlowAt lam inv =
      ((Diagonalization.build
          (SquareMatrix.Arithmetic.add (p.eval p.start)
            (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨lam, 0⟩)))
          (isHermitian_shiftScalar (p.eval_hermitian c.headHermitian p.start) lam)).signCounts.negative : Int) -
      ((Diagonalization.build
          (SquareMatrix.Arithmetic.add (c.lastPiece.eval c.lastPiece.stop)
            (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨lam, 0⟩)))
          (isHermitian_shiftScalar (c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop)
            lam)).signCounts.negative : Int) := by
  unfold spectralFlowAt
  rw [inv.signedFlow_eq_inertia_diff]
  have hS := signCounts_build_eq (shiftScalarPiece_eval p lam p.start)
    ((shiftScalarPiece p lam).eval_hermitian (shiftScalarChain lam c).headHermitian p.start)
    (isHermitian_shiftScalar (p.eval_hermitian c.headHermitian p.start) lam)
  have hLastEq := shiftScalarChain_lastPiece lam c
  have hEndMat : (shiftScalarChain lam c).lastPiece.eval (shiftScalarChain lam c).lastPiece.stop =
      SquareMatrix.Arithmetic.add (c.lastPiece.eval c.lastPiece.stop)
        (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨lam, 0⟩)) := by
    rw [hLastEq]
    exact shiftScalarPiece_eval c.lastPiece lam c.lastPiece.stop
  have hE := signCounts_build_eq hEndMat
    ((shiftScalarChain lam c).lastPiece.eval_hermitian (shiftScalarChain lam c).lastHermitian
      (shiftScalarChain lam c).lastPiece.stop)
    (isHermitian_shiftScalar (c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop) lam)
  change ((Diagonalization.build ((shiftScalarPiece p lam).eval p.start) _).signCounts.negative : Int) -
      ((Diagonalization.build ((shiftScalarChain lam c).lastPiece.eval
        (shiftScalarChain lam c).lastPiece.stop) _).signCounts.negative : Int) = _
  rw [congrArg SignCounts.negative hS, congrArg SignCounts.negative hE]

/-- Exact spectral-window count of eigenvalues of a Hermitian matrix `A` in `(α, β)` (or `[α, β)`):
`negInertia(A - β I) - negInertia(A - α I)`. -/
@[expose] def windowCount {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (alpha beta : Rational) : Int :=
  ((Diagonalization.build
      (SquareMatrix.Arithmetic.add A (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨beta, 0⟩)))
      (isHermitian_shiftScalar hA beta)).signCounts.negative : Int) -
  ((Diagonalization.build
      (SquareMatrix.Arithmetic.add A (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨alpha, 0⟩)))
      (isHermitian_shiftScalar hA alpha)).signCounts.negative : Int)

/-- Monotonicity: for `α ≤ β`, `windowCount A hA α β ≥ 0` (via Loewner order `A - β I ⪯ A - α I`). -/
theorem windowCount_nonneg {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    {alpha beta : Rational} (le : alpha ≤ beta) :
    0 ≤ windowCount A hA alpha beta := by
  unfold windowCount
  let Abeta := SquareMatrix.Arithmetic.add A (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨beta, 0⟩))
  let Aalpha := SquareMatrix.Arithmetic.add A (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨alpha, 0⟩))
  have hLe : LoewnerLe Abeta Aalpha := by
    intro v
    have hDiff : SquareMatrix.Arithmetic.add Aalpha (SquareMatrix.Arithmetic.neg Abeta) =
        scaleIdentity (n := n) ⟨beta - alpha, 0⟩ := by
      apply SquareMatrix.matrix_ext
      intro r c
      simp only [Aalpha, Abeta, SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
        scaleIdentity_apply]
      by_cases h : r = c
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
        apply Gaussian.Basic.ext
        · change (A r c).re + -alpha + -((A r c).re + -beta) = beta - alpha; ring1
        · change (A r c).im + -0 + -((A r c).im + -0) = 0; ring1
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
        apply Gaussian.Basic.ext
        · change (A r c).re + -0 + -((A r c).re + -0) = 0; ring1
        · change (A r c).im + -0 + -((A r c).im + -0) = 0; ring1
    rw [hDiff]
    have hDiag : IsDiagonal (scaleIdentity (n := n) (⟨beta - alpha, 0⟩ : Canonical)) := fun r c hNe => by
      rw [scaleIdentity_apply, ite_eq_right hNe]
    have hReal : ∀ i : Fin n, (scaleIdentity (n := n) (⟨beta - alpha, 0⟩ : Canonical) i i).im = 0 := fun i => by
      rw [scaleIdentity_apply, ite_eq_left rfl]
    have hNonneg : ∀ i : Fin n, 0 ≤ (scaleIdentity (n := n) (⟨beta - alpha, 0⟩ : Canonical) i i).re := fun i => by
      rw [scaleIdentity_apply, ite_eq_left rfl]
      exact sub_nonneg_direct le
    exact quadraticForm_diagonal_nonneg hDiag hReal hNonneg v
  have hAnti := negInertia_anti_of_loewnerLe (isHermitian_shiftScalar hA beta)
    (isHermitian_shiftScalar hA alpha) hLe
  omega0

/-- Exact window-flux identity: the net change in the number of eigenvalues inside `(α, β)` equals
the spectral flow entering across `α` minus the spectral flow exiting across `β`. -/
theorem windowFlux_eq_spectralFlowAt_diff {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    {c : Chain (p :: tail)} (alpha beta : Rational)
    (invAlpha : PathInventory (shiftScalarChain alpha c))
    (invBeta : PathInventory (shiftScalarChain beta c)) :
    windowCount (c.lastPiece.eval c.lastPiece.stop)
        (c.lastPiece.eval_hermitian c.lastHermitian c.lastPiece.stop) alpha beta -
      windowCount (p.eval p.start) (p.eval_hermitian c.headHermitian p.start) alpha beta =
      spectralFlowAt alpha invAlpha - spectralFlowAt beta invBeta := by
  rw [spectralFlowAt_eq_inertia_diff alpha invAlpha, spectralFlowAt_eq_inertia_diff beta invBeta]
  unfold windowCount
  omega0

end Purelib.LinearAlgebra.SpectralFlow.Algebra
