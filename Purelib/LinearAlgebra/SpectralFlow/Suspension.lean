module

public import Purelib.LinearAlgebra.SpectralFlow.Suspension.Canonical
public import Purelib.LinearAlgebra.SpectralFlow.Computation
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.Ring

/-! Main spectral-flow suspension theorem:
`winding(det (H(t) + i s I)) = negInertia(H(a)) - negInertia(H(b)) = signedFlow(inventory)`. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Suspension

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector scaleIdentity scaleIdentity_apply)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization (ClearInverse EndpointClear)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic (cauchyIndex2_eq_of_eval_eq)
open Purelib.Polynomial.Dense.Rational.Pair.Product (eval_productReal eval_productImag)
open Purelib.Polynomial.Winding.Path

/-! ## Sign-vector counting and 1D unit-box suspension loop -/

/-- Count the number of `true` (negative) slots in a finite sign vector. -/
@[expose] def boolNegCount : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, signs => boolNegCount (fun i => signs i.succ) + if signs 0 then 1 else 0

/-- `boolNegCount` of `diagSigns` agrees with `Diagonalization.signCounts.negative`. -/
theorem boolNegCount_diagSigns {n : Nat} {H : SquareMatrix Canonical n} (result : Diagonalization H) :
    boolNegCount (diagSigns result) = result.signCounts.negative := by
  unfold diagSigns Diagonalization.signCounts
  have aux : ∀ {m : Nat} (f : Fin m → Rational),
      boolNegCount (fun i => decide (f i < 0)) = (SignCounts.ofFamily f).negative := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro f
        unfold boolNegCount SignCounts.ofFamily
        dsimp only
        by_cases hNeg : f 0 < 0
        · have hDec : decide (f 0 < 0) = true := decide_eq_true hNeg
          rw [ite_eq_left hNeg]
          change boolNegCount (fun i => decide (f i.succ < 0)) + (if decide (f 0 < 0) = true then 1 else 0) =
            (SignCounts.ofFamily fun index => f index.succ).negative + 1
          rw [hDec, ite_eq_left rfl]
          exact congrArg (· + 1) (ih (fun i => f i.succ))
        · have hDec : decide (f 0 < 0) = false := decide_eq_false hNeg
          rw [ite_eq_right hNeg]
          change boolNegCount (fun i => decide (f i.succ < 0)) + (if decide (f 0 < 0) = true then 1 else 0) = _
          rw [hDec, ite_eq_right (by decide : ¬false = true), Nat.add_zero]
          by_cases hPos : 0 < f 0
          · rw [ite_eq_left hPos]; exact ih (fun i => f i.succ)
          · rw [ite_eq_right hPos]; exact ih (fun i => f i.succ)
  exact aux (fun i => (result.diagonal i i).re)

/-- Rational sign value `-1` for `true` and `+1` for `false`. -/
@[expose] def signVal (b : Bool) : Rational :=
  if b then -1 else 1

/-- Square of `signVal b` is `1`. -/
theorem signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by
  cases b <;> decide

/-- Constant polynomial `⟨[c]⟩` evaluates to `c`. -/
private theorem eval_const_rat (c t : Rational) : (⟨[c]⟩ : CoordinatePolynomial).eval t = c := by
  change (0 : Rational) * t + c = c
  ring1

/-- Linear polynomial `⟨[a, b]⟩` evaluates to `a * t + b`. -/
private theorem eval_linear_rat (a b t : Rational) : (⟨[a, b]⟩ : CoordinatePolynomial).eval t = a * t + b := by
  change ((0 : Rational) * t + a) * t + b = a * t + b
  ring1

/-- Bottom horizontal edge of the 1D sign-transition box on `[0, 1]`, `Im = -1`. -/
@[expose] def unitBoxBot (a b : Bool) : ClearEdge where
  realPart := ⟨[signVal b - signVal a, signVal a]⟩
  imagPart := ⟨[-1]⟩
  lower := 0
  upper := 1
  proper := by decide
  forward := true
  clearance :=
    { bound := 1
      positive := by decide
      lower := fun t _ => by
        rw [eval_const_rat]
        have h1 : (0 : Rational) ≤ (⟨[signVal b - signVal a, signVal a]⟩ : CoordinatePolynomial).eval t ^ 2 :=
          sq_nonneg_direct _
        have h2 := add_le_add_direct h1 (Basic.le_refl ((-1 : Rational) ^ 2))
        rw [zero_add, show (-1 : Rational) ^ 2 = 1 by decide] at h2
        exact h2 }

/-- Right vertical edge of the 1D sign-transition box on `[-1, 1]`, `Re = signVal b`. -/
@[expose] def unitBoxRight (b : Bool) : ClearEdge where
  realPart := ⟨[signVal b]⟩
  imagPart := ⟨[1, 0]⟩
  lower := -1
  upper := 1
  proper := by decide
  forward := true
  clearance :=
    { bound := 1
      positive := by decide
      lower := fun σ _ => by
        rw [eval_const_rat, signVal_sq]
        have h1 : (0 : Rational) ≤ (⟨[1, 0]⟩ : CoordinatePolynomial).eval σ ^ 2 := sq_nonneg_direct _
        have h2 := add_le_add_direct (Basic.le_refl (1 : Rational)) h1
        rwa [add_zero] at h2 }

/-- Top horizontal edge of the 1D sign-transition box on `[0, 1]` reversed, `Im = +1`. -/
@[expose] def unitBoxTop (a b : Bool) : ClearEdge where
  realPart := ⟨[signVal b - signVal a, signVal a]⟩
  imagPart := ⟨[1]⟩
  lower := 0
  upper := 1
  proper := by decide
  forward := false
  clearance :=
    { bound := 1
      positive := by decide
      lower := fun t _ => by
        rw [eval_const_rat]
        have h1 : (0 : Rational) ≤ (⟨[signVal b - signVal a, signVal a]⟩ : CoordinatePolynomial).eval t ^ 2 :=
          sq_nonneg_direct _
        have h2 := add_le_add_direct h1 (Basic.le_refl ((1 : Rational) ^ 2))
        rw [zero_add, show (1 : Rational) ^ 2 = 1 by decide] at h2
        exact h2 }

/-- Left vertical edge of the 1D sign-transition box on `[-1, 1]` reversed, `Re = signVal a`. -/
@[expose] def unitBoxLeft (a : Bool) : ClearEdge where
  realPart := ⟨[signVal a]⟩
  imagPart := ⟨[1, 0]⟩
  lower := -1
  upper := 1
  proper := by decide
  forward := false
  clearance :=
    { bound := 1
      positive := by decide
      lower := fun σ _ => by
        rw [eval_const_rat, signVal_sq]
        have h1 : (0 : Rational) ≤ (⟨[1, 0]⟩ : CoordinatePolynomial).eval σ ^ 2 := sq_nonneg_direct _
        have h2 := add_le_add_direct (Basic.le_refl (1 : Rational)) h1
        rwa [add_zero] at h2 }

/-- Canonical 1D unit-box rectangular suspension loop from `signVal a` to `signVal b`. -/
@[expose] def unitBox1D (a b : Bool) : ClosedLoop :=
  ClosedLoop.rect4 (⟨signVal a, -1⟩ : Canonical)
    (unitBoxBot a b) (unitBoxRight b) (unitBoxTop a b) (unitBoxLeft a)
    (by cases a <;> cases b <;> decide +kernel)
    (by cases a <;> cases b <;> decide +kernel)
    (by cases a <;> cases b <;> decide +kernel)
    (by cases a <;> cases b <;> decide +kernel)
    (by cases a <;> cases b <;> decide +kernel)

/-- Concrete winding number of all 4 elementary 1D sign-transition boxes. -/
theorem unitBox1D_winding (a b : Bool) :
    (unitBox1D a b).winding = (if a then (1 : Int) else 0) - (if b then 1 else 0) := by
  cases a <;> cases b <;> decide +kernel

/-- Constant `1 + 0 i` edge on `[lo, hi]` with orientation `fwd`. -/
private def constOneEdge (lo hi : Rational) (proper : lo < hi) (fwd : Bool) : ClearEdge where
  realPart := ⟨[1]⟩
  imagPart := ⟨[0]⟩
  lower := lo
  upper := hi
  proper := proper
  forward := fwd
  clearance :=
    { bound := 1
      positive := by decide
      lower := fun t _ => by
        rw [eval_const_rat, eval_const_rat]
        exact (by decide : (1 : Rational) ≤ 1 ^ 2 + 0 ^ 2) }

/-- Constant `1` four-edge rectangular loop on `[0, 1] × [-1, 1]`. -/
private def constOneRectLoop : ClosedLoop :=
  ClosedLoop.rect4 (1 : Canonical)
    (constOneEdge 0 1 (by decide) true)
    (constOneEdge (-1) 1 (by decide) true)
    (constOneEdge 0 1 (by decide) false)
    (constOneEdge (-1) 1 (by decide) false)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem constOneRectLoop_winding : constOneRectLoop.winding = 0 := by
  decide +kernel

/-! ## Product factorization of the sign-matrix affine suspension loop -/

/-- If `e` evaluates everywhere to the complex product `e1 * e2` on the same oriented domain,
its raw Cauchy index equals `(e1.mul e2).rawIndex`. -/
private theorem rawIndex_eq_mul {e e1 e2 : ClearEdge}
    (hL : e.lower = e1.lower) (hU : e.upper = e1.upper) (hD : e.forward = e1.forward)
    (sL : e1.lower = e2.lower) (sU : e1.upper = e2.upper) (sD : e1.forward = e2.forward)
    (hEval : ∀ t : Rational, e.evalAt t = e1.evalAt t * e2.evalAt t) :
    e.rawIndex = (e1.mul e2 sL sU sD).rawIndex := by
  unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
  have hMulLo : (e1.mul e2 sL sU sD).lower = e1.lower := rfl
  have hMulHi : (e1.mul e2 sL sU sD).upper = e1.upper := rfl
  have hMulDir : (e1.mul e2 sL sU sD).forward = e1.forward := rfl
  rw [hL, hU, hD, hMulLo, hMulHi, hMulDir]
  apply cauchyIndex2_eq_of_eval_eq
  · intro t
    change (e.evalAt t).re = (e1.mul e2 sL sU sD).realPart.eval t
    rw [hEval t]
    exact (eval_productReal e1.realPart e1.imagPart e2.realPart e2.imagPart t).symm
  · intro t
    change (e.evalAt t).im = (e1.mul e2 sL sU sD).imagPart.eval t
    rw [hEval t]
    exact (eval_productImag e1.realPart e1.imagPart e2.realPart e2.imagPart t).symm

/-- `0 : Fin (n + 1)` is never equal to `i.succ`. -/
private theorem finZeroNeSucc {n : Nat} (i : Fin n) : (0 : Fin (n + 1)) ≠ i.succ :=
  fun h => Nat.noConfusion (congrArg Fin.val h)

/-- `Fin.succ` is injective. -/
private theorem finSuccInj {n : Nat} {i j : Fin n} (h : i.succ = j.succ) : i = j :=
  Fin.ext (Nat.succ.inj (congrArg Fin.val h))

/-- `signMatrix` splits into `Blocks.diagonal` of its head sign and tail sign matrix. -/
private theorem signMatrix_succ {n : Nat} (signs : Fin (n + 1) → Bool) :
    signMatrix signs =
      Blocks.diagonal (⟨signVal (signs 0), 0⟩ : Canonical) (signMatrix (fun i => signs i.succ)) := by
  apply Blocks.ext
  · rw [Blocks.diagonal_zero_zero, signMatrix, matrixOfFn_apply, ite_eq_left rfl]
    unfold signVal
    cases signs 0
    · exact (by decide +kernel : (1 : Canonical) = ⟨1, 0⟩)
    · exact (by decide +kernel : (-1 : Canonical) = ⟨-1, 0⟩)
  · intro j; rw [Blocks.diagonal_zero_succ, signMatrix, matrixOfFn_apply, ite_eq_right (finZeroNeSucc j)]
  · intro i; rw [Blocks.diagonal_succ_zero, signMatrix, matrixOfFn_apply, ite_eq_right (Ne.symm (finZeroNeSucc i))]
  · intro i j
    rw [Blocks.diagonal_succ_succ, signMatrix, signMatrix, matrixOfFn_apply, matrixOfFn_apply]
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right (fun eq => h (finSuccInj eq))]

/-- Winding number of `affineLoop (signMatrix sA) (signMatrix sB)` equals
`(boolNegCount sA : Int) - (boolNegCount sB : Int)` for any dimension `n : Nat` and any sign orderings. -/
theorem affineLoop_signMatrix_winding : ∀ {n : Nat} (sA sB : Fin n → Bool),
    (affineLoop (signMatrix sA) (signMatrix sB) (signMatrix_hermitian sA) (signMatrix_hermitian sB)
      1 1 (by decide) (by decide) (signMatrix_gap sA) (signMatrix_gap sB)).winding =
      (boolNegCount sA : Int) - (boolNegCount sB : Int)
  | 0, sA, sB => by
      have hEq : (affineLoop (signMatrix sA) (signMatrix sB) (signMatrix_hermitian sA) (signMatrix_hermitian sB)
          1 1 (by decide) (by decide) (signMatrix_gap sA) (signMatrix_gap sB)).winding =
          constOneRectLoop.winding := by
        apply ClosedLoop.winding_eq_of_rawWinding_eq
        unfold affineLoop scaledAffineLoop constOneRectLoop
        rw [ClosedLoop.rect4_rawWinding, ClosedLoop.rect4_rawWinding]
        have edgeEq (e1 e2 : ClearEdge) (hL : e1.lower = e2.lower) (hU : e1.upper = e2.upper)
            (hD : e1.forward = e2.forward) (hE : ∀ t, e1.evalAt t = e2.evalAt t) :
            e1.rawIndex = e2.rawIndex := by
          unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
          rw [hL, hU, hD]
          apply cauchyIndex2_eq_of_eval_eq
          · intro t; exact congrArg Canonical.re (hE t)
          · intro t; exact congrArg Canonical.im (hE t)
        have hBot : (scaledAffineBotEdge (signMatrix sA) (signMatrix sB)
            (signMatrix_hermitian sA) (signMatrix_hermitian sB) 1 (by decide)).rawIndex =
            (constOneEdge 0 1 (by decide) true).rawIndex := by
          unfold scaledAffineBotEdge
          apply edgeEq
          · exact detClearEdge_lower ..
          · exact detClearEdge_upper ..
          · exact detClearEdge_forward ..
          · intro t; rw [detClearEdge_evalAt]
            unfold constOneEdge ClearEdge.evalAt; dsimp only; rw [eval_const_rat, eval_const_rat]; rfl
        have hRight : (scaledAffineRightEdge (signMatrix sB) (signMatrix_hermitian sB)
            1 (by decide) (signMatrix_gap sB) 1).rawIndex =
            (constOneEdge (-1) 1 (by decide) true).rawIndex := by
          unfold scaledAffineRightEdge
          apply edgeEq
          · exact detClearEdge_lower ..
          · exact detClearEdge_upper ..
          · exact detClearEdge_forward ..
          · intro t; rw [detClearEdge_evalAt]
            unfold constOneEdge ClearEdge.evalAt; dsimp only; rw [eval_const_rat, eval_const_rat]; rfl
        have hTop : (scaledAffineTopEdge (signMatrix sA) (signMatrix sB)
            (signMatrix_hermitian sA) (signMatrix_hermitian sB) 1 (by decide)).rawIndex =
            (constOneEdge 0 1 (by decide) false).rawIndex := by
          unfold scaledAffineTopEdge
          apply edgeEq
          · exact detClearEdge_lower ..
          · exact detClearEdge_upper ..
          · exact detClearEdge_forward ..
          · intro t; rw [detClearEdge_evalAt]
            unfold constOneEdge ClearEdge.evalAt; dsimp only; rw [eval_const_rat, eval_const_rat]; rfl
        have hLeft : (scaledAffineLeftEdge (signMatrix sA) (signMatrix_hermitian sA)
            1 (by decide) (signMatrix_gap sA) 1).rawIndex =
            (constOneEdge (-1) 1 (by decide) false).rawIndex := by
          unfold scaledAffineLeftEdge
          apply edgeEq
          · exact detClearEdge_lower ..
          · exact detClearEdge_upper ..
          · exact detClearEdge_forward ..
          · intro t; rw [detClearEdge_evalAt]
            unfold constOneEdge ClearEdge.evalAt; dsimp only; rw [eval_const_rat, eval_const_rat]; rfl
        rw [hBot, hRight, hTop, hLeft]
      rw [hEq, constOneRectLoop_winding]
      rfl
  | n + 1, sA, sB => by
      let tailA : Fin n → Bool := fun i => sA i.succ
      let tailB : Fin n → Bool := fun i => sB i.succ
      let LFull := affineLoop (signMatrix sA) (signMatrix sB) (signMatrix_hermitian sA) (signMatrix_hermitian sB)
        1 1 (by decide) (by decide) (signMatrix_gap sA) (signMatrix_gap sB)
      let LHead := unitBox1D (sA 0) (sB 0)
      let LTail := affineLoop (signMatrix tailA) (signMatrix tailB)
        (signMatrix_hermitian tailA) (signMatrix_hermitian tailB)
        1 1 (by decide) (by decide) (signMatrix_gap tailA) (signMatrix_gap tailB)
      have hSplit : LFull.winding = LHead.winding + LTail.winding := by
        apply Data.Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0)
        rw [← LFull.rawWinding_eq_four_mul_winding, mul_add,
          ← LHead.rawWinding_eq_four_mul_winding, ← LTail.rawWinding_eq_four_mul_winding]
        unfold LFull LHead LTail affineLoop scaledAffineLoop unitBox1D
        rw [ClosedLoop.rect4_rawWinding, ClosedLoop.rect4_rawWinding, ClosedLoop.rect4_rawWinding]
        have horizEval (s : Rational) (τ : Rational) :
            scalarDeterminant (n + 1) (shifted (Evaluation.evalMatrix ⟨τ, 0⟩
              (unitAffinePolyMatrix (signMatrix sA) (signMatrix sB))) ⟨0, -s⟩) =
            (⟨(signVal (sB 0) - signVal (sA 0)) * τ + signVal (sA 0), s⟩ : Canonical) *
              scalarDeterminant n (shifted (Evaluation.evalMatrix ⟨τ, 0⟩
                (unitAffinePolyMatrix (signMatrix tailA) (signMatrix tailB))) ⟨0, -s⟩) := by
          have hMat : shifted (Evaluation.evalMatrix ⟨τ, 0⟩
                (unitAffinePolyMatrix (signMatrix sA) (signMatrix sB))) ⟨0, -s⟩ =
              Blocks.diagonal (⟨(signVal (sB 0) - signVal (sA 0)) * τ + signVal (sA 0), s⟩ : Canonical)
                (shifted (Evaluation.evalMatrix ⟨τ, 0⟩
                  (unitAffinePolyMatrix (signMatrix tailA) (signMatrix tailB))) ⟨0, -s⟩) := by
            apply Blocks.ext
            · rw [Blocks.diagonal_zero_zero]
              unfold shifted; rw [SquareMatrix.add_apply, eval_unitAffinePolyMatrix, scaleIdentity_apply,
                ite_eq_left rfl,
                signMatrix_succ sA, signMatrix_succ sB, Blocks.diagonal_zero_zero, Blocks.diagonal_zero_zero]
              apply Gaussian.Basic.ext
              · change signVal (sA 0) + (τ * (signVal (sB 0) - signVal (sA 0)) - 0 * (0 - 0)) + (-0) =
                  (signVal (sB 0) - signVal (sA 0)) * τ + signVal (sA 0)
                ring1
              · change (0 : Rational) + (τ * (0 - 0) + 0 * (signVal (sB 0) - signVal (sA 0))) + (-(-s)) = s
                ring1
            · intro j
              rw [Blocks.diagonal_zero_succ]
              unfold shifted; rw [SquareMatrix.add_apply, eval_unitAffinePolyMatrix, scaleIdentity_apply,
                ite_eq_right (finZeroNeSucc j), add_zero, signMatrix_succ sA, signMatrix_succ sB,
                Blocks.diagonal_zero_succ, Blocks.diagonal_zero_succ, sub_self, mul_zero, add_zero]
            · intro i
              rw [Blocks.diagonal_succ_zero]
              unfold shifted; rw [SquareMatrix.add_apply, eval_unitAffinePolyMatrix, scaleIdentity_apply,
                ite_eq_right (Ne.symm (finZeroNeSucc i)), add_zero, signMatrix_succ sA, signMatrix_succ sB,
                Blocks.diagonal_succ_zero, Blocks.diagonal_succ_zero, sub_self, mul_zero, add_zero]
            · intro i j
              rw [Blocks.diagonal_succ_succ]
              unfold shifted; rw [SquareMatrix.add_apply, SquareMatrix.add_apply, eval_unitAffinePolyMatrix,
                eval_unitAffinePolyMatrix, scaleIdentity_apply, scaleIdentity_apply,
                signMatrix_succ sA, signMatrix_succ sB, Blocks.diagonal_succ_succ, Blocks.diagonal_succ_succ]
              by_cases h : i = j
              · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
              · rw [ite_eq_right h, ite_eq_right (fun eq => h (finSuccInj eq))]
          rw [hMat, scalarDeterminant_diagonal]
        have vertEval (s : Fin (n + 1) → Bool) (σ : Rational) :
            scalarDeterminant (n + 1) (shifted (signMatrix s) ⟨0, -(1 * σ)⟩) =
            (⟨signVal (s 0), σ⟩ : Canonical) *
              scalarDeterminant n (shifted (signMatrix (fun i => s i.succ)) ⟨0, -(1 * σ)⟩) := by
          have hMat : shifted (signMatrix s) ⟨0, -(1 * σ)⟩ =
              Blocks.diagonal (⟨signVal (s 0), σ⟩ : Canonical)
                (shifted (signMatrix (fun i => s i.succ)) ⟨0, -(1 * σ)⟩) := by
            apply Blocks.ext
            · rw [Blocks.diagonal_zero_zero]
              unfold shifted; rw [SquareMatrix.add_apply, scaleIdentity_apply, ite_eq_left rfl,
                signMatrix_succ s, Blocks.diagonal_zero_zero]
              apply Gaussian.Basic.ext
              · change signVal (s 0) + (-0) = signVal (s 0); ring1
              · change (0 : Rational) + (-(-(1 * σ))) = σ; ring1
            · intro j
              rw [Blocks.diagonal_zero_succ]
              unfold shifted; rw [SquareMatrix.add_apply, scaleIdentity_apply, ite_eq_right (finZeroNeSucc j),
                add_zero, signMatrix_succ s, Blocks.diagonal_zero_succ]
            · intro i
              rw [Blocks.diagonal_succ_zero]
              unfold shifted; rw [SquareMatrix.add_apply, scaleIdentity_apply,
                ite_eq_right (Ne.symm (finZeroNeSucc i)),
                add_zero, signMatrix_succ s, Blocks.diagonal_succ_zero]
            · intro i j
              rw [Blocks.diagonal_succ_succ]
              unfold shifted; rw [SquareMatrix.add_apply, SquareMatrix.add_apply,
                scaleIdentity_apply, scaleIdentity_apply, signMatrix_succ s, Blocks.diagonal_succ_succ]
              by_cases h : i = j
              · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
              · rw [ite_eq_right h, ite_eq_right (fun eq => h (finSuccInj eq))]
          rw [hMat, scalarDeterminant_diagonal]
        let e1 := scaledAffineBotEdge (signMatrix tailA) (signMatrix tailB)
          (signMatrix_hermitian tailA) (signMatrix_hermitian tailB) 1 (by decide)
        let e2 := scaledAffineRightEdge (signMatrix tailB) (signMatrix_hermitian tailB) 1 (by decide)
          (signMatrix_gap tailB) 1
        let e3 := scaledAffineTopEdge (signMatrix tailA) (signMatrix tailB)
          (signMatrix_hermitian tailA) (signMatrix_hermitian tailB) 1 (by decide)
        let e4 := scaledAffineLeftEdge (signMatrix tailA) (signMatrix_hermitian tailA) 1 (by decide)
          (signMatrix_gap tailA) 1
        have hBot : (scaledAffineBotEdge (signMatrix sA) (signMatrix sB)
            (signMatrix_hermitian sA) (signMatrix_hermitian sB) 1 (by decide)).rawIndex =
            ((unitBoxBot (sA 0) (sB 0)).mul e1 (detClearEdge_lower ..).symm
              (detClearEdge_upper ..).symm (detClearEdge_forward ..).symm).rawIndex := by
          apply rawIndex_eq_mul
          · exact detClearEdge_lower ..
          · exact detClearEdge_upper ..
          · exact detClearEdge_forward ..
          · intro τ
            dsimp only [e1]; unfold scaledAffineBotEdge
            rw [detClearEdge_evalAt, detClearEdge_evalAt, eval_shiftPolyMatrix, eval_shiftPolyMatrix, horizEval (-1) τ]
            apply congrArg (· * _)
            unfold unitBoxBot ClearEdge.evalAt; dsimp only; rw [eval_linear_rat, eval_const_rat]
        have hRight : (scaledAffineRightEdge (signMatrix sB) (signMatrix_hermitian sB)
            1 (by decide) (signMatrix_gap sB) 1).rawIndex =
            ((unitBoxRight (sB 0)).mul e2 (detClearEdge_lower ..).symm
              (detClearEdge_upper ..).symm (detClearEdge_forward ..).symm).rawIndex := by
          apply rawIndex_eq_mul
          · exact detClearEdge_lower ..
          · exact detClearEdge_upper ..
          · exact detClearEdge_forward ..
          · intro σ
            dsimp only [e2]; unfold scaledAffineRightEdge
            rw [detClearEdge_evalAt, detClearEdge_evalAt, eval_scaledVerticalPolyMatrix,
              eval_scaledVerticalPolyMatrix, vertEval sB σ]
            apply congrArg (· * _)
            unfold unitBoxRight ClearEdge.evalAt; dsimp only; rw [eval_const_rat, eval_linear_rat]
            apply Gaussian.Basic.ext
            · rfl
            · change σ = 1 * σ + 0; ring1
        have hTop : (scaledAffineTopEdge (signMatrix sA) (signMatrix sB)
            (signMatrix_hermitian sA) (signMatrix_hermitian sB) 1 (by decide)).rawIndex =
            ((unitBoxTop (sA 0) (sB 0)).mul e3 (detClearEdge_lower ..).symm
              (detClearEdge_upper ..).symm (detClearEdge_forward ..).symm).rawIndex := by
          apply rawIndex_eq_mul
          · exact detClearEdge_lower ..
          · exact detClearEdge_upper ..
          · exact detClearEdge_forward ..
          · intro τ
            dsimp only [e3]; unfold scaledAffineTopEdge
            rw [detClearEdge_evalAt, detClearEdge_evalAt, eval_shiftPolyMatrix, eval_shiftPolyMatrix, horizEval 1 τ]
            apply congrArg (· * _)
            unfold unitBoxTop ClearEdge.evalAt; dsimp only; rw [eval_linear_rat, eval_const_rat]
        have hLeft : (scaledAffineLeftEdge (signMatrix sA) (signMatrix_hermitian sA)
            1 (by decide) (signMatrix_gap sA) 1).rawIndex =
            ((unitBoxLeft (sA 0)).mul e4 (detClearEdge_lower ..).symm
              (detClearEdge_upper ..).symm (detClearEdge_forward ..).symm).rawIndex := by
          apply rawIndex_eq_mul
          · exact detClearEdge_lower ..
          · exact detClearEdge_upper ..
          · exact detClearEdge_forward ..
          · intro σ
            dsimp only [e4]; unfold scaledAffineLeftEdge
            rw [detClearEdge_evalAt, detClearEdge_evalAt, eval_scaledVerticalPolyMatrix,
              eval_scaledVerticalPolyMatrix, vertEval sA σ]
            apply congrArg (· * _)
            unfold unitBoxLeft ClearEdge.evalAt; dsimp only; rw [eval_const_rat, eval_linear_rat]
            apply Gaussian.Basic.ext
            · rfl
            · change σ = 1 * σ + 0; ring1
        rw [hBot.trans (ClearEdge.mul_rawIndex _ _ _ _ _),
          hRight.trans (ClearEdge.mul_rawIndex _ _ _ _ _),
          hTop.trans (ClearEdge.mul_rawIndex _ _ _ _ _),
          hLeft.trans (ClearEdge.mul_rawIndex _ _ _ _ _)]
        have c12 : (unitBoxBot (sA 0) (sB 0)).stopVal = (unitBoxRight (sB 0)).startVal := by
          cases sA 0 <;> cases sB 0 <;> decide +kernel
        have c23 : (unitBoxRight (sB 0)).stopVal = (unitBoxTop (sA 0) (sB 0)).startVal := by
          cases sA 0 <;> cases sB 0 <;> decide +kernel
        have c34 : (unitBoxTop (sA 0) (sB 0)).stopVal = (unitBoxLeft (sA 0)).startVal := by
          cases sA 0 <;> cases sB 0 <;> decide +kernel
        have c41 : (unitBoxLeft (sA 0)).stopVal = (unitBoxBot (sA 0) (sB 0)).startVal := by
          cases sA 0 <;> cases sB 0 <;> decide +kernel
        have evalAff0 : Evaluation.evalMatrix ⟨0, 0⟩
            (unitAffinePolyMatrix (signMatrix tailA) (signMatrix tailB)) = signMatrix tailA := by
          apply SquareMatrix.matrix_ext; intro r c; rw [eval_unitAffinePolyMatrix]
          change signMatrix tailA r c + 0 * _ = signMatrix tailA r c; ring1
        have evalAff1 : Evaluation.evalMatrix ⟨1, 0⟩
            (unitAffinePolyMatrix (signMatrix tailA) (signMatrix tailB)) = signMatrix tailB := by
          apply SquareMatrix.matrix_ext; intro r c; rw [eval_unitAffinePolyMatrix]
          change signMatrix tailA r c + 1 * _ = signMatrix tailB r c; ring1
        have t12 : e1.stopVal = e2.startVal := by
          unfold e1 e2 scaledAffineBotEdge scaledAffineRightEdge ClearEdge.stopVal ClearEdge.startVal
            ClearEdge.stopParam ClearEdge.startParam
          rw [detClearEdge_lower, detClearEdge_upper, detClearEdge_forward,
            detClearEdge_lower, detClearEdge_upper, detClearEdge_forward, ite_eq_left rfl, ite_eq_left rfl,
            detClearEdge_evalAt, detClearEdge_evalAt, eval_shiftPolyMatrix, eval_scaledVerticalPolyMatrix,
            evalAff1, show (1 : Rational) * -1 = -1 by decide]
        have t23 : e2.stopVal = e3.startVal := by
          unfold e2 e3 scaledAffineRightEdge scaledAffineTopEdge ClearEdge.stopVal ClearEdge.startVal
            ClearEdge.stopParam ClearEdge.startParam
          rw [detClearEdge_lower, detClearEdge_upper, detClearEdge_forward,
            detClearEdge_lower, detClearEdge_upper, detClearEdge_forward, ite_eq_left rfl,
            ite_eq_right (by decide : ¬false = true), detClearEdge_evalAt, detClearEdge_evalAt,
            eval_scaledVerticalPolyMatrix, eval_shiftPolyMatrix, evalAff1,
            show (1 : Rational) * 1 = 1 by decide]
        have t34 : e3.stopVal = e4.startVal := by
          unfold e3 e4 scaledAffineTopEdge scaledAffineLeftEdge ClearEdge.stopVal ClearEdge.startVal
            ClearEdge.stopParam ClearEdge.startParam
          rw [detClearEdge_lower, detClearEdge_upper, detClearEdge_forward,
            detClearEdge_lower, detClearEdge_upper, detClearEdge_forward,
            ite_eq_right (by decide : ¬false = true), ite_eq_right (by decide : ¬false = true),
            detClearEdge_evalAt, detClearEdge_evalAt, eval_shiftPolyMatrix, eval_scaledVerticalPolyMatrix,
            evalAff0, show (1 : Rational) * 1 = 1 by decide]
        have t41 : e4.stopVal = e1.startVal := by
          unfold e4 e1 scaledAffineLeftEdge scaledAffineBotEdge ClearEdge.stopVal ClearEdge.startVal
            ClearEdge.stopParam ClearEdge.startParam
          rw [detClearEdge_lower, detClearEdge_upper, detClearEdge_forward,
            detClearEdge_lower, detClearEdge_upper, detClearEdge_forward,
            ite_eq_right (by decide : ¬false = true), ite_eq_left rfl,
            detClearEdge_evalAt, detClearEdge_evalAt, eval_scaledVerticalPolyMatrix, eval_shiftPolyMatrix,
            evalAff0, show (1 : Rational) * -1 = -1 by decide]
        rw [c12, c23, c34, c41, t12, t23, t34, t41]
        ring1
      have ih := affineLoop_signMatrix_winding tailA tailB
      change LFull.winding = (boolNegCount sA : Int) - (boolNegCount sB : Int)
      rw [hSplit, unitBox1D_winding, ih]
      change ((if sA 0 then (1 : Int) else 0) - (if sB 0 then 1 else 0)) +
          ((boolNegCount tailA : Int) - (boolNegCount tailB : Int)) =
        (((boolNegCount tailA + if sA 0 then 1 else 0 : Nat) : Int) -
          ((boolNegCount tailB + if sB 0 then 1 else 0 : Nat) : Int))
      have succCast (m : Nat) : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
      cases sA 0 <;> cases sB 0
      · change (0 - 0) + ((boolNegCount tailA : Int) - (boolNegCount tailB : Int)) =
          ((boolNegCount tailA + 0 : Nat) : Int) - ((boolNegCount tailB + 0 : Nat) : Int)
        rw [Nat.add_zero, Nat.add_zero]; ring1
      · change (0 - 1) + ((boolNegCount tailA : Int) - (boolNegCount tailB : Int)) =
          Int.ofNat (boolNegCount tailA + 0) - Int.ofNat (boolNegCount tailB + 1)
        rw [Nat.add_zero, succCast]
        change (0 - 1) + ((boolNegCount tailA : Int) - (boolNegCount tailB : Int)) =
          (boolNegCount tailA : Int) - ((boolNegCount tailB : Int) + 1)
        ring1
      · change (1 - 0) + ((boolNegCount tailA : Int) - (boolNegCount tailB : Int)) =
          Int.ofNat (boolNegCount tailA + 1) - Int.ofNat (boolNegCount tailB + 0)
        rw [Nat.add_zero, succCast]
        change (1 - 0) + ((boolNegCount tailA : Int) - (boolNegCount tailB : Int)) =
          ((boolNegCount tailA : Int) + 1) - (boolNegCount tailB : Int)
        ring1
      · change (1 - 1) + ((boolNegCount tailA : Int) - (boolNegCount tailB : Int)) =
          Int.ofNat (boolNegCount tailA + 1) - Int.ofNat (boolNegCount tailB + 1)
        rw [succCast, succCast]
        change (1 - 1) + ((boolNegCount tailA : Int) - (boolNegCount tailB : Int)) =
          ((boolNegCount tailA : Int) + 1) - ((boolNegCount tailB : Int) + 1)
        ring1

/-! ## Main suspension winding = inertia difference = signed spectral flow theorems -/

/-- The independent suspension winding of any endpoint-gapped Hermitian path equals
`negInertia(H(a)) - negInertia(H(b))` (no separate `ClearInverse` required). -/
theorem suspensionWinding_eq_inertia_diff {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v))
    (ε : Rational) (εPos : 0 < ε) :
    suspensionWinding chain gA gB gAPos gBPos gapA gapB ε εPos =
      ((Diagonalization.build (piece.eval piece.start)
          (piece.eval_hermitian chain.headHermitian piece.start)).signCounts.negative : Int) -
        ((Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
          (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)).signCounts.negative : Int) := by
  let A := piece.eval piece.start
  let B := chain.lastPiece.eval chain.lastPiece.stop
  let hA := piece.eval_hermitian chain.headHermitian piece.start
  let hB := chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop
  let dA := Diagonalization.build A hA
  let dB := Diagonalization.build B hB
  let sA := diagSigns dA
  let sB := diagSigns dB
  have h1 := suspensionWinding_eq_affineWinding chain gA gB gAPos gBPos gapA gapB ε εPos
  have h2 := affineLoop_homotopic_left (gapHomotopic_to_signMatrix A hA gAPos gapA)
    hA (signMatrix_hermitian sA) hB gA 1 gB gAPos (by decide) gBPos gapA (signMatrix_gap sA) gapB
  have h3 := affineLoop_homotopic_right (gapHomotopic_to_signMatrix B hB gBPos gapB)
    (signMatrix_hermitian sA) hB (signMatrix_hermitian sB) 1 gB 1 (by decide) gBPos (by decide)
    (signMatrix_gap sA) gapB (signMatrix_gap sB)
  have h4 := affineLoop_signMatrix_winding sA sB
  have h5 : (boolNegCount sA : Int) - (boolNegCount sB : Int) =
      (dA.signCounts.negative : Int) - (dB.signCounts.negative : Int) := by
    rw [boolNegCount_diagSigns dA, boolNegCount_diagSigns dB]
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Independence of suspension winding from both the chosen positive action-gap witnesses and half-height `ε > 0`. -/
theorem suspensionWinding_indep_eps {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA1 gB1 : Rational) (gA1Pos : 0 < gA1) (gB1Pos : 0 < gB1)
    (gapA1 : ∀ v, gA1 * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB1 : ∀ v, gB1 * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v))
    (ε1 : Rational) (ε1Pos : 0 < ε1)
    (gA2 gB2 : Rational) (gA2Pos : 0 < gA2) (gB2Pos : 0 < gB2)
    (gapA2 : ∀ v, gA2 * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB2 : ∀ v, gB2 * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v))
    (ε2 : Rational) (ε2Pos : 0 < ε2) :
    suspensionWinding chain gA1 gB1 gA1Pos gB1Pos gapA1 gapB1 ε1 ε1Pos =
      suspensionWinding chain gA2 gB2 gA2Pos gB2Pos gapA2 gapB2 ε2 ε2Pos :=
  (suspensionWinding_eq_inertia_diff chain gA1 gB1 gA1Pos gB1Pos gapA1 gapB1 ε1 ε1Pos).trans
    (suspensionWinding_eq_inertia_diff chain gA2 gB2 gA2Pos gB2Pos gapA2 gapB2 ε2 ε2Pos).symm

/-- Specialization of `suspensionWinding_eq_inertia_diff` to `suspensionWindingOfClear`. -/
theorem suspensionWindingOfClear_eq_inertia_diff {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (startClear : EndpointClear (Diagonalization.build (piece.eval piece.start)
      (piece.eval_hermitian chain.headHermitian piece.start)))
    (endClear : EndpointClear (Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
      (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)))
    (ε : Rational) (εPos : 0 < ε) :
    suspensionWindingOfClear chain startClear endClear ε εPos =
      ((Diagonalization.build (piece.eval piece.start)
          (piece.eval_hermitian chain.headHermitian piece.start)).signCounts.negative : Int) -
        ((Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
          (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)).signCounts.negative : Int) := by
  rw [suspensionWindingOfClear_eq]
  exact suspensionWinding_eq_inertia_diff chain
    startClear.inverse.actionGap endClear.inverse.actionGap
    startClear.inverse.actionGap_pos endClear.inverse.actionGap_pos
    startClear.inverse.actionGap_lower endClear.inverse.actionGap_lower ε εPos

/-- Main spectral-flow suspension theorem: the independent complex suspension winding equals the
signed spectral flow summed from a complete certified transverse crossing inventory
(no separate `ClearInverse` required). -/
theorem suspensionWinding_eq_signedFlow {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v))
    (ε : Rational) (εPos : 0 < ε) :
    suspensionWinding chain gA gB gAPos gBPos gapA gapB ε εPos = inv.signedFlow :=
  (suspensionWinding_eq_inertia_diff chain gA gB gAPos gBPos gapA gapB ε εPos).trans
    inv.signedFlow_eq_inertia_diff.symm

/-- Main spectral-flow suspension theorem for `suspensionWindingOfClear`. -/
theorem suspensionWindingOfClear_eq_signedFlow {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain)
    (startClear : EndpointClear (Diagonalization.build (piece.eval piece.start)
      (piece.eval_hermitian chain.headHermitian piece.start)))
    (endClear : EndpointClear (Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
      (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)))
    (ε : Rational) (εPos : 0 < ε) :
    suspensionWindingOfClear chain startClear endClear ε εPos = inv.signedFlow :=
  (suspensionWindingOfClear_eq_inertia_diff chain startClear endClear ε εPos).trans
    inv.signedFlow_eq_inertia_diff.symm

/-- Independent suspension winding constructed directly from a certified `PathInventory`
without requiring separate caller-supplied `EndpointClear` witnesses. -/
def suspensionWindingOfInventory {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain) (ε : Rational) (εPos : 0 < ε) : Int :=
  suspensionWindingOfClear chain inv.startClear inv.endClear ε εPos

/-- Main spectral-flow suspension theorem requiring only a `PathInventory` and `ε > 0`. -/
theorem suspensionWindingOfInventory_eq_signedFlow {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain) (ε : Rational) (εPos : 0 < ε) :
    suspensionWindingOfInventory inv ε εPos = inv.signedFlow :=
  suspensionWindingOfClear_eq_signedFlow inv inv.startClear inv.endClear ε εPos

end Purelib.LinearAlgebra.SpectralFlow.Suspension
