module

public import Purelib.Algebra.Radical.AbelRuffini
public import Purelib.Algebra.Radical.BallValue
public import Purelib.Algebra.Radical.Continuation
public import Purelib.Algebra.Radical.Elimination
public import Purelib.Algebra.Radical.RootTable
public import Purelib.Algebra.Radical.Syntax
public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Data.Fin.Bijection.Derived
public import Purelib.Data.Fin.Bijection.Generated
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Algebra.Radical.CharPoly
import Purelib.Data.Fin.Bijection.Derived.RatioKernel
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Hull
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.NonrootRoute
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Gaussian.Bounds
import Purelib.Polynomial.Vieta.Loop
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# One-Parameter Curve Monodromy and Analytic Continuation of Radical Formulas

Extends the constructive topological radical-obstruction engine from the generic `n`-parameter
monic family to arbitrary 1-parameter monic polynomial families `P(z, t) = z^d + ∑_{k < d} P_k(t) z^k`
(`RadicalFormula 1 h`), including separable plane curves `F(x, y) = 0`.

Provides:
1. `denseOfBasePoly1`: exact conversion between univariate `BasePoly 1` and `DensePolynomial Canonical`.
2. `evalCurveMonic`, `curveResidualElem`, and `curveFormulaExceptionalPoly`: cleared algebraic
   residuals and nonzero exceptional loci for arbitrary 1-parameter monic families.
3. `transport_curve_branch_to_nonroot` and `specializeIntegralTowerFormula`: certified
   `NonrootRoute` subdivision + `Continuation.transportChain` analytic continuation of any local
   radical branch to any nonroot `tEnd`, followed by specialization to a constant `RadicalFormula 0 h`.
4. `curve_radical_obstruction_of_nonsolvable_monodromy` and `plane_curve_radical_obstruction`:
   reusable topological monodromy obstruction theorems via `Continuation.tower_monodromy_solvable`.
-/

public section

namespace Purelib.Algebra.Radical.CurveMonodromy

open Purelib.Algebra.Radical
open Purelib.Algebra.Radical.AbelRuffini (branchOutput)
open Purelib.Algebra.Radical.BallValue (ApproxEq IsZero NormSqLe
  ofGaussian zero one add neg sub mul pow ringEval
  approxEq_refl approxEq_symm approxEq_trans
  isZero_of_not_not false_of_normSqLe_and_normSqGe not_isZero_of_normSqGe
  zero_of_mul_zero_of_ne_zero normSqLe_ofGaussian)
open Purelib.Algebra.Radical.CharPoly (charPoly lowestTermDecomp charPoly_terms_ne_nil
  lowestTermDecomp_coeff_ne_zero)
open Purelib.Algebra.Radical.Continuation
open Purelib.Algebra.Radical.Elimination
open Purelib.Algebra.Radical.RootTable (evalMonicBall vietaCoeffsBall
  evalMonicBall_vietaCoeffsBall prodFin findMatchingRoot)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.Fin.Bijection.Action (OptionRelated OptionLifts)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Field (mul_ne_zero_direct)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero normSq_mul normSq_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct mul_inv_cancel)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Bounds (positiveRational_lt_numerator_succ)
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine (line)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Geometry.NonrootRoute (ClearEdge ClearRoute)
open Purelib.Polynomial.Multivariate (Sparse Term)
open Purelib.Polynomial.Multivariate.Gaussian.Bounds
  (normSqBound normSqBound_nonneg lipschitzSqBound lipschitzSqBound_nonneg)
open Purelib.Polynomial.Vieta.Loop (AdjacentSteps)

attribute [local irreducible] algElemBound algElemLipA algElemLipV elemGap
  towerMoveCap stepReq

/-! ## Section 1: Univariate Conversion `BasePoly 1 → DensePolynomial Canonical` -/

/-- Convert a single univariate sparse term into a `DensePolynomial Canonical`. -/
private def denseOfTerm1 (term : Term Canonical 1) : DensePolynomial Canonical :=
  match term.monomial with
  | .cons e .nil => DensePolynomial.shift e (DensePolynomial.constant term.coefficient)

private theorem eval_denseOfTerm1 (term : Term Canonical 1) (t : Canonical) :
    (denseOfTerm1 term).eval t = term.eval (fun _ => t) := by
  cases term with
  | mk mon coeff =>
      cases mon with
      | cons e tail =>
          cases tail with
          | nil =>
              change (DensePolynomial.shift e (DensePolynomial.constant coeff)).eval t =
                Term.eval (fun _ => t) ⟨.cons e .nil, coeff⟩
              rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant]
              change coeff * t ^ e = coeff * (t ^ e * 1)
              ring1

/-- Convert any univariate `BasePoly 1` (`Sparse Canonical 1`) to a `DensePolynomial Canonical`. -/
def denseOfBasePoly1 (P : BasePoly 1) : DensePolynomial Canonical :=
  P.terms.foldl (fun acc term => acc + denseOfTerm1 term) 0

/-- Evaluation of `denseOfBasePoly1 P` at `t` agrees identically with `P.eval (fun _ => t)`. -/
theorem eval_denseOfBasePoly1 (P : BasePoly 1) (t : Canonical) :
    (denseOfBasePoly1 P).eval t = P.eval (fun _ => t) := by
  have hGo : ∀ (ts : List (Term Canonical 1)) (acc : DensePolynomial Canonical),
      (ts.foldl (fun a term => a + denseOfTerm1 term) acc).eval t =
        acc.eval t + Purelib.Polynomial.Multivariate.Terms.eval (fun _ => t) ts := by
    intro ts
    induction ts with
    | nil =>
        intro acc
        change acc.eval t = acc.eval t + 0
        ring1
    | cons term rest ih =>
        intro acc
        change (rest.foldl (fun a tr => a + denseOfTerm1 tr) (acc + denseOfTerm1 term)).eval t =
          acc.eval t + (term.eval (fun _ => t) + Purelib.Polynomial.Multivariate.Terms.eval (fun _ => t) rest)
        rw [ih, DensePolynomial.eval_add, eval_denseOfTerm1]
        ring1
  unfold denseOfBasePoly1
  rw [hGo, DensePolynomial.eval_zero, zero_add]
  rfl

/-! ## Section 2: One-Parameter Monic Polynomial Families and Cleared Residuals -/

/-- A 1-parameter monic polynomial family `P(z, t) = z^d + ∑_{k < d} P_k(t) z^k`
of degree `d` in `z` with coefficients `P_k(t) ∈ ℚ(i)[t]`. -/
abbrev CurveFamily (d : Nat) := Fin d → BasePoly 1

/-- Evaluate `P(z, t) = z^d + ∑_{k < d} P_k(t) z^k` in `RingEval V` at parameter `t : Canonical`. -/
@[expose] def evalCurveMonic {V : Type*} (R : RingEval V) {d : Nat}
    (P : CurveFamily d) (t : Canonical) (z : V) : V :=
  evalGenericMonic R (fun k => (P k).eval (fun _ => t)) z

private def curveResidualAux {d h r : Nat} (T : IntegralTower 1 h r)
    (P : CurveFamily d) (num : AlgElem 1 r) (den : BasePoly 1) : Nat → AlgElem 1 r
  | 0 => algZero 1 r
  | k + 1 =>
      let prev := curveResidualAux T P num den k
      if hk : k < d then
        algAdd prev (algSmul (P ⟨k, hk⟩ * den ^ (d - k)) (algPow T num k))
      else prev

/-- Cleared polynomial residual `den^d * P(num / den, t)` in an integral tower `T : IntegralTower 1 h r`. -/
def curveResidualElem {d h r : Nat} (T : IntegralTower 1 h r)
    (P : CurveFamily d) (num : AlgElem 1 r) (den : BasePoly 1) : AlgElem 1 r :=
  algAdd (algPow T num d) (curveResidualAux T P num den d)

private theorem evalAlg_curveResidualAux {V : Type*} (R : RingEval V) {d h r : Nat}
    (T : IntegralTower 1 h r) (P : CurveFamily d) (t : Canonical)
    (v : Fin h → V) (hVal : ValidIntegral R T (fun _ => t) v)
    (num : AlgElem 1 r) (den : BasePoly 1) (z : V)
    (hNum : R.eqv (R.mul (R.ofGaussian (den.eval (fun _ => t))) z) (evalAlg R T (fun _ => t) v num)) :
    (k : Nat) → k ≤ d →
    R.eqv (evalAlg R T (fun _ => t) v (curveResidualAux T P num den k))
      (R.mul (R.pow (R.ofGaussian (den.eval (fun _ => t))) d)
        (evalGenericMonicAux R (fun j => (P j).eval (fun _ => t)) z k))
  | 0, _ => R.equivalence.eqv_trans (evalAlg_zero R T (fun _ => t) v) (R.equivalence.eqv_symm (R.mul_zero _))
  | k + 1, hk => by
      have hkLt : k < d := Nat.lt_of_succ_le hk
      have ih := evalAlg_curveResidualAux R T P t v hVal num den z hNum k (Nat.le_of_succ_le hk)
      unfold curveResidualAux evalGenericMonicAux
      rw [dite_eq_left hkLt, dite_eq_left hkLt]
      have hAdd := evalAlg_add R T (fun _ => t) v (curveResidualAux T P num den k)
        (algSmul (P ⟨k, hkLt⟩ * den ^ (d - k)) (algPow T num k))
      have termEq : R.eqv
          (evalAlg R T (fun _ => t) v (algSmul (P ⟨k, hkLt⟩ * den ^ (d - k)) (algPow T num k)))
          (R.mul (R.pow (R.ofGaussian (den.eval (fun _ => t))) d)
            (R.mul (R.ofGaussian ((P ⟨k, hkLt⟩).eval (fun _ => t))) (R.pow z k))) := by
        have s1 := evalAlg_smul R T (fun _ => t) v (P ⟨k, hkLt⟩ * den ^ (d - k)) (algPow T num k)
        have s2 := evalAlg_pow R T (fun _ => t) v hVal num k
        rw [basePoly_eval_mul, basePoly_eval_pow] at s1
        have hPowNum : R.eqv (R.pow (evalAlg R T (fun _ => t) v num) k)
            (R.mul (R.pow (R.ofGaussian (den.eval (fun _ => t))) k) (R.pow z k)) :=
          R.equivalence.eqv_trans (R.pow_congr (R.equivalence.eqv_symm hNum) k)
            (R.mul_pow (R.ofGaussian (den.eval (fun _ => t))) z k)
        have c1 : R.eqv
            (R.mul (R.ofGaussian ((P ⟨k, hkLt⟩).eval (fun _ => t) * den.eval (fun _ => t) ^ (d - k)))
              (R.mul (R.pow (R.ofGaussian (den.eval (fun _ => t))) k) (R.pow z k)))
            (R.mul (R.mul (R.ofGaussian ((P ⟨k, hkLt⟩).eval (fun _ => t)))
                (R.pow (R.ofGaussian (den.eval (fun _ => t))) (d - k)))
              (R.mul (R.pow (R.ofGaussian (den.eval (fun _ => t))) k) (R.pow z k))) :=
          R.equivalence.mul_congr
            (R.equivalence.eqv_trans (R.embedding.ofGaussian_mul _ _)
              (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (R.ofGaussian_pow _ (d - k))))
            (R.equivalence.eqv_refl _)
        have hSumExp : (d - k) + k = d := Nat.sub_add_cancel (Nat.le_of_lt hkLt)
        have hPowEq : R.pow (R.ofGaussian (den.eval (fun _ => t))) ((d - k) + k) =
            R.pow (R.ofGaussian (den.eval (fun _ => t))) d :=
          congrArg (R.pow (R.ofGaussian (den.eval (fun _ => t)))) hSumExp
        have cPow : R.eqv
            (R.mul (R.pow (R.ofGaussian (den.eval (fun _ => t))) (d - k))
              (R.pow (R.ofGaussian (den.eval (fun _ => t))) k))
            (R.pow (R.ofGaussian (den.eval (fun _ => t))) d) := by
          rw [← hPowEq]
          exact R.equivalence.eqv_symm (R.pow_add (R.ofGaussian (den.eval (fun _ => t))) (d - k) k)
        have rearr : ∀ A B C D : V,
            R.eqv (R.mul (R.mul A B) (R.mul C D)) (R.mul (R.mul B C) (R.mul A D)) := fun A B C D =>
          R.equivalence.eqv_trans (R.arithmetic.mul_assoc A B (R.mul C D))
            (R.equivalence.eqv_trans
              (R.equivalence.mul_congr (R.equivalence.eqv_refl A)
                (R.equivalence.eqv_symm (R.arithmetic.mul_assoc B C D)))
              (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.mul_assoc A (R.mul B C) D))
                (R.equivalence.eqv_trans
                  (R.equivalence.mul_congr (R.arithmetic.mul_comm A (R.mul B C)) (R.equivalence.eqv_refl D))
                  (R.arithmetic.mul_assoc _ A D))))
        exact R.equivalence.eqv_trans s1
          (R.equivalence.eqv_trans
            (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (R.equivalence.eqv_trans s2 hPowNum))
            (R.equivalence.eqv_trans c1 (R.equivalence.eqv_trans (rearr _ _ _ _)
              (R.equivalence.mul_congr cPow (R.equivalence.eqv_refl _)))))
      exact R.equivalence.eqv_trans hAdd
        (R.equivalence.eqv_trans (R.equivalence.add_congr ih termEq)
          (R.equivalence.eqv_symm (R.arithmetic.left_distrib _ _ _)))

/-- `evalAlg` of `curveResidualElem` equals `den^d * P(z, t)` whenever `den(t) * z ≈ num(t, v)`. -/
theorem evalAlg_curveResidualElem {V : Type*} (R : RingEval V) {d h r : Nat}
    (T : IntegralTower 1 h r) (P : CurveFamily d) (t : Canonical)
    (v : Fin h → V) (hVal : ValidIntegral R T (fun _ => t) v)
    (num : AlgElem 1 r) (den : BasePoly 1) (z : V)
    (hNum : R.eqv (R.mul (R.ofGaussian (den.eval (fun _ => t))) z) (evalAlg R T (fun _ => t) v num)) :
    R.eqv (evalAlg R T (fun _ => t) v (curveResidualElem T P num den))
      (R.mul (R.pow (R.ofGaussian (den.eval (fun _ => t))) d) (evalCurveMonic R P t z)) := by
  unfold curveResidualElem evalCurveMonic evalGenericMonic
  have hLead : R.eqv (evalAlg R T (fun _ => t) v (algPow T num d))
      (R.mul (R.pow (R.ofGaussian (den.eval (fun _ => t))) d) (R.pow z d)) :=
    R.equivalence.eqv_trans (evalAlg_pow R T (fun _ => t) v hVal num d)
      (R.equivalence.eqv_trans (R.pow_congr (R.equivalence.eqv_symm hNum) d) (R.mul_pow _ z d))
  have hTail := evalAlg_curveResidualAux R T P t v hVal num den z hNum d (Nat.le_refl d)
  exact R.equivalence.eqv_trans (evalAlg_add R T (fun _ => t) v _ _)
    (R.equivalence.eqv_trans (R.equivalence.add_congr hLead hTail)
      (R.equivalence.eqv_symm (R.arithmetic.left_distrib _ _ _)))

/-- Loop exceptional polynomial `(integralTowerGapPoly T * outDen) * resDecomp.coeff` for a
1-parameter curve family `P` and integral-tower quotient `outNum / outDen`. -/
@[expose] def curveLoopExceptionalPoly {d h r : Nat} (T : IntegralTower 1 h r)
    (P : CurveFamily d) (outNum : AlgElem 1 r) (outDen : BasePoly 1) : BasePoly 1 :=
  (integralTowerGapPoly T * outDen) *
    (lowestTermDecomp (charPoly (mulMat T (curveResidualElem T P outNum outDen)))
      (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff

/-- `curveLoopExceptionalPoly` is nonzero whenever `outDen ≠ 0`. -/
theorem curveLoopExceptionalPoly_ne_zero {d h r : Nat} (T : IntegralTower 1 h r)
    (P : CurveFamily d) (outNum : AlgElem 1 r) {outDen : BasePoly 1} (hDenNz : outDen ≠ 0) :
    curveLoopExceptionalPoly T P outNum outDen ≠ 0 :=
  basePoly_mul_ne_zero (basePoly_mul_ne_zero (integralTowerGapPoly_ne_zero T) hDenNz)
    (lowestTermDecomp_coeff_ne_zero _ _)

/-- Combined nonzero exceptional polynomial `E_Phi * curveLoopExceptionalPoly` for a 1-parameter
`RadicalFormula 1 h` targeting a curve family `P`. -/
@[expose] def curveFormulaExceptionalPoly {d h : Nat} (Phi : RadicalFormula 1 h)
    (P : CurveFamily d) : BasePoly 1 :=
  match eliminateFormula.{0} Phi with
  | .invalid E _ _ => E
  | .regular _ T _ _ _ outNum outDen _ E _ _ _ _ _ _ =>
      E * curveLoopExceptionalPoly T P outNum outDen

/-- `curveFormulaExceptionalPoly Phi P` is always a nonzero polynomial in `ℚ(i)[t]`. -/
theorem curveFormulaExceptionalPoly_ne_zero {d h : Nat} (Phi : RadicalFormula 1 h)
    (P : CurveFamily d) : curveFormulaExceptionalPoly Phi P ≠ 0 := by
  unfold curveFormulaExceptionalPoly
  cases eliminateFormula.{0} Phi with
  | invalid _ hENz _ => exact hENz
  | regular _ T _ _ _ outNum outDen hDenNz _ hENz _ _ _ _ _ =>
      exact basePoly_mul_ne_zero hENz (curveLoopExceptionalPoly_ne_zero T P outNum hDenNz)

/-! ## Section 3: Subdivision of `NonrootRoute.ClearRoute` and Analytic Continuation Transport -/

private theorem rat_pos_of_one_le_cm {x : Rational} (h : 1 ≤ x) : 0 < x :=
  lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) h

private theorem rat_nonneg_of_one_le_cm {x : Rational} (h : 1 ≤ x) : 0 ≤ x :=
  (rat_pos_of_one_le_cm h).le

private theorem normSq_le_boxBound (b : Box) (z : Canonical) (hz : b.Contains z) :
    normSq z ≤ max (b.xLower ^ 2) (b.xUpper ^ 2) + max (b.yLower ^ 2) (b.yUpper ^ 2) := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hz
  have hSqLe : ∀ {lo hi x : Rational}, lo ≤ x → x ≤ hi → x ^ 2 ≤ max (lo ^ 2) (hi ^ 2) := by
    intro lo hi x hlo hhi
    cases Basic.le_total 0 x with
    | inl hx0 =>
        have h1 : x ^ 2 ≤ hi ^ 2 := by
          rw [pow_two, pow_two]
          exact mul_le_mul_direct hhi hhi hx0 (hx0.trans hhi)
        exact h1.trans (Basic.le_max_right _ _)
    | inr hx0 =>
        have hNxNN : 0 ≤ -x := by
          have := sub_nonneg_direct hx0
          have hEq : (0 : Rational) - x = -x := by ring1
          rwa [hEq] at this
        have hNxLe : -x ≤ -lo := by
          have := sub_nonneg_direct hlo
          have hEq : (-lo) - (-x) = x - lo := by ring1
          exact le_of_sub_nonneg_direct (by rwa [hEq])
        have h1 : x ^ 2 ≤ lo ^ 2 := by
          have hE1 : x ^ 2 = (-x) * (-x) := by ring1
          have hE2 : lo ^ 2 = (-lo) * (-lo) := by ring1
          rw [hE1, hE2]
          exact mul_le_mul_direct hNxLe hNxLe hNxNN (hNxNN.trans hNxLe)
        exact h1.trans (Basic.le_max_left _ _)
  exact add_le_add_direct (hSqLe hx1 hx2) (hSqLe hy1 hy2)

private def edgeSubCount (edgeLenSq stepBound : Rational) : Nat :=
  let ratio := edgeLenSq / stepBound
  (if 0 < ratio then ratio.num.toNat + 1 else 1) + 1

private theorem edgeSubCount_pos (edgeLenSq stepBound : Rational) :
    0 < edgeSubCount edgeLenSq stepBound := Nat.succ_pos _

private theorem edgeSubCount_bound (edgeLenSq stepBound : Rational) (hStep : 0 < stepBound) :
    let N := edgeSubCount edgeLenSq stepBound
    edgeLenSq * (1 / ((N : Nat) : Rational)) ^ 2 ≤ stepBound := by
  intro N
  have nPosNat : 0 < N := edgeSubCount_pos edgeLenSq stepBound
  have nPos : (0 : Rational) < ((N : Nat) : Rational) := natCast_pos_direct nPosNat
  have nNe : ((N : Nat) : Rational) ≠ 0 := nPos.ne'
  have nGe1 : (1 : Rational) ≤ ((N : Nat) : Rational) := by
    have h := natCast_le_direct nPosNat; rwa [Nat.cast_one] at h
  have ratioLeN : edgeLenSq / stepBound ≤ ((N : Nat) : Rational) := by
    let ratio := edgeLenSq / stepBound
    by_cases hr : 0 < ratio
    · have hLt := positiveRational_lt_numerator_succ ratio hr
      have hN : N = (ratio.num.toNat + 1) + 1 := by
        change (if 0 < ratio then ratio.num.toNat + 1 else 1) + 1 = _
        rw [ite_eq_left hr]
      rw [hN]
      have hInc : ((ratio.num.toNat + 1 : Nat) : Rational) ≤ (((ratio.num.toNat + 1) + 1 : Nat) : Rational) :=
        natCast_le_direct (Nat.le_succ _)
      exact hLt.le.trans hInc
    · have hLe0 : ratio ≤ 0 := by
        cases Basic.le_total ratio 0 with
        | inl h => exact h
        | inr h =>
            by_cases h0 : ratio = 0
            · rw [h0]
            · exact False.elim (hr (lt_of_le_of_ne h (Ne.symm h0)))
      exact hLe0.trans nPos.le
  have hNSq : ((N : Nat) : Rational) ≤ ((N : Nat) : Rational) * ((N : Nat) : Rational) := by
    calc ((N : Nat) : Rational) = ((N : Nat) : Rational) * 1 := by ring1
      _ ≤ ((N : Nat) : Rational) * ((N : Nat) : Rational) := mul_le_mul_of_nonneg_left_direct nGe1 nPos.le
  have hELe : edgeLenSq ≤ stepBound * (((N : Nat) : Rational) * ((N : Nat) : Rational)) := by
    have h1 : edgeLenSq ≤ ((N : Nat) : Rational) * stepBound := (div_le_iff_pos hStep).mp ratioLeN
    calc edgeLenSq ≤ ((N : Nat) : Rational) * stepBound := h1
      _ = stepBound * ((N : Nat) : Rational) := by ring1
      _ ≤ stepBound * (((N : Nat) : Rational) * ((N : Nat) : Rational)) :=
          mul_le_mul_of_nonneg_left_direct hNSq hStep.le
  have hInvPos : (0 : Rational) ≤ (1 / ((N : Nat) : Rational)) ^ 2 := sq_nonneg_direct _
  have hCancel : (((N : Nat) : Rational) * ((N : Nat) : Rational)) * (1 / ((N : Nat) : Rational)) ^ 2 = 1 := by
    rw [pow_two, div_eq_mul_inv_direct]
    have h1 := mul_inv_cancel ((N : Nat) : Rational) nNe
    calc ((N : Nat) : Rational) * ((N : Nat) : Rational) *
          (1 * ((N : Nat) : Rational)⁻¹ * (1 * ((N : Nat) : Rational)⁻¹))
        = (((N : Nat) : Rational) * ((N : Nat) : Rational)⁻¹) *
            (((N : Nat) : Rational) * ((N : Nat) : Rational)⁻¹) := by
            ring1
      _ = 1 * 1 := by rw [h1]
      _ = 1 := by ring1
  calc edgeLenSq * (1 / ((N : Nat) : Rational)) ^ 2
      ≤ stepBound * (((N : Nat) : Rational) * ((N : Nat) : Rational)) * (1 / ((N : Nat) : Rational)) ^ 2 :=
        mul_le_mul_of_nonneg_right_direct hELe hInvPos
    _ = stepBound * ((((N : Nat) : Rational) * ((N : Nat) : Rational)) * (1 / ((N : Nat) : Rational)) ^ 2) := by ring1
    _ = stepBound * 1 := by rw [hCancel]
    _ = stepBound := by ring1

private def subdivEdgeAux (u v : Canonical) (total : Nat) : Nat → List Canonical
  | 0 => [v]
  | rem + 1 =>
      let j := total - (rem + 1)
      line u (v - u) (((j : Nat) : Rational) / ((total : Nat) : Rational)) :: subdivEdgeAux u v total rem

private theorem subdivEdgeAux_head (u v : Canonical) (total rem : Nat) :
    (subdivEdgeAux u v total rem).head? =
      some (if rem = 0 then v else line u (v - u) (((total - rem : Nat) : Rational) / ((total : Nat) : Rational))) := by
  cases rem <;> rfl

private theorem subdivEdgeAux_last (u v : Canonical) (total rem : Nat) :
    (subdivEdgeAux u v total rem).getLast? = some v := by
  induction rem with
  | zero => rfl
  | succ r ih =>
      unfold subdivEdgeAux
      cases hTail : subdivEdgeAux u v total r with
      | nil => rw [hTail] at ih; cases ih
      | cons a as =>
          rw [hTail] at ih
          exact ih

private theorem line_zero_cm (u d : Canonical) : line u d 0 = u := by
  unfold line
  have h0 : Purelib.Data.Gaussian.Cast.Path.ofCoordinate 0 = (0 : Canonical) := rfl
  rw [h0]; ring1

private theorem line_one_cm (u v : Canonical) : line u (v - u) 1 = v := by
  unfold line
  have h1 : Purelib.Data.Gaussian.Cast.Path.ofCoordinate 1 = (1 : Canonical) := rfl
  rw [h1]; ring1

private theorem subdivEdgeAux_mem_on_line (u v : Canonical) (total : Nat) (hTot : 0 < total) :
    (rem : Nat) → rem ≤ total → ∀ w ∈ subdivEdgeAux u v total rem,
      ∃ s : Rational, 0 ≤ s ∧ s ≤ 1 ∧ w = line u (v - u) s
  | 0, _, w, hw => by
      cases hw with
      | head => exact ⟨1, by decide +kernel, le_refl 1, (line_one_cm u v).symm⟩
      | tail _ h => cases h
  | rem + 1, hLe, w, hw => by
      cases hw with
      | head =>
          let j := total - (rem + 1)
          have hJLe : j ≤ total := Nat.sub_le total (rem + 1)
          have hTotPos : (0 : Rational) < ((total : Nat) : Rational) := natCast_pos_direct hTot
          refine ⟨((j : Nat) : Rational) / ((total : Nat) : Rational), ?_, ?_, rfl⟩
          · rw [div_eq_mul_inv_direct]
            have hJNN : (0 : Rational) ≤ ((j : Nat) : Rational) := by
              have := natCast_le_direct (Nat.zero_le j); rwa [Nat.cast_zero] at this
            exact mul_nonneg_direct hJNN (inv_pos_direct hTotPos).le
          · exact (div_le_iff_pos hTotPos).mpr (by
              have h1 : (1 : Rational) * ((total : Nat) : Rational) = ((total : Nat) : Rational) := by ring1
              rw [h1]; exact natCast_le_direct hJLe)
      | tail _ ht =>
          exact subdivEdgeAux_mem_on_line u v total hTot rem (Nat.le_of_succ_le hLe) w ht

private theorem subdivEdgeAux_steps (u v : Canonical) (total : Nat) (hTot : 0 < total) :
    (rem : Nat) → rem ≤ total →
      AdjacentSteps (fun a b => normSq (b - a) ≤ normSq (v - u) * (1 / ((total : Nat) : Rational)) ^ 2)
        (subdivEdgeAux u v total rem)
  | 0, _ => True.intro
  | rem + 1, hLe => by
      have ih := subdivEdgeAux_steps u v total hTot rem (Nat.le_of_succ_le hLe)
      have hTotPos : (0 : Rational) < ((total : Nat) : Rational) := natCast_pos_direct hTot
      have hTotNe : ((total : Nat) : Rational) ≠ 0 := hTotPos.ne'
      have hStepEq : ∀ j : Nat,
          let t1 : Rational := ((j : Nat) : Rational) / ((total : Nat) : Rational)
          let t2 : Rational := (((j + 1 : Nat) : Rational)) / ((total : Nat) : Rational)
          line u (v - u) t2 - line u (v - u) t1 =
            (⟨1 / ((total : Nat) : Rational), 0⟩ : Canonical) * (v - u) := fun j => by
        have hDiff : (((j + 1 : Nat) : Rational)) / ((total : Nat) : Rational) -
            ((j : Nat) : Rational) / ((total : Nat) : Rational) = 1 / ((total : Nat) : Rational) := by
          rw [Nat.cast_succ, div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]; ring1
        unfold line
        have hMulDiff : (⟨(((j + 1 : Nat) : Rational)) / ((total : Nat) : Rational), 0⟩ : Canonical) -
            ⟨((j : Nat) : Rational) / ((total : Nat) : Rational), 0⟩ = ⟨1 / ((total : Nat) : Rational), 0⟩ := by
          apply Canonical.ext
          · exact hDiff
          · change (0 : Rational) - 0 = 0; ring1
        calc u + ⟨(((j + 1 : Nat) : Rational)) / ((total : Nat) : Rational), 0⟩ * (v - u) -
              (u + ⟨((j : Nat) : Rational) / ((total : Nat) : Rational), 0⟩ * (v - u))
            = (⟨(((j + 1 : Nat) : Rational)) / ((total : Nat) : Rational), 0⟩ -
                ⟨((j : Nat) : Rational) / ((total : Nat) : Rational), 0⟩) * (v - u) := by ring1
          _ = ⟨1 / ((total : Nat) : Rational), 0⟩ * (v - u) := by rw [hMulDiff]
      have hNormStep : normSq ((⟨1 / ((total : Nat) : Rational), 0⟩ : Canonical) * (v - u)) =
          normSq (v - u) * (1 / ((total : Nat) : Rational)) ^ 2 := by
        rw [normSq_mul]
        have h1 : normSq (⟨1 / ((total : Nat) : Rational), 0⟩ : Canonical) =
            (1 / ((total : Nat) : Rational)) ^ 2 := by
          change (1 / ((total : Nat) : Rational)) ^ 2 + 0 ^ 2 = _; ring1
        rw [h1, mul_comm]
      cases rem with
      | zero =>
          constructor
          · have hIdx : total - 1 + 1 = total := by omega0
            have hT2 : (((total - 1 + 1 : Nat) : Rational)) / ((total : Nat) : Rational) = 1 := by
              rw [hIdx, div_eq_mul_inv_direct, mul_inv_cancel _ hTotNe]
            have hV : v = line u (v - u) ((((total - 1 + 1 : Nat) : Rational)) / ((total : Nat) : Rational)) := by
              rw [hT2]; exact (line_one_cm u v).symm
            change normSq (v - line u (v - u) (((total - 1 : Nat) : Rational) / ((total : Nat) : Rational))) ≤ _
            have hSub : v - line u (v - u) (((total - 1 : Nat) : Rational) / ((total : Nat) : Rational)) =
                line u (v - u) ((((total - 1 + 1 : Nat) : Rational)) / ((total : Nat) : Rational)) -
                  line u (v - u) (((total - 1 : Nat) : Rational) / ((total : Nat) : Rational)) :=
              congrArg (· - _) hV
            rw [hSub, hStepEq (total - 1), hNormStep]
          · exact True.intro
      | succ r' =>
          constructor
          · have hIdx : (total - (r' + 2)) + 1 = total - (r' + 1) := by omega0
            change normSq (line u (v - u) (((total - (r' + 1) : Nat) : Rational) / ((total : Nat) : Rational)) -
              line u (v - u) (((total - (r' + 2) : Nat) : Rational) / ((total : Nat) : Rational))) ≤ _
            rw [← hIdx, hStepEq (total - (r' + 2)), hNormStep]
          · exact ih

private theorem adjacentSteps_mono {α : Type} {R1 R2 : α → α → Prop}
    (hImp : ∀ a b, R1 a b → R2 a b) : {l : List α} → AdjacentSteps R1 l → AdjacentSteps R2 l
  | [], _ => True.intro
  | [_], _ => True.intro
  | a :: b :: _, ⟨h1, h2⟩ => ⟨hImp a b h1, adjacentSteps_mono hImp h2⟩

private theorem adjacentSteps_append_overlap {α : Type} {R : α → α → Prop} :
    {l1 l2 : List α} → {mid : α} →
    l1.getLast? = some mid →
    AdjacentSteps R l1 → AdjacentSteps R (mid :: l2) →
    AdjacentSteps R (l1 ++ l2)
  | [], _, _, hLast, _, _ => by cases hLast
  | [x], l2, mid, hLast, _, h2 => by
      injection hLast with hEq
      subst hEq
      exact h2
  | a :: b :: rest, l2, mid, hLast, ⟨h1, hTail⟩, h2 =>
      ⟨h1, adjacentSteps_append_overlap (l1 := b :: rest) hLast hTail h2⟩

private theorem mem_append_elim_cm {α : Type*} : {l1 l2 : List α} → {x : α} → x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2
  | [], _, _, h => Or.inr h
  | a :: as, l2, x, h => by
      cases h with
      | head => exact Or.inl List.mem_cons_self
      | tail _ ht =>
          cases mem_append_elim_cm ht with
          | inl h1 => exact Or.inl (List.mem_cons_of_mem a h1)
          | inr h2 => exact Or.inr h2

/-- Subdivide any non-empty `ClearRoute P tStart tEnd` (`edge` followed by `rest`) into a finely
spaced vertex chain with step `≤ stepBound`, starting at `tStart`, ending at `tEnd`, staying in
the route's ambient box, and clearing `P` by at least `route.minBound`. -/
private def subdivideNonemptyRoute {P : DensePolynomial Canonical}
    (stepBound : Rational) (hStep : 0 < stepBound) :
    {tStart tMid tEnd : Canonical} →
    (edge : ClearEdge P tStart tMid) →
    (rest : ClearRoute P tMid tEnd) →
    { vs : List Canonical //
      vs.head? = some tStart ∧
      vs.getLast? = some tEnd ∧
      (∀ w ∈ vs, (ClearRoute.cons edge rest).ambientBox.Contains w) ∧
      (∀ w ∈ vs, (ClearRoute.cons edge rest).minBound ≤ normSq (P.eval w)) ∧
      AdjacentSteps (fun a b => normSq (b - a) ≤ stepBound) vs }
  | tStart, tMid, _, edge, .nil _ =>
      let N := edgeSubCount (normSq (tMid - tStart)) stepBound
      let vs := subdivEdgeAux tStart tMid N N
      have hNPos : 0 < N := edgeSubCount_pos _ _
      have hHead : vs.head? = some tStart := by
        rw [subdivEdgeAux_head, ite_eq_right (Nat.ne_of_gt hNPos), Nat.sub_self, Nat.cast_zero]
        have h0 : (0 : Rational) / ((N : Nat) : Rational) = 0 := by
          rw [div_eq_mul_inv_direct]; ring1
        rw [h0, line_zero_cm]
      have hLast : vs.getLast? = some tMid := subdivEdgeAux_last tStart tMid N N
      have hBox : ∀ w ∈ vs, (ClearRoute.cons edge (.nil tMid)).ambientBox.Contains w := fun w hw => by
        obtain ⟨s, hs0, hs1, rfl⟩ := subdivEdgeAux_mem_on_line tStart tMid N hNPos N (Nat.le_refl N) w hw
        exact Box.Hull.hull_contains_left (edge.inside s hs0 hs1)
      have hClear : ∀ w ∈ vs, (ClearRoute.cons edge (.nil tMid)).minBound ≤ normSq (P.eval w) := fun w hw => by
        obtain ⟨s, hs0, hs1, rfl⟩ := subdivEdgeAux_mem_on_line tStart tMid N hNPos N (Nat.le_refl N) w hw
        exact (Basic.min_le_left edge.bound 1).trans (edge.lower s hs0 hs1)
      have hAdj : AdjacentSteps (fun a b => normSq (b - a) ≤ stepBound) vs :=
        adjacentSteps_mono (fun _ _ h => h.trans (edgeSubCount_bound _ _ hStep))
          (subdivEdgeAux_steps tStart tMid N hNPos N (Nat.le_refl N))
      ⟨vs, hHead, hLast, hBox, hClear, hAdj⟩
  | tStart, tMid, tEnd, edge, .cons edge2 rest2 =>
      let N := edgeSubCount (normSq (tMid - tStart)) stepBound
      let vs1 := subdivEdgeAux tStart tMid N N
      let sub2 := subdivideNonemptyRoute stepBound hStep edge2 rest2
      have hNPos : 0 < N := edgeSubCount_pos _ _
      have hHead1 : vs1.head? = some tStart := by
        rw [subdivEdgeAux_head, ite_eq_right (Nat.ne_of_gt hNPos), Nat.sub_self, Nat.cast_zero]
        have h0 : (0 : Rational) / ((N : Nat) : Rational) = 0 := by
          rw [div_eq_mul_inv_direct]; ring1
        rw [h0, line_zero_cm]
      have hLast1 : vs1.getLast? = some tMid := subdivEdgeAux_last tStart tMid N N
      match hVs2 : sub2.val with
      | [] => by exfalso; have := sub2.property.1; rw [hVs2] at this; cases this
      | mid' :: tail2 =>
          have hMidEq : mid' = tMid := by
            have h := sub2.property.1; rw [hVs2] at h; injection h
          let vs := vs1 ++ tail2
          have hHead : vs.head? = some tStart := by
            dsimp only [vs]
            cases h1 : vs1 with
            | nil => rw [h1] at hHead1; cases hHead1
            | cons x xs =>
                rw [h1] at hHead1; exact hHead1
          have hLast : vs.getLast? = some tEnd := by
            cases tail2 with
            | nil =>
                have hEndEq : tMid = tEnd := by
                  have h := sub2.property.2.1; rw [hVs2, hMidEq] at h; injection h
                change (vs1 ++ []).getLast? = some tEnd
                rw [List.append_nil, hLast1, hEndEq]
            | cons y ys =>
                have hL2 : (y :: ys).getLast? = some tEnd := by
                  have h := sub2.property.2.1; rw [hVs2] at h; exact h
                have hAppLast : ∀ (l1 l2 : List Canonical), l2 ≠ [] → (l1 ++ l2).getLast? = l2.getLast? := by
                  intro l1; induction l1 with
                  | nil => intro _ _; rfl
                  | cons _ xs ih =>
                      intro l2 hl2
                      cases xs with
                      | nil => cases l2 with | nil => exact False.elim (hl2 rfl) | cons _ _ => rfl
                      | cons _ _ => exact ih l2 hl2
                exact (hAppLast vs1 (y :: ys) (by intro h; cases h)).trans hL2
          have hBox : ∀ w ∈ vs, (ClearRoute.cons edge (.cons edge2 rest2)).ambientBox.Contains w := fun w hw => by
            cases mem_append_elim_cm hw with
            | inl hw1 =>
                obtain ⟨s, hs0, hs1, rfl⟩ := subdivEdgeAux_mem_on_line tStart tMid N hNPos N (Nat.le_refl N) w hw1
                exact Box.Hull.hull_contains_left (edge.inside s hs0 hs1)
            | inr hw2 =>
                exact Box.Hull.hull_contains_right
                  (sub2.property.2.2.1 w (by rw [hVs2]; exact List.mem_cons_of_mem mid' hw2))
          have hClear : ∀ w ∈ vs,
              (ClearRoute.cons edge (.cons edge2 rest2)).minBound ≤ normSq (P.eval w) := fun w hw => by
            cases mem_append_elim_cm hw with
            | inl hw1 =>
                obtain ⟨s, hs0, hs1, rfl⟩ := subdivEdgeAux_mem_on_line tStart tMid N hNPos N (Nat.le_refl N) w hw1
                exact (Basic.min_le_left edge.bound _).trans (edge.lower s hs0 hs1)
            | inr hw2 =>
                exact (Basic.min_le_right edge.bound _).trans
                  (sub2.property.2.2.2.1 w (by rw [hVs2]; exact List.mem_cons_of_mem mid' hw2))
          have hAdj1 : AdjacentSteps (fun a b => normSq (b - a) ≤ stepBound) vs1 :=
            adjacentSteps_mono (fun _ _ h => h.trans (edgeSubCount_bound _ _ hStep))
              (subdivEdgeAux_steps tStart tMid N hNPos N (Nat.le_refl N))
          have hAdj2 : AdjacentSteps (fun a b => normSq (b - a) ≤ stepBound) (tMid :: tail2) := by
            have h := sub2.property.2.2.2.2; rw [hVs2, hMidEq] at h; exact h
          ⟨vs, hHead, hLast, hBox, hClear, adjacentSteps_append_overlap hLast1 hAdj1 hAdj2⟩

private theorem list_map_head_cm {α β : Type*} (f : α → β) : (l : List α) →
    (l.map f).head? = l.head?.map f
  | [] => rfl
  | _ :: _ => rfl

private theorem list_map_last_cm {α β : Type*} (f : α → β) : (l : List α) →
    (l.map f).getLast? = l.getLast?.map f
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => list_map_last_cm f (b :: rest)

private theorem list_map_mem_elim_cm {α β : Type*} (f : α → β) : {l : List α} → {y : β} →
    y ∈ l.map f → ∃ x, x ∈ l ∧ f x = y
  | [], _, h => nomatch h
  | a :: _, _, h => by
      cases h with
      | head => exact ⟨a, List.mem_cons_self, rfl⟩
      | tail _ ht =>
          obtain ⟨x, hx, hfx⟩ := list_map_mem_elim_cm f ht
          exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

private theorem adjacentSteps_map_cm {α β : Type} {R1 : α → α → Prop} {R2 : β → β → Prop}
    (f : α → β) (hf : ∀ a b, R1 a b → R2 (f a) (f b)) :
    {l : List α} → AdjacentSteps R1 l → AdjacentSteps R2 (l.map f)
  | [], _ => True.intro
  | [_], _ => True.intro
  | a :: b :: _, ⟨h1, h2⟩ => ⟨hf a b h1, adjacentSteps_map_cm f hf h2⟩

private theorem res_step_lt_gap_cm {gap lA lV cStep dv : Rational}
    (hLA : 1 ≤ lA) (hLV : 1 ≤ lV)
    (hCS : cStep ≤ gap / (4 * lA)) (hDv : dv ≤ gap / (4 * lV)) :
    lA * cStep + lV * dv ≤ gap / 2 := by
  have h1 : lA * cStep ≤ gap / 4 := by
    have hPos : 0 < lA := rat_pos_of_one_le_cm hLA
    have hMul := mul_le_mul_of_nonneg_left_direct hCS hPos.le
    have hEq : lA * (gap / (4 * lA)) = gap / 4 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hInv := mul_inv_cancel (4 * lA) (mul_pos_direct (by decide +kernel) hPos).ne'
      have h4 := mul_inv_cancel (4 : Rational) (by decide +kernel)
      have hDist : (4 * lA)⁻¹ = (4 : Rational)⁻¹ * lA⁻¹ := by
        calc (4 * lA)⁻¹ = (4 * lA)⁻¹ * ((4 * (4 : Rational)⁻¹) * (lA * lA⁻¹)) := by
              rw [h4, mul_inv_cancel lA hPos.ne']; ring1
          _ = ((4 * lA) * (4 * lA)⁻¹) * ((4 : Rational)⁻¹ * lA⁻¹) := by ring1
          _ = 1 * ((4 : Rational)⁻¹ * lA⁻¹) := by rw [hInv]
          _ = (4 : Rational)⁻¹ * lA⁻¹ := by ring1
      rw [hDist]
      calc lA * (gap * ((4 : Rational)⁻¹ * lA⁻¹)) = (lA * lA⁻¹) * (gap * (4 : Rational)⁻¹) := by ring1
        _ = 1 * (gap * (4 : Rational)⁻¹) := by rw [mul_inv_cancel lA hPos.ne']
        _ = gap * (4 : Rational)⁻¹ := by ring1
    rwa [hEq] at hMul
  have h2 : lV * dv ≤ gap / 4 := by
    have hPos : 0 < lV := rat_pos_of_one_le_cm hLV
    have hMul := mul_le_mul_of_nonneg_left_direct hDv hPos.le
    have hEq : lV * (gap / (4 * lV)) = gap / 4 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hInv := mul_inv_cancel (4 * lV) (mul_pos_direct (by decide +kernel) hPos).ne'
      have h4 := mul_inv_cancel (4 : Rational) (by decide +kernel)
      have hDist : (4 * lV)⁻¹ = (4 : Rational)⁻¹ * lV⁻¹ := by
        calc (4 * lV)⁻¹ = (4 * lV)⁻¹ * ((4 * (4 : Rational)⁻¹) * (lV * lV⁻¹)) := by
              rw [h4, mul_inv_cancel lV hPos.ne']; ring1
          _ = ((4 * lV) * (4 * lV)⁻¹) * ((4 : Rational)⁻¹ * lV⁻¹) := by ring1
          _ = 1 * ((4 : Rational)⁻¹ * lV⁻¹) := by rw [hInv]
          _ = (4 : Rational)⁻¹ * lV⁻¹ := by ring1
      rw [hDist]
      calc lV * (gap * ((4 : Rational)⁻¹ * lV⁻¹)) = (lV * lV⁻¹) * (gap * (4 : Rational)⁻¹) := by ring1
        _ = 1 * (gap * (4 : Rational)⁻¹) := by rw [mul_inv_cancel lV hPos.ne']
        _ = gap * (4 : Rational)⁻¹ := by ring1
    rwa [hEq] at hMul
  have hQ : gap / 4 + gap / 4 = gap / 2 := BallValue.quarter_add_quarter gap
  calc lA * cStep + lV * dv ≤ gap / 4 + gap / 4 := add_le_add_direct h1 h2
    _ = gap / 2 := hQ

private theorem half_lt_self_cm {x : Rational} (hx : 0 < x) : x / 2 < x := by
  have hSub : x - x / 2 = x / 2 := by
    have h := BallValue.half_add_half x
    calc x - x / 2 = (x / 2 + x / 2) - x / 2 := by rw [h]
      _ = x / 2 := by ring1
  exact (Basic.lt_iff_zero_lt_sub _ _).mpr (by rw [hSub]; exact div_pos_direct hx (by decide +kernel))

private theorem transportChain_preserves_resZero {h r : Nat}
    (T : IntegralTower 1 h r) (hDeg : AllDegGeTwo T) (resElem : AlgElem 1 r)
    {aBound towerExcMin resCMin dvOut coeffStep : Rational}
    (hAB : 1 ≤ aBound) (hTExc : 0 < towerExcMin) (hResC : 0 < resCMin) (hDv : 0 < dvOut)
    (hCS : 0 < coeffStep)
    (hStepLe : coeffStep ≤ stepReq T aBound towerExcMin dvOut)
    (hDvLe : dvOut ≤ elemGap T resElem aBound resCMin / (4 * algElemLipV T resElem aBound))
    (hCSLe : coeffStep ≤ elemGap T resElem aBound resCMin / (4 * algElemLipA T resElem aBound))
    (a1 : Fin 1 → Canonical) (rest : List (Fin 1 → Canonical))
    (hB : ∀ a ∈ a1 :: rest, ∀ k, normSq (a k) ≤ aBound)
    (hG : ∀ a ∈ a1 :: rest, towerExcMin ≤ normSq ((integralTowerGapPoly T).eval a))
    (hRC : ∀ a ∈ a1 :: rest, resCMin ≤ normSq ((lowestTermDecomp
      (charPoly (mulMat T resElem)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff.eval a))
    (hSteps : AdjacentSteps (StepClose coeffStep) (a1 :: rest))
    (v : Fin h → BallValue) (hVal : ValidIntegral ringEval T a1 v)
    (hRes0 : IsZero (evalAlg ringEval T a1 v resElem)) :
    IsZero (evalAlg ringEval T ((a1 :: rest).getLast (by intro h; cases h))
      (transportChain T hDeg hAB hTExc hDv hStepLe a1 rest hB hG hSteps v hVal).val resElem) := by
  induction rest generalizing a1 v with
  | nil =>
      rw [transportChain_nil]
      exact hRes0
  | cons a2 tail ih =>
      let gap := elemGap T resElem aBound resCMin
      have hGapPos : 0 < gap := elemGap_pos T resElem aBound hResC
      let s := stepTower T hDeg hAB hTExc hDv a1 a2
        (hB a1 (.head _)) (hB a2 (.tail _ (.head _)))
        (hG a1 (.head _)) (hG a2 (.tail _ (.head _)))
        (fun k => (hSteps.1 k).trans hStepLe) v hVal
      have hResNext : IsZero (evalAlg ringEval T a2 s.val resElem) := by
        have hDiff := evalAlg_sub_normSqLe T resElem hAB hCS.le hDv.le a1 a2
          (hB a1 (.head _)) (hB a2 (.tail _ (.head _))) hSteps.1
          v s.val hVal s.property.1 (fun i => BallValue.NormSqLe.mono (s.property.2 i) (Basic.min_le_left _ _))
        have hHalf := BallValue.NormSqLe.mono hDiff
          (res_step_lt_gap_cm (one_le_algElemLipA T resElem aBound)
            (one_le_algElemLipV T resElem aBound) hCSLe hDvLe)
        apply isZero_of_not_not; intro hNz
        have hGe := algElem_dichotomy T resElem hAB hResC a2 (hB a2 (.tail _ (.head _)))
          (hRC a2 (.tail _ (.head _))) s.val s.property.1 hNz
        have hLe : NormSqLe (evalAlg ringEval T a2 s.val resElem) (gap / 2) :=
          BallValue.NormSqLe.congr
            (approxEq_trans (BallValue.sub_congr (approxEq_refl _) hRes0) (BallValue.sub_zero _)) hHalf
        exact false_of_normSqLe_and_normSqGe (half_lt_self_cm hGapPos) hLe hGe
      rw [transportChain_cons]
      exact ih a2 (fun a ha => hB a (.tail _ ha))
        (fun a ha => hG a (.tail _ ha)) (fun a ha => hRC a (.tail _ ha))
        hSteps.2 s.val s.property.1 hResNext

private theorem transportChain_preserves_resNonzero {h r : Nat}
    (T : IntegralTower 1 h r) (hDeg : AllDegGeTwo T) (resElem : AlgElem 1 r)
    {aBound towerExcMin resCMin dvOut coeffStep : Rational}
    (hAB : 1 ≤ aBound) (hTExc : 0 < towerExcMin) (hResC : 0 < resCMin) (hDv : 0 < dvOut)
    (hCS : 0 < coeffStep)
    (hStepLe : coeffStep ≤ stepReq T aBound towerExcMin dvOut)
    (hDvLe : dvOut ≤ elemGap T resElem aBound resCMin / (4 * algElemLipV T resElem aBound))
    (hCSLe : coeffStep ≤ elemGap T resElem aBound resCMin / (4 * algElemLipA T resElem aBound))
    (a1 : Fin 1 → Canonical) (rest : List (Fin 1 → Canonical))
    (hB : ∀ a ∈ a1 :: rest, ∀ k, normSq (a k) ≤ aBound)
    (hG : ∀ a ∈ a1 :: rest, towerExcMin ≤ normSq ((integralTowerGapPoly T).eval a))
    (hRC : ∀ a ∈ a1 :: rest, resCMin ≤ normSq ((lowestTermDecomp
      (charPoly (mulMat T resElem)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff.eval a))
    (hSteps : AdjacentSteps (StepClose coeffStep) (a1 :: rest))
    (v : Fin h → BallValue) (hVal : ValidIntegral ringEval T a1 v)
    (hResNz : ¬ IsZero (evalAlg ringEval T a1 v resElem)) :
    ¬ IsZero (evalAlg ringEval T ((a1 :: rest).getLast (by intro h; cases h))
      (transportChain T hDeg hAB hTExc hDv hStepLe a1 rest hB hG hSteps v hVal).val resElem) := by
  induction rest generalizing a1 v with
  | nil =>
      rw [transportChain_nil]
      exact hResNz
  | cons a2 tail ih =>
      let gap := elemGap T resElem aBound resCMin
      have hGapPos : 0 < gap := elemGap_pos T resElem aBound hResC
      let s := stepTower T hDeg hAB hTExc hDv a1 a2
        (hB a1 (.head _)) (hB a2 (.tail _ (.head _)))
        (hG a1 (.head _)) (hG a2 (.tail _ (.head _)))
        (fun k => (hSteps.1 k).trans hStepLe) v hVal
      have hResNextNz : ¬ IsZero (evalAlg ringEval T a2 s.val resElem) := by
        intro hZ2
        have hDiff := evalAlg_sub_normSqLe T resElem hAB hCS.le hDv.le a1 a2
          (hB a1 (.head _)) (hB a2 (.tail _ (.head _))) hSteps.1
          v s.val hVal s.property.1 (fun i => BallValue.NormSqLe.mono (s.property.2 i) (Basic.min_le_left _ _))
        have hHalf := BallValue.NormSqLe.mono hDiff
          (res_step_lt_gap_cm (one_le_algElemLipA T resElem aBound)
            (one_le_algElemLipV T resElem aBound) hCSLe hDvLe)
        have hGe1 := algElem_dichotomy T resElem hAB hResC a1 (hB a1 (.head _))
          (hRC a1 (.head _)) v hVal hResNz
        have hNegLe : NormSqLe (neg (evalAlg ringEval T a1 v resElem)) (gap / 2) :=
          BallValue.NormSqLe.congr
            (approxEq_trans (BallValue.sub_congr hZ2 (approxEq_refl _))
              (approxEq_trans (ringEval.arithmetic.sub_eq_add_neg _ _) (ringEval.arithmetic.zero_add _))) hHalf
        have hLe1 : NormSqLe (evalAlg ringEval T a1 v resElem) (gap / 2) :=
          BallValue.NormSqLe.congr (ringEval.neg_neg _) (BallValue.NormSqLe.neg hNegLe)
        exact false_of_normSqLe_and_normSqGe (half_lt_self_cm hGapPos) hLe1 hGe1
      rw [transportChain_cons]
      exact ih a2 (fun a ha => hB a (.tail _ ha))
        (fun a ha => hG a (.tail _ ha)) (fun a ha => hRC a (.tail _ ha))
        hSteps.2 s.val s.property.1 hResNextNz

/-- **Analytic Continuation Transport of a 1-Parameter Integral-Tower Root Branch**:
Given a valid state `vStart` at `tStart` solving `P(z, tStart) = 0` and ANY other Gaussian-rational
nonroot `tEnd` of `curveLoopExceptionalPoly T P outNum outDen`, connect `tStart` to `tEnd` via
`NonrootRoute.ClearRoute.connect`, subdivide, and transport via `Continuation.transportChain` to
obtain a valid state `vEnd` at `tEnd` whose `branchOutput` solves `P(z, tEnd) = 0` in `BallValue`. -/
theorem transport_curve_branch_to_nonroot {d h r : Nat}
    (T : IntegralTower 1 h r) (hDeg : AllDegGeTwo T) (P : CurveFamily d)
    (outNum : AlgElem 1 r) (outDen : BasePoly 1)
    {tStart tEnd : Canonical}
    (hStart : (curveLoopExceptionalPoly T P outNum outDen).eval (fun _ => tStart) ≠ 0)
    (hEnd : (curveLoopExceptionalPoly T P outNum outDen).eval (fun _ => tEnd) ≠ 0)
    (vStart : Fin h → BallValue) (hVStart : ValidIntegral ringEval T (fun _ => tStart) vStart)
    (hRootStart : IsZero (evalCurveMonic ringEval P tStart
      (branchOutput T outNum outDen (fun _ => tStart) vStart))) :
    ∃ vEnd : Fin h → BallValue,
      ValidIntegral ringEval T (fun _ => tEnd) vEnd ∧
      IsZero (evalCurveMonic ringEval P tEnd
        (branchOutput T outNum outDen (fun _ => tEnd) vEnd)) := by
  let resElem := curveResidualElem T P outNum outDen
  let resDecomp := lowestTermDecomp (charPoly (mulMat T resElem)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)
  let Eloop : BasePoly 1 := curveLoopExceptionalPoly T P outNum outDen
  let EloopDense : DensePolynomial Canonical := denseOfBasePoly1 Eloop
  have hStartD : EloopDense.eval tStart ≠ 0 := by rw [eval_denseOfBasePoly1]; exact hStart
  have hEndD : EloopDense.eval tEnd ≠ 0 := by rw [eval_denseOfBasePoly1]; exact hEnd
  match ClearRoute.connect EloopDense tStart tEnd hStartD hEndD with
  | .nil _ => exact ⟨vStart, hVStart, hRootStart⟩
  | .cons edge0 rest0 =>
    let route := ClearRoute.cons edge0 rest0
    let amb := route.ambientBox
    let boxB : Rational := max (amb.xLower ^ 2) (amb.xUpper ^ 2) + max (amb.yLower ^ 2) (amb.yUpper ^ 2)
    let aBound : Rational := max 1 boxB
    have hAB : 1 ≤ aBound := Basic.le_max_left 1 boxB
    let excLoopMin : Rational := route.minBound
    have hExcLoopPos : 0 < excLoopMin := ClearRoute.minBound_pos route
    let left2Min : Rational := excLoopMin / (normSqBound resDecomp.coeff aBound + 1)
    have hLeft2Pos : 0 < left2Min :=
      div_pos_direct hExcLoopPos (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
        calc (1 : Rational) = 0 + 1 := by ring1
          _ ≤ normSqBound resDecomp.coeff aBound + 1 :=
            add_le_add_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le_cm hAB)) (le_refl _)))
    let towerExcMin : Rational := left2Min / (normSqBound outDen aBound + 1)
    have hTExcPos : 0 < towerExcMin :=
      div_pos_direct hLeft2Pos (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
        calc (1 : Rational) = 0 + 1 := by ring1
          _ ≤ normSqBound outDen aBound + 1 :=
            add_le_add_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le_cm hAB)) (le_refl _)))
    let resCMin : Rational := excLoopMin / (normSqBound (integralTowerGapPoly T * outDen) aBound + 1)
    have hResCMinPos : 0 < resCMin :=
      div_pos_direct hExcLoopPos (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
        calc (1 : Rational) = 0 + 1 := by ring1
          _ ≤ normSqBound (integralTowerGapPoly T * outDen) aBound + 1 :=
            add_le_add_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le_cm hAB)) (le_refl _)))
    let resGap := elemGap T resElem aBound resCMin
    have hResGapPos : 0 < resGap := elemGap_pos T resElem aBound hResCMinPos
    let dvOut : Rational := resGap / (4 * algElemLipV T resElem aBound)
    have hDvPos : 0 < dvOut := div_pos_direct hResGapPos
      (mul_pos_direct (by decide +kernel) (rat_pos_of_one_le_cm (one_le_algElemLipV T resElem aBound)))
    let coeffStep : Rational := min (stepReq T aBound towerExcMin dvOut)
      (resGap / (4 * algElemLipA T resElem aBound))
    have hCSPos : 0 < coeffStep := Basic.lt_min (stepReq_pos T hDeg hAB hTExcPos hDvPos)
      (div_pos_direct hResGapPos
        (mul_pos_direct (by decide +kernel) (rat_pos_of_one_le_cm (one_le_algElemLipA T resElem aBound))))
    let sub := subdivideNonemptyRoute coeffStep hCSPos edge0 rest0
    let pts : List (Fin 1 → Canonical) := sub.val.map (fun t _ => t)
    cases hPts : pts with
    | nil =>
        exfalso
        have hH := sub.property.1
        cases hS : sub.val with
        | nil => rw [hS] at hH; cases hH
        | cons _ _ => dsimp only [pts] at hPts; rw [hS] at hPts; cases hPts
    | cons a1 rest =>
        have ha1Eq : a1 = fun _ => tStart := by
          have h1 : pts.head? = some (fun _ => tStart) := by
            dsimp only [pts]; rw [list_map_head_cm, sub.property.1]; rfl
          rw [hPts] at h1; injection h1
        have hLastEq : (a1 :: rest).getLast (by intro h; cases h) = fun _ => tEnd := by
          have h1 : pts.getLast? = some (fun _ => tEnd) := by
            dsimp only [pts]; rw [list_map_last_cm, sub.property.2.1]; rfl
          rw [hPts] at h1
          have hGL : ∀ (x : Fin 1 → Canonical) (xs : List (Fin 1 → Canonical)),
              (x :: xs).getLast? = some ((x :: xs).getLast (by intro h; cases h)) := by
            intro x xs; induction xs generalizing x with
            | nil => rfl
            | cons y ys ih => exact ih y
          rw [hGL a1 rest] at h1; injection h1
        have hB : ∀ a ∈ a1 :: rest, ∀ k, normSq (a k) ≤ aBound := fun a ha k => by
          rw [← hPts] at ha
          obtain ⟨w, hwMem, rfl⟩ := list_map_mem_elim_cm _ ha
          exact (normSq_le_boxBound amb w (sub.property.2.2.1 w hwMem)).trans (Basic.le_max_right 1 boxB)
        have hEL : ∀ a ∈ a1 :: rest, excLoopMin ≤ normSq (Eloop.eval a) := fun a ha => by
          rw [← hPts] at ha
          obtain ⟨w, hwMem, rfl⟩ := list_map_mem_elim_cm _ ha
          have hC := sub.property.2.2.2.1 w hwMem
          rwa [eval_denseOfBasePoly1] at hC
        have hG : ∀ a ∈ a1 :: rest, towerExcMin ≤ normSq ((integralTowerGapPoly T).eval a) := fun a ha =>
          normSq_factor_left_ge (integralTowerGapPoly T) outDen hAB a (hB a ha)
            (normSq_factor_left_ge (integralTowerGapPoly T * outDen) resDecomp.coeff hAB a (hB a ha) (hEL a ha))
        have hRC : ∀ a ∈ a1 :: rest, resCMin ≤ normSq (resDecomp.coeff.eval a) := fun a ha =>
          normSq_factor_right_ge (integralTowerGapPoly T * outDen) resDecomp.coeff hAB a (hB a ha) (hEL a ha)
        have hSteps : AdjacentSteps (StepClose coeffStep) (a1 :: rest) := by
          rw [← hPts]
          exact adjacentSteps_map_cm (fun t _ => t) (fun _ _ h _ => h) sub.property.2.2.2.2
        have hOutDenStart : outDen.eval (fun _ => tStart) ≠ 0 :=
          eval_ne_zero_right_of_mul (eval_ne_zero_left_of_mul hStart)
        have hOutDenEnd : outDen.eval (fun _ => tEnd) ≠ 0 :=
          eval_ne_zero_right_of_mul (eval_ne_zero_left_of_mul hEnd)
        have hNumStart : ApproxEq
            (mul (ofGaussian (outDen.eval (fun _ => tStart)))
              (branchOutput T outNum outDen (fun _ => tStart) vStart))
            (evalAlg ringEval T (fun _ => tStart) vStart outNum) := by
          unfold branchOutput
          have hInv : outDen.eval (fun _ => tStart) * (outDen.eval (fun _ => tStart))⁻¹ = 1 :=
            Canonical.mul_inv_cancel _ hOutDenStart
          have h1 := BallValue.mul_comm (ofGaussian (outDen.eval (fun _ => tStart)))
            (mul (evalAlg ringEval T (fun _ => tStart) vStart outNum)
              (ofGaussian (outDen.eval (fun _ => tStart))⁻¹))
          have h2 := BallValue.mul_assoc (evalAlg ringEval T (fun _ => tStart) vStart outNum)
            (ofGaussian (outDen.eval (fun _ => tStart))⁻¹) (ofGaussian (outDen.eval (fun _ => tStart)))
          have h3 : ApproxEq
              (mul (ofGaussian (outDen.eval (fun _ => tStart))⁻¹) (ofGaussian (outDen.eval (fun _ => tStart))))
              (ofGaussian 1) := by
            have := ringEval.embedding.ofGaussian_mul (outDen.eval (fun _ => tStart))⁻¹ (outDen.eval (fun _ => tStart))
            rw [mul_comm, hInv] at this; exact approxEq_symm this
          exact approxEq_trans h1
            (approxEq_trans h2
              (approxEq_trans (BallValue.mul_congr (approxEq_refl _) h3) (ringEval.mul_one _)))
        have hResStart : IsZero (evalAlg ringEval T (fun _ => tStart) vStart resElem) :=
          approxEq_trans (evalAlg_curveResidualElem ringEval T P tStart vStart hVStart outNum outDen _ hNumStart)
            (approxEq_trans (BallValue.mul_congr (approxEq_refl _) hRootStart) (ringEval.mul_zero _))
        have hV1 : ValidIntegral ringEval T a1 vStart := ha1Eq.symm ▸ hVStart
        have hRes1 : IsZero (evalAlg ringEval T a1 vStart resElem) := ha1Eq.symm ▸ hResStart
        let tr := transportChain T hDeg hAB hTExcPos hDvPos (Basic.min_le_left _ _) a1 rest hB hG hSteps vStart hV1
        have hResEndRaw := transportChain_preserves_resZero T hDeg resElem hAB hTExcPos hResCMinPos hDvPos
          hCSPos (Basic.min_le_left _ _) (le_refl _) (Basic.min_le_right _ _) a1 rest hB hG hRC hSteps vStart hV1 hRes1
        have hVEnd : ValidIntegral ringEval T (fun _ => tEnd) tr.val := hLastEq ▸ tr.property
        have hResEnd : IsZero (evalAlg ringEval T (fun _ => tEnd) tr.val resElem) := hLastEq ▸ hResEndRaw
        have hNumEnd : ApproxEq
            (mul (ofGaussian (outDen.eval (fun _ => tEnd)))
              (branchOutput T outNum outDen (fun _ => tEnd) tr.val))
            (evalAlg ringEval T (fun _ => tEnd) tr.val outNum) := by
          unfold branchOutput
          have hInv : outDen.eval (fun _ => tEnd) * (outDen.eval (fun _ => tEnd))⁻¹ = 1 :=
            Canonical.mul_inv_cancel _ hOutDenEnd
          have h1 := BallValue.mul_comm (ofGaussian (outDen.eval (fun _ => tEnd)))
            (mul (evalAlg ringEval T (fun _ => tEnd) tr.val outNum)
              (ofGaussian (outDen.eval (fun _ => tEnd))⁻¹))
          have h2 := BallValue.mul_assoc (evalAlg ringEval T (fun _ => tEnd) tr.val outNum)
            (ofGaussian (outDen.eval (fun _ => tEnd))⁻¹) (ofGaussian (outDen.eval (fun _ => tEnd)))
          have h3 : ApproxEq
              (mul (ofGaussian (outDen.eval (fun _ => tEnd))⁻¹) (ofGaussian (outDen.eval (fun _ => tEnd))))
              (ofGaussian 1) := by
            have := ringEval.embedding.ofGaussian_mul (outDen.eval (fun _ => tEnd))⁻¹ (outDen.eval (fun _ => tEnd))
            rw [mul_comm, hInv] at this; exact approxEq_symm this
          exact approxEq_trans h1
            (approxEq_trans h2
              (approxEq_trans (BallValue.mul_congr (approxEq_refl _) h3) (ringEval.mul_one _)))
        have hProdEnd0 : IsZero (mul (pow (ofGaussian (outDen.eval (fun _ => tEnd))) d)
            (evalCurveMonic ringEval P tEnd (branchOutput T outNum outDen (fun _ => tEnd) tr.val))) :=
          approxEq_trans
            (approxEq_symm (evalAlg_curveResidualElem ringEval T P tEnd tr.val hVEnd outNum outDen _ hNumEnd))
            hResEnd
        have hDenPowNz : ¬ IsZero (pow (ofGaussian (outDen.eval (fun _ => tEnd))) d) := fun hZ =>
          BallValue.ofGaussian_ne_zero hOutDenEnd (ringEval.isZero_of_pow_zero hZ)
        exact ⟨tr.val, hVEnd, zero_of_mul_zero_of_ne_zero hDenPowNz hProdEnd0⟩

/-! ## Section 4: Specializing an `IntegralTower n h r` at a Point to a Constant `RadicalFormula 0 h` -/

private def powRatExpr {arity : Nat} (e : RatExpr arity) : Nat → RatExpr arity
  | 0 => .const 1
  | k + 1 => .mul (powRatExpr e k) e

private theorem evalIn_powRatExpr {arity : Nat} (env : Fin arity → BallValue)
    (e : RatExpr arity) (v : BallValue) (he : e.EvalIn ringEval.toEvalStructure env v) :
    (k : Nat) → (powRatExpr e k).EvalIn ringEval.toEvalStructure env (pow v k)
  | 0 => .const 1 (pow v 0) (approxEq_refl _)
  | k + 1 => .mul (evalIn_powRatExpr env e v he k) he (approxEq_refl _)

private def liftRatExpr {j : Nat} : RatExpr j → RatExpr (j + 1)
  | .const c => .const c
  | .var i => .var i.castSucc
  | .add l r => .add (liftRatExpr l) (liftRatExpr r)
  | .neg e => .neg (liftRatExpr e)
  | .sub l r => .sub (liftRatExpr l) (liftRatExpr r)
  | .mul l r => .mul (liftRatExpr l) (liftRatExpr r)
  | .div n d => .div (liftRatExpr n) (liftRatExpr d)

private theorem evalIn_liftRatExpr {j : Nat} (env : Fin (j + 1) → BallValue)
    {e : RatExpr j} {v : BallValue}
    (he : e.EvalIn ringEval.toEvalStructure (fun i => env i.castSucc) v) :
    (liftRatExpr e).EvalIn ringEval.toEvalStructure env v := by
  induction he with
  | const c w h => exact .const c w h
  | var i w h => exact .var i.castSucc w h
  | add _ _ h ihl ihr => exact .add ihl ihr h
  | neg _ h ihe => exact .neg ihe h
  | sub _ _ h ihl ihr => exact .sub ihl ihr h
  | mul _ _ h ihl ihr => exact .mul ihl ihr h
  | div _ _ hNz h ihn ihd => exact .div ihn ihd hNz h

private def basisRatExpr {n : Nat} : {j r : Nat} → IntegralTower n j r → Fin r → RatExpr j
  | 0, 1, .nil, _ => .const 1
  | j + 1, _, .snoc (r := r) base _ _ _, idx =>
      let q := idx.val / r
      let i : Fin r := ⟨idx.val % r, Nat.mod_lt idx.val base.rank_pos⟩
      .mul (liftRatExpr (basisRatExpr base i)) (powRatExpr (.var ⟨j, Nat.lt_succ_self j⟩) q)

private theorem combineEnv_zero_eq {j : Nat} (v : Fin j → BallValue) (i : Fin (0 + j)) :
    combineEnv Fin.elim0 v i = v ⟨i.val, by omega0⟩ := by
  unfold combineEnv
  have hNot : ¬ i.val < 0 := Nat.not_lt_zero i.val
  rw [dite_eq_right hNot]
  rfl

private theorem evalIn_basisRatExpr {n : Nat} : {j r : Nat} → (T : IntegralTower n j r) →
    (v : Fin j → BallValue) → (idx : Fin r) →
    (basisRatExpr T idx).EvalIn ringEval.toEvalStructure v (evalBasis ringEval T v idx)
  | 0, 1, .nil, _, _ => .const 1 (ofGaussian 1) (approxEq_refl _)
  | j + 1, _, .snoc (r := r) base _ _ _, v, idx =>
      .mul
        (evalIn_liftRatExpr v (evalIn_basisRatExpr base (fun k => v k.castSucc)
          ⟨idx.val % r, Nat.mod_lt idx.val base.rank_pos⟩))
        (evalIn_powRatExpr v (.var ⟨j, Nat.lt_succ_self j⟩) (v ⟨j, Nat.lt_succ_self j⟩)
          (.var ⟨j, Nat.lt_succ_self j⟩ _ (approxEq_refl _)) (idx.val / r))
        (approxEq_refl _)

private def sumFinRatExpr {arity : Nat} : {m : Nat} → (Fin m → RatExpr arity) → RatExpr arity
  | 0, _ => .const 0
  | _ + 1, f => .add (f 0) (sumFinRatExpr fun i => f i.succ)

private theorem evalIn_sumFinRatExpr {arity : Nat} (env : Fin arity → BallValue) :
    {m : Nat} → (f : Fin m → RatExpr arity) → (g : Fin m → BallValue) →
    (∀ i, (f i).EvalIn ringEval.toEvalStructure env (g i)) →
    (sumFinRatExpr f).EvalIn ringEval.toEvalStructure env (ringEval.sumFin g)
  | 0, _, _, _ => .const 0 (ofGaussian 0) (approxEq_refl (ofGaussian 0))
  | _ + 1, f, g, hfg =>
      .add (hfg 0)
        (evalIn_sumFinRatExpr env (fun i => f i.succ) (fun i => g i.succ) (fun i => hfg i.succ))
        (approxEq_refl _)

private def castZeroAddRatExpr {j : Nat} : RatExpr j → RatExpr (0 + j)
  | .const c => .const c
  | .var i => .var ⟨i.val, by omega0⟩
  | .add l r => .add (castZeroAddRatExpr l) (castZeroAddRatExpr r)
  | .neg e => .neg (castZeroAddRatExpr e)
  | .sub l r => .sub (castZeroAddRatExpr l) (castZeroAddRatExpr r)
  | .mul l r => .mul (castZeroAddRatExpr l) (castZeroAddRatExpr r)
  | .div n d => .div (castZeroAddRatExpr n) (castZeroAddRatExpr d)

private theorem evalIn_castZeroAddRatExpr {j : Nat} (v : Fin j → BallValue)
    {e : RatExpr j} {val : BallValue}
    (he : e.EvalIn ringEval.toEvalStructure v val) :
    (castZeroAddRatExpr e).EvalIn ringEval.toEvalStructure (combineEnv Fin.elim0 v) val := by
  induction he with
  | const c w h => exact .const c w h
  | var i w h =>
      refine .var ⟨i.val, by omega0⟩ w ?_
      rw [combineEnv_zero_eq]; exact h
  | add _ _ h ihl ihr => exact .add ihl ihr h
  | neg _ h ihe => exact .neg ihe h
  | sub _ _ h ihl ihr => exact .sub ihl ihr h
  | mul _ _ h ihl ihr => exact .mul ihl ihr h
  | div _ _ hNz h ihn ihd => exact .div ihn ihd hNz h

/-- Specialize an algebra element `w : AlgElem n r` at a fixed point `a : Fin n → Canonical`
into a constant-coefficient `RatExpr (0 + j)`. -/
def specializeAlgElemRatExpr {n j r : Nat} (T : IntegralTower n j r)
    (a : Fin n → Canonical) (w : AlgElem n r) : RatExpr (0 + j) :=
  castZeroAddRatExpr (sumFinRatExpr fun idx : Fin r =>
    .mul (.const ((w idx).eval a)) (basisRatExpr T idx))

/-- `specializeAlgElemRatExpr` evaluates in `BallValue` to `evalAlg ringEval T a v w`. -/
theorem evalIn_specializeAlgElemRatExpr {n j r : Nat} (T : IntegralTower n j r)
    (a : Fin n → Canonical) (v : Fin j → BallValue) (w : AlgElem n r) :
    (specializeAlgElemRatExpr T a w).EvalIn ringEval.toEvalStructure (combineEnv Fin.elim0 v)
      (evalAlg ringEval T a v w) := by
  unfold specializeAlgElemRatExpr evalAlg
  apply evalIn_castZeroAddRatExpr v
  apply evalIn_sumFinRatExpr v
  intro idx
  exact .mul (.const _ _ (approxEq_refl _)) (evalIn_basisRatExpr T v idx) (approxEq_refl _)

/-- Specialize any `IntegralTower n h r` at a fixed parameter point `a : Fin n → Canonical`
into a constant `RadicalTower 0 h`. -/
@[expose] def specializeIntegralTower {n : Nat} : {h r : Nat} →
    (T : IntegralTower n h r) → AllDegGeTwo T → (Fin n → Canonical) → RadicalTower 0 h
  | 0, 1, .nil, _, _ => .nil
  | _ + 1, _, .snoc base d _ rel, hDeg, a =>
      .snoc (specializeIntegralTower base hDeg.1 a)
        ⟨d, hDeg.2, specializeAlgElemRatExpr base a rel⟩

/-- Any `ValidIntegral` tuple `v` for `T` at `a` is a valid `BallValue` evaluation of
`specializeIntegralTower T hDeg a`. -/
theorem validIn_specializeIntegralTower {n : Nat} : {h r : Nat} →
    (T : IntegralTower n h r) → (hDeg : AllDegGeTwo T) → (a : Fin n → Canonical) →
    (v : Fin h → BallValue) → ValidIntegral ringEval T a v →
    (specializeIntegralTower T hDeg a).ValidIn ringEval.toEvalStructure Fin.elim0 v
  | 0, 1, .nil, _, _, _, _ => True.intro
  | _ + 1, _, .snoc base _ _ rel, hDeg, a, v, hVal =>
      ⟨validIn_specializeIntegralTower base hDeg.1 a (fun i => v i.castSucc) hVal.1,
        evalAlg ringEval base a (fun i => v i.castSucc) rel,
        evalIn_specializeAlgElemRatExpr base a (fun i => v i.castSucc) rel,
        hVal.2⟩

/-- Specialize `(T, outNum, outDen)` at a fixed point `a` with optional Gaussian-rational
output scale `scale : Canonical` into a constant `RadicalFormula 0 h`. -/
@[expose] def specializeIntegralTowerFormula {n h r : Nat} (T : IntegralTower n h r)
    (hDeg : AllDegGeTwo T) (outNum : AlgElem n r) (outDen : BasePoly n)
    (a : Fin n → Canonical) (scale : Canonical) : RadicalFormula 0 h where
  tower := specializeIntegralTower T hDeg a
  output := .mul (.const scale) (.mul (specializeAlgElemRatExpr T a outNum) (.const (outDen.eval a)⁻¹))

/-- `specializeIntegralTowerFormula` evaluates at `v` to `scale * branchOutput T outNum outDen a v`. -/
theorem evalIn_specializeIntegralTowerFormula {n h r : Nat} (T : IntegralTower n h r)
    (hDeg : AllDegGeTwo T) (outNum : AlgElem n r) (outDen : BasePoly n)
    (a : Fin n → Canonical) (scale : Canonical) (v : Fin h → BallValue) :
    (specializeIntegralTowerFormula T hDeg outNum outDen a scale).output.EvalIn
      ringEval.toEvalStructure (combineEnv Fin.elim0 v)
      (mul (ofGaussian scale) (branchOutput T outNum outDen a v)) := by
  unfold specializeIntegralTowerFormula branchOutput
  exact .mul (.const scale (ofGaussian scale) (approxEq_refl (ofGaussian scale)))
    (.mul (evalIn_specializeAlgElemRatExpr T a v outNum)
      (.const (outDen.eval a)⁻¹ (ofGaussian (outDen.eval a)⁻¹) (approxEq_refl (ofGaussian (outDen.eval a)⁻¹)))
      (approxEq_refl _))
    (approxEq_refl _)

/-! ## Section 5: Reusable One-Parameter Curve-Monodromy Obstruction Harness -/

private theorem ofGaussian_sub_cm (c1 c2 : Canonical) :
    ApproxEq (ofGaussian (c1 - c2)) (sub (ofGaussian c1) (ofGaussian c2)) := by
  have hSubEq : c1 - c2 = c1 + (-c2) := by ring1
  rw [hSubEq]
  exact approxEq_trans (ringEval.embedding.ofGaussian_add c1 (-c2))
    (approxEq_trans (BallValue.add_congr (approxEq_refl _) (ringEval.embedding.ofGaussian_neg c2))
      (approxEq_symm (ringEval.arithmetic.sub_eq_add_neg _ _)))

private theorem prodFin_zero_of_factor {m : Nat} (f : Fin m → BallValue) (idx : Fin m)
    (h0 : IsZero (f idx)) : IsZero (prodFin f) := by
  induction m with
  | zero => exact Fin.elim0 idx
  | succ m ihm =>
      unfold prodFin
      cases idx using Fin.cases with
      | zero => exact approxEq_trans (BallValue.mul_congr h0 (approxEq_refl _)) (ringEval.zero_mul _)
      | succ j =>
          have hRec := ihm (fun i => f i.succ) j h0
          exact approxEq_trans (BallValue.mul_congr (approxEq_refl _) hRec) (ringEval.mul_zero _)

private def findMatchingGaussianRoot {d : Nat} (roots : Fin d → Canonical)
    {sep : Rational} (hSepPos : 0 < sep)
    (hSep : ∀ i j : Fin d, i ≠ j → sep ≤ normSq (roots i - roots j))
    (z : BallValue) (hz : IsZero (prodFin fun k : Fin d => sub z (ofGaussian (roots k)))) :
    { k : Fin d // ApproxEq z (ofGaussian (roots k)) } :=
  let rBall : Fin d → BallValue := fun k => ofGaussian (roots k)
  let cBall : Fin d → BallValue := vietaCoeffsBall rBall
  findMatchingRoot cBall rBall hSepPos
    (fun k => approxEq_trans (evalMonicBall_vietaCoeffsBall rBall (rBall k))
      (prodFin_zero_of_factor _ k (BallValue.sub_self (rBall k))))
    (fun i j hNe =>
      BallValue.NormSqGe.congr (ofGaussian_sub_cm (roots i) (roots j))
        (BallValue.NormSqGe.mono (BallValue.NormSqGe.ofGaussian (roots i - roots j)) (hSep i j hNe)))
    z (approxEq_trans (evalMonicBall_vietaCoeffsBall rBall z) hz)

set_option genInjectivity false in
/-- Length-matching and start/end boundary laws for a certified root-tracking loop. -/
structure CertifiedCurveLoopEndpoints {d : Nat} (t0 : Canonical) (roots0 : Fin d → Canonical)
    (perm : Bijection d d) (vertices : List Canonical) (tracked : List (Fin d → Canonical)) : Prop where
  /-- Equal list lengths. -/
  len_eq : tracked.length = vertices.length
  /-- Loop starts at `t0`. -/
  starts_t : vertices.head? = some t0
  /-- Loop ends at `t0`. -/
  ends_t : vertices.getLast? = some t0
  /-- Tracked roots start at `roots0`. -/
  starts_roots : tracked.head? = some roots0
  /-- Tracked roots end at `fun k => roots0 (perm.forward k)`. -/
  ends_roots : tracked.getLast? = some (fun k => roots0 (perm.forward k))

set_option genInjectivity false in
/-- Boundedness, clearance, step-size and root-specification laws for a certified root-tracking loop. -/
structure CertifiedCurveLoopTrackLaws {d : Nat} (P : CurveFamily d) (Eloop : BasePoly 1)
    (aBound excMin sepMin coeffStep : Rational) (vertices : List Canonical)
    (tracked : List (Fin d → Canonical)) : Prop where
  /-- All vertices stay inside `normSq t ≤ aBound`. -/
  bounded : ∀ t ∈ vertices, normSq t ≤ aBound
  /-- All vertices clear `Eloop` by at least `excMin`. -/
  clear : ∀ t ∈ vertices, excMin ≤ normSq (Eloop.eval (fun _ => t))
  /-- Consecutive parameter vertices move by at most `coeffStep`. -/
  small_t : AdjacentSteps (fun t1 t2 => normSq (t2 - t1) ≤ coeffStep) vertices
  /-- At every paired `(t, rs)`, `rs` are `sepMin`-separated roots of `P(z, t) = 0`. -/
  roots_spec : ∀ p ∈ List.zip vertices tracked,
    (∀ i j : Fin d, i ≠ j → sepMin ≤ normSq (p.2 i - p.2 j)) ∧
    (∀ z : BallValue, ApproxEq (evalCurveMonic ringEval P p.1 z)
      (prodFin fun k : Fin d => sub z (ofGaussian (p.2 k))))
  /-- Consecutive tracked roots move by at most `sepMin / 16`. -/
  small_roots : AdjacentSteps (fun r1 r2 => ∀ k : Fin d, normSq (r2 k - r1 k) ≤ sepMin / 16) tracked

set_option genInjectivity false in
/-- A certified finite root-tracking loop in the `t`-plane for a 1-parameter monic family `P(z, t)`:
a vertex chain starting and ending at `t0`, clearing `Eloop` by at least `excMin`, moving by at
most `coeffStep` per step, together with `sepMin`-separated roots at every vertex moving by at
most `sepMin / 16` per step and permuting the base roots `roots0` by `perm`. -/
structure CertifiedCurveLoop {d : Nat} (P : CurveFamily d) (t0 : Canonical) (roots0 : Fin d → Canonical)
    (Eloop : BasePoly 1) (aBound excMin sepMin coeffStep : Rational) (perm : Bijection d d) where
  /-- Parameter vertices starting and ending at `t0`. -/
  vertices : List Canonical
  /-- Tracked roots at each vertex (same length as `vertices`). -/
  tracked : List (Fin d → Canonical)
  /-- Length-matching and start/end boundary laws. -/
  endpoints : CertifiedCurveLoopEndpoints t0 roots0 perm vertices tracked
  /-- Boundedness, clearance, step-size and root-specification laws. -/
  trackLaws : CertifiedCurveLoopTrackLaws P Eloop aBound excMin sepMin coeffStep vertices tracked

namespace CertifiedCurveLoop

/-- Equal list lengths. -/
theorem len_eq {d : Nat} {P : CurveFamily d} {t0 : Canonical} {roots0 : Fin d → Canonical}
    {Eloop : BasePoly 1} {aBound excMin sepMin coeffStep : Rational} {perm : Bijection d d}
    (loop : CertifiedCurveLoop P t0 roots0 Eloop aBound excMin sepMin coeffStep perm) :
    loop.tracked.length = loop.vertices.length :=
  loop.endpoints.len_eq

/-- Loop starts at `t0`. -/
theorem starts_t {d : Nat} {P : CurveFamily d} {t0 : Canonical} {roots0 : Fin d → Canonical}
    {Eloop : BasePoly 1} {aBound excMin sepMin coeffStep : Rational} {perm : Bijection d d}
    (loop : CertifiedCurveLoop P t0 roots0 Eloop aBound excMin sepMin coeffStep perm) :
    loop.vertices.head? = some t0 :=
  loop.endpoints.starts_t

/-- Loop ends at `t0`. -/
theorem ends_t {d : Nat} {P : CurveFamily d} {t0 : Canonical} {roots0 : Fin d → Canonical}
    {Eloop : BasePoly 1} {aBound excMin sepMin coeffStep : Rational} {perm : Bijection d d}
    (loop : CertifiedCurveLoop P t0 roots0 Eloop aBound excMin sepMin coeffStep perm) :
    loop.vertices.getLast? = some t0 :=
  loop.endpoints.ends_t

/-- Tracked roots start at `roots0`. -/
theorem starts_roots {d : Nat} {P : CurveFamily d} {t0 : Canonical} {roots0 : Fin d → Canonical}
    {Eloop : BasePoly 1} {aBound excMin sepMin coeffStep : Rational} {perm : Bijection d d}
    (loop : CertifiedCurveLoop P t0 roots0 Eloop aBound excMin sepMin coeffStep perm) :
    loop.tracked.head? = some roots0 :=
  loop.endpoints.starts_roots

/-- Tracked roots end at `fun k => roots0 (perm.forward k)`. -/
theorem ends_roots {d : Nat} {P : CurveFamily d} {t0 : Canonical} {roots0 : Fin d → Canonical}
    {Eloop : BasePoly 1} {aBound excMin sepMin coeffStep : Rational} {perm : Bijection d d}
    (loop : CertifiedCurveLoop P t0 roots0 Eloop aBound excMin sepMin coeffStep perm) :
    loop.tracked.getLast? = some (fun k => roots0 (perm.forward k)) :=
  loop.endpoints.ends_roots

/-- All vertices stay inside `normSq t ≤ aBound`. -/
theorem bounded {d : Nat} {P : CurveFamily d} {t0 : Canonical} {roots0 : Fin d → Canonical}
    {Eloop : BasePoly 1} {aBound excMin sepMin coeffStep : Rational} {perm : Bijection d d}
    (loop : CertifiedCurveLoop P t0 roots0 Eloop aBound excMin sepMin coeffStep perm) :
    ∀ t ∈ loop.vertices, normSq t ≤ aBound :=
  loop.trackLaws.bounded

/-- All vertices clear `Eloop` by at least `excMin`. -/
theorem clear {d : Nat} {P : CurveFamily d} {t0 : Canonical} {roots0 : Fin d → Canonical}
    {Eloop : BasePoly 1} {aBound excMin sepMin coeffStep : Rational} {perm : Bijection d d}
    (loop : CertifiedCurveLoop P t0 roots0 Eloop aBound excMin sepMin coeffStep perm) :
    ∀ t ∈ loop.vertices, excMin ≤ normSq (Eloop.eval (fun _ => t)) :=
  loop.trackLaws.clear

/-- Consecutive parameter vertices move by at most `coeffStep`. -/
theorem small_t {d : Nat} {P : CurveFamily d} {t0 : Canonical} {roots0 : Fin d → Canonical}
    {Eloop : BasePoly 1} {aBound excMin sepMin coeffStep : Rational} {perm : Bijection d d}
    (loop : CertifiedCurveLoop P t0 roots0 Eloop aBound excMin sepMin coeffStep perm) :
    AdjacentSteps (fun t1 t2 => normSq (t2 - t1) ≤ coeffStep) loop.vertices :=
  loop.trackLaws.small_t

/-- At every paired `(t, rs)`, `rs` are `sepMin`-separated roots of `P(z, t) = 0`. -/
theorem roots_spec {d : Nat} {P : CurveFamily d} {t0 : Canonical} {roots0 : Fin d → Canonical}
    {Eloop : BasePoly 1} {aBound excMin sepMin coeffStep : Rational} {perm : Bijection d d}
    (loop : CertifiedCurveLoop P t0 roots0 Eloop aBound excMin sepMin coeffStep perm) :
    ∀ p ∈ List.zip loop.vertices loop.tracked,
      (∀ i j : Fin d, i ≠ j → sepMin ≤ normSq (p.2 i - p.2 j)) ∧
      (∀ z : BallValue, ApproxEq (evalCurveMonic ringEval P p.1 z)
        (prodFin fun k : Fin d => sub z (ofGaussian (p.2 k)))) :=
  loop.trackLaws.roots_spec

/-- Consecutive tracked roots move by at most `sepMin / 16`. -/
theorem small_roots {d : Nat} {P : CurveFamily d} {t0 : Canonical} {roots0 : Fin d → Canonical}
    {Eloop : BasePoly 1} {aBound excMin sepMin coeffStep : Rational} {perm : Bijection d d}
    (loop : CertifiedCurveLoop P t0 roots0 Eloop aBound excMin sepMin coeffStep perm) :
    AdjacentSteps (fun r1 r2 => ∀ k : Fin d, normSq (r2 k - r1 k) ≤ sepMin / 16) loop.tracked :=
  loop.trackLaws.small_roots

end CertifiedCurveLoop

set_option genInjectivity false in
/-- Positive rational scale thresholds for tracking a curve root along a subdivided loop. -/
private structure CurveTrackingScales where
  /-- Uniform base-coordinate norm-squared bound (`≥ 1`). -/
  aBound : Rational
  /-- Tower exceptional-polynomial lower bound. -/
  towerExcMin : Rational
  /-- Output denominator lower bound. -/
  outDenMin : Rational
  /-- Residual characteristic-polynomial lowest-coefficient lower bound. -/
  resCMin : Rational
  /-- Minimum root separation squared. -/
  sepMin : Rational
  /-- Per-step vertical tower movement budget. -/
  dvOut : Rational
  /-- Per-step base-coordinate movement budget. -/
  coeffStep : Rational

set_option genInjectivity false in
/-- Positivity and unit-floor witnesses for a `CurveTrackingScales` configuration. -/
private structure CurveTrackingScalesPos (sc : CurveTrackingScales) : Prop where
  /-- `1 ≤ sc.aBound`. -/
  aBound : 1 ≤ sc.aBound
  /-- `0 < sc.towerExcMin`. -/
  towerExcMin : 0 < sc.towerExcMin
  /-- `0 < sc.outDenMin`. -/
  outDenMin : 0 < sc.outDenMin
  /-- `0 < sc.resCMin`. -/
  resCMin : 0 < sc.resCMin
  /-- `0 < sc.sepMin`. -/
  sepMin : 0 < sc.sepMin
  /-- `0 < sc.dvOut`. -/
  dvOut : 0 < sc.dvOut
  /-- `0 < sc.coeffStep`. -/
  coeffStep : 0 < sc.coeffStep

set_option genInjectivity false in
/-- Step-size and Lipschitz-margin bounds ensuring one tower step tracks a curve root along a chain. -/
private structure CurveTrackingBounds {d h r : Nat} (T : IntegralTower 1 h r) (P : CurveFamily d)
    (outNum : AlgElem 1 r) (outDen : BasePoly 1) (sc : CurveTrackingScales) : Prop where
  /-- Coefficient step fits the tower continuation requirement. -/
  stepLe : sc.coeffStep ≤ stepReq T sc.aBound sc.towerExcMin sc.dvOut
  /-- Vertical move fits the curve residual gap margin. -/
  dvRes : sc.dvOut ≤ elemGap T (curveResidualElem T P outNum outDen) sc.aBound sc.resCMin /
    (4 * algElemLipV T (curveResidualElem T P outNum outDen) sc.aBound)
  /-- Coefficient move fits the curve residual gap margin. -/
  csRes : sc.coeffStep ≤ elemGap T (curveResidualElem T P outNum outDen) sc.aBound sc.resCMin /
    (4 * algElemLipA T (curveResidualElem T P outNum outDen) sc.aBound)
  /-- Vertical move fits the output-branch separation margin. -/
  dvOut : sc.dvOut ≤ (sc.sepMin * sc.outDenMin) / (128 * algElemLipV T outNum sc.aBound)
  /-- Coefficient move fits the numerator output-branch separation margin. -/
  csOut1 : sc.coeffStep ≤ (sc.sepMin * sc.outDenMin) / (128 * algElemLipA T outNum sc.aBound)
  /-- Coefficient move fits the denominator output-branch separation margin. -/
  csOut2 : sc.coeffStep ≤ (sc.sepMin * (sc.outDenMin * sc.outDenMin)) /
    (64 * algElemBound T outNum sc.aBound * (lipschitzSqBound outDen sc.aBound + 1))

private theorem transportChain_tracks_curve_root {d h r : Nat}
    (T : IntegralTower 1 h r) (hDeg : AllDegGeTwo T) (P : CurveFamily d)
    (outNum : AlgElem 1 r) (outDen : BasePoly 1)
    {sc : CurveTrackingScales} (hPos : CurveTrackingScalesPos sc)
    (hBounds : CurveTrackingBounds T P outNum outDen sc)
    (t1 : Canonical) (tRest : List Canonical)
    (r1 : Fin d → Canonical) (rRest : List (Fin d → Canonical))
    (hLen : rRest.length = tRest.length)
    (hB : ∀ t ∈ t1 :: tRest, normSq t ≤ sc.aBound)
    (hG : ∀ t ∈ t1 :: tRest, sc.towerExcMin ≤ normSq ((integralTowerGapPoly T).eval (fun _ => t)))
    (hDen : ∀ t ∈ t1 :: tRest, sc.outDenMin ≤ normSq (outDen.eval (fun _ => t)))
    (hRC : ∀ t ∈ t1 :: tRest, sc.resCMin ≤ normSq ((lowestTermDecomp
      (charPoly (mulMat T (curveResidualElem T P outNum outDen)))
      (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff.eval (fun _ => t)))
    (hStepsT : AdjacentSteps (fun a b => normSq (b - a) ≤ sc.coeffStep) (t1 :: tRest))
    (hSpec : ∀ p ∈ List.zip (t1 :: tRest) (r1 :: rRest),
      (∀ i j : Fin d, i ≠ j → sc.sepMin ≤ normSq (p.2 i - p.2 j)) ∧
      (∀ z : BallValue, ApproxEq (evalCurveMonic ringEval P p.1 z)
        (prodFin fun k : Fin d => sub z (ofGaussian (p.2 k)))))
    (hStepsR : AdjacentSteps (fun u w => ∀ k : Fin d, normSq (w k - u k) ≤ sc.sepMin / 16) (r1 :: rRest))
    (v : Fin h → BallValue) (hVal : ValidIntegral ringEval T (fun _ => t1) v)
    (k : Fin d)
    (hMatch : ApproxEq (branchOutput T outNum outDen (fun _ => t1) v) (ofGaussian (r1 k))) :
    ApproxEq
      (branchOutput T outNum outDen
        (((t1 :: tRest).map (fun t _ => t)).getLast (by intro h; cases h))
        (transportChain T hDeg hPos.aBound hPos.towerExcMin hPos.dvOut hBounds.stepLe
          (fun _ => t1) (tRest.map (fun t _ => t))
          (fun a ha _ => by
            cases ha with
            | head => exact hB t1 (.head _)
            | tail _ ht =>
                obtain ⟨w, hw, rfl⟩ := list_map_mem_elim_cm _ ht
                exact hB w (.tail _ hw))
          (fun a ha => by
            cases ha with
            | head => exact hG t1 (.head _)
            | tail _ ht =>
                obtain ⟨w, hw, rfl⟩ := list_map_mem_elim_cm _ ht
                exact hG w (.tail _ hw))
          (adjacentSteps_map_cm (fun t _ => t) (fun _ _ h _ => h) hStepsT) v hVal).val)
      (ofGaussian (((r1 :: rRest).getLast (by intro h; cases h)) k)) := by
  rcases sc with ⟨aBound, towerExcMin, outDenMin, resCMin, sepMin, dvOut, coeffStep⟩
  rcases hPos with ⟨hAB, hTExc, hDenMin, hResC, hSep, hDv, hCS⟩
  induction tRest generalizing t1 r1 rRest v with
  | nil =>
      cases rRest with
      | nil =>
          change ApproxEq (branchOutput T outNum outDen (fun _ => t1)
            (transportChain T hDeg hAB hTExc hDv hBounds.stepLe (fun _ => t1) [] _ _ _ v hVal).val)
            (ofGaussian (r1 k))
          rw [transportChain_nil]
          exact hMatch
      | cons _ _ => cases hLen
  | cons t2 tTail ih =>
      cases rRest with
      | nil => cases hLen
      | cons r2 rTail =>
      let resElem := curveResidualElem T P outNum outDen
      let gap := elemGap T resElem aBound resCMin
      have hGapPos : 0 < gap := elemGap_pos T resElem aBound hResC
      have hDen1Pos : 0 < normSq (outDen.eval (fun _ => t1)) := lt_of_lt_of_le hDenMin (hDen t1 (.head _))
      have hDen2Pos : 0 < normSq (outDen.eval (fun _ => t2)) := lt_of_lt_of_le hDenMin (hDen t2 (.tail _ (.head _)))
      have hDen1Ne : outDen.eval (fun _ => t1) ≠ 0 := fun h0 => by
        rw [h0, normSq_zero] at hDen1Pos; exact not_le_of_gt hDen1Pos (le_refl 0)
      have hDen2Ne : outDen.eval (fun _ => t2) ≠ 0 := fun h0 => by
        rw [h0, normSq_zero] at hDen2Pos; exact not_le_of_gt hDen2Pos (le_refl 0)
      -- 1. Residual is zero at `t1`, hence stays zero after one `stepTower` step to `t2`:
      have hEvMonic1 : IsZero (evalCurveMonic ringEval P t1 (branchOutput T outNum outDen (fun _ => t1) v)) := by
        have hS1 := (hSpec (t1, r1) (.head _)).2 (branchOutput T outNum outDen (fun _ => t1) v)
        have hFactor0 : IsZero (sub (branchOutput T outNum outDen (fun _ => t1) v) (ofGaussian (r1 k))) :=
          approxEq_trans (BallValue.sub_congr hMatch (approxEq_refl _)) (BallValue.sub_self _)
        exact approxEq_trans hS1 (prodFin_zero_of_factor _ k hFactor0)
      have hNum1 : ApproxEq
          (mul (ofGaussian (outDen.eval (fun _ => t1))) (branchOutput T outNum outDen (fun _ => t1) v))
          (evalAlg ringEval T (fun _ => t1) v outNum) := by
        unfold branchOutput
        have hInv := Canonical.mul_inv_cancel _ hDen1Ne
        have h3 : ApproxEq (mul (ofGaussian (outDen.eval (fun _ => t1))⁻¹) (ofGaussian (outDen.eval (fun _ => t1))))
            (ofGaussian 1) := by
          have := ringEval.embedding.ofGaussian_mul (outDen.eval (fun _ => t1))⁻¹ (outDen.eval (fun _ => t1))
          rw [mul_comm, hInv] at this; exact approxEq_symm this
        exact approxEq_trans (BallValue.mul_comm _ _)
          (approxEq_trans (BallValue.mul_assoc _ _ _)
            (approxEq_trans (BallValue.mul_congr (approxEq_refl _) h3) (ringEval.mul_one _)))
      have hRes1 : IsZero (evalAlg ringEval T (fun _ => t1) v resElem) :=
        approxEq_trans (evalAlg_curveResidualElem ringEval T P t1 v hVal outNum outDen _ hNum1)
          (approxEq_trans (BallValue.mul_congr (approxEq_refl _) hEvMonic1) (ringEval.mul_zero _))
      let s := stepTower T hDeg hAB hTExc hDv (fun _ => t1) (fun _ => t2)
        (fun _ => hB t1 (.head _)) (fun _ => hB t2 (.tail _ (.head _)))
        (hG t1 (.head _)) (hG t2 (.tail _ (.head _)))
        (fun _ => hStepsT.1.trans hBounds.stepLe) v hVal
      have hRes2 : IsZero (evalAlg ringEval T (fun _ => t2) s.val resElem) := by
        have hDiff := evalAlg_sub_normSqLe T resElem hAB hCS.le hDv.le (fun _ => t1) (fun _ => t2)
          (fun _ => hB t1 (.head _)) (fun _ => hB t2 (.tail _ (.head _))) (fun _ => hStepsT.1)
          v s.val hVal s.property.1 (fun i => BallValue.NormSqLe.mono (s.property.2 i) (Basic.min_le_left _ _))
        have hHalf := BallValue.NormSqLe.mono hDiff
          (res_step_lt_gap_cm (one_le_algElemLipA T resElem aBound)
            (one_le_algElemLipV T resElem aBound) hBounds.csRes hBounds.dvRes)
        apply isZero_of_not_not; intro hNz
        have hGe := algElem_dichotomy T resElem hAB hResC (fun _ => t2)
          (fun _ => hB t2 (.tail _ (.head _))) (hRC t2 (.tail _ (.head _))) s.val s.property.1 hNz
        have hLe : NormSqLe (evalAlg ringEval T (fun _ => t2) s.val resElem) (gap / 2) :=
          BallValue.NormSqLe.congr
            (approxEq_trans (BallValue.sub_congr (approxEq_refl _) hRes1) (BallValue.sub_zero _)) hHalf
        exact false_of_normSqLe_and_normSqGe (half_lt_self_cm hGapPos) hLe hGe
      -- 2. At `t2`, `branchOutput` vanishes on `∏ (z - r2 j)`, hence matches some `r2 j`:
      have hNum2 : ApproxEq
          (mul (ofGaussian (outDen.eval (fun _ => t2))) (branchOutput T outNum outDen (fun _ => t2) s.val))
          (evalAlg ringEval T (fun _ => t2) s.val outNum) := by
        unfold branchOutput
        have hInv := Canonical.mul_inv_cancel _ hDen2Ne
        have h3 : ApproxEq (mul (ofGaussian (outDen.eval (fun _ => t2))⁻¹) (ofGaussian (outDen.eval (fun _ => t2))))
            (ofGaussian 1) := by
          have := ringEval.embedding.ofGaussian_mul (outDen.eval (fun _ => t2))⁻¹ (outDen.eval (fun _ => t2))
          rw [mul_comm, hInv] at this; exact approxEq_symm this
        exact approxEq_trans (BallValue.mul_comm _ _)
          (approxEq_trans (BallValue.mul_assoc _ _ _)
            (approxEq_trans (BallValue.mul_congr (approxEq_refl _) h3) (ringEval.mul_one _)))
      have hProd20 : IsZero (mul (pow (ofGaussian (outDen.eval (fun _ => t2))) d)
          (evalCurveMonic ringEval P t2 (branchOutput T outNum outDen (fun _ => t2) s.val))) :=
        approxEq_trans
          (approxEq_symm (evalAlg_curveResidualElem ringEval T P t2 s.val s.property.1 outNum outDen _ hNum2))
          hRes2
      have hDen2PowNz : ¬ IsZero (pow (ofGaussian (outDen.eval (fun _ => t2))) d) := fun hZ =>
        BallValue.ofGaussian_ne_zero hDen2Ne (ringEval.isZero_of_pow_zero hZ)
      have hCurve20 := zero_of_mul_zero_of_ne_zero hDen2PowNz hProd20
      obtain ⟨j, hjMatch⟩ := findMatchingGaussianRoot r2 hSep (hSpec (t2, r2) (.tail _ (.head _))).1
        (branchOutput T outNum outDen (fun _ => t2) s.val)
        (approxEq_trans (approxEq_symm ((hSpec (t2, r2) (.tail _ (.head _))).2 _)) hCurve20)
      -- 3. Bound `normSq (r2 j - r2 k) < sepMin`, forcing `j = k`!
      have hOutMove : NormSqLe
          (sub (branchOutput T outNum outDen (fun _ => t2) s.val)
            (branchOutput T outNum outDen (fun _ => t1) v)) (sepMin / 16) := by
        -- Use `branchOutput_sub_normSqLe`: `outNum(t2, s)/outDen(t2) - outNum(t1, v)/outDen(t1)`
        let n1 := evalAlg ringEval T (fun _ => t1) v outNum
        let n2 := evalAlg ringEval T (fun _ => t2) s.val outNum
        let d1 := outDen.eval (fun _ => t1)
        let d2 := outDen.eval (fun _ => t2)
        have hSplit : ApproxEq
            (sub (branchOutput T outNum outDen (fun _ => t2) s.val)
              (branchOutput T outNum outDen (fun _ => t1) v))
            (add (mul (sub n2 n1) (ofGaussian d2⁻¹))
              (mul n1 (ofGaussian (d2⁻¹ - d1⁻¹)))) := by
          unfold branchOutput
          have hSubInv : ApproxEq (ofGaussian (d2⁻¹ - d1⁻¹)) (sub (ofGaussian d2⁻¹) (ofGaussian d1⁻¹)) :=
            ofGaussian_sub_cm d2⁻¹ d1⁻¹
          have h1 : ApproxEq (mul (sub n2 n1) (ofGaussian d2⁻¹))
              (sub (mul n2 (ofGaussian d2⁻¹)) (mul n1 (ofGaussian d2⁻¹))) :=
            BallValue.sub_mul n2 n1 (ofGaussian d2⁻¹)
          have h2 : ApproxEq (mul n1 (ofGaussian (d2⁻¹ - d1⁻¹)))
              (sub (mul n1 (ofGaussian d2⁻¹)) (mul n1 (ofGaussian d1⁻¹))) :=
            approxEq_trans (BallValue.mul_congr (approxEq_refl _) hSubInv)
              (BallValue.mul_sub n1 (ofGaussian d2⁻¹) (ofGaussian d1⁻¹))
          have hTel : ∀ A B C : BallValue, ApproxEq (add (sub A B) (sub B C)) (sub A C) := fun A B C =>
            approxEq_trans
              (BallValue.add_congr (ringEval.arithmetic.sub_eq_add_neg A B) (ringEval.arithmetic.sub_eq_add_neg B C))
              (approxEq_trans (BallValue.add_assoc A (neg B) (add B (neg C)))
                (approxEq_trans (BallValue.add_congr (approxEq_refl A)
                  (approxEq_trans (approxEq_symm (BallValue.add_assoc (neg B) B (neg C)))
                    (approxEq_trans (BallValue.add_congr (BallValue.neg_add_cancel B) (approxEq_refl _))
                      (ringEval.arithmetic.zero_add _))))
                  (approxEq_symm (ringEval.arithmetic.sub_eq_add_neg A C))))
          exact approxEq_symm (approxEq_trans (BallValue.add_congr h1 h2) (hTel _ _ _))
        have hNumDiff := evalAlg_sub_normSqLe T outNum hAB hCS.le hDv.le (fun _ => t1) (fun _ => t2)
          (fun _ => hB t1 (.head _)) (fun _ => hB t2 (.tail _ (.head _))) (fun _ => hStepsT.1)
          v s.val hVal s.property.1 (fun i => BallValue.NormSqLe.mono (s.property.2 i) (Basic.min_le_left _ _))
        have hNumStep : algElemLipA T outNum aBound * coeffStep + algElemLipV T outNum aBound * dvOut ≤
            sepMin * outDenMin / 64 := by
          have hA : algElemLipA T outNum aBound * coeffStep ≤ sepMin * outDenMin / 128 := by
            have hPos := rat_pos_of_one_le_cm (one_le_algElemLipA T outNum aBound)
            have hMul := mul_le_mul_of_nonneg_left_direct hBounds.csOut1 hPos.le
            have hEq : algElemLipA T outNum aBound * ((sepMin * outDenMin) / (128 * algElemLipA T outNum aBound)) =
                sepMin * outDenMin / 128 := by
              rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
              have hInv := mul_inv_cancel (128 * algElemLipA T outNum aBound)
                (mul_pos_direct (by decide +kernel) hPos).ne'
              have h128 := mul_inv_cancel (128 : Rational) (by decide +kernel)
              have hDist : (128 * algElemLipA T outNum aBound)⁻¹ =
                  (128 : Rational)⁻¹ * (algElemLipA T outNum aBound)⁻¹ := by
                calc (128 * algElemLipA T outNum aBound)⁻¹
                    = (128 * algElemLipA T outNum aBound)⁻¹ *
                        ((128 * (128 : Rational)⁻¹) *
                          (algElemLipA T outNum aBound * (algElemLipA T outNum aBound)⁻¹)) := by
                      rw [h128, mul_inv_cancel _ hPos.ne']; ring1
                  _ = ((128 * algElemLipA T outNum aBound) * (128 * algElemLipA T outNum aBound)⁻¹) *
                        ((128 : Rational)⁻¹ * (algElemLipA T outNum aBound)⁻¹) := by ring1
                  _ = 1 * ((128 : Rational)⁻¹ * (algElemLipA T outNum aBound)⁻¹) := by rw [hInv]
                  _ = (128 : Rational)⁻¹ * (algElemLipA T outNum aBound)⁻¹ := by ring1
              rw [hDist]
              calc algElemLipA T outNum aBound *
                    ((sepMin * outDenMin) * ((128 : Rational)⁻¹ * (algElemLipA T outNum aBound)⁻¹))
                  = (algElemLipA T outNum aBound * (algElemLipA T outNum aBound)⁻¹) *
                      ((sepMin * outDenMin) * (128 : Rational)⁻¹) := by ring1
                _ = 1 * ((sepMin * outDenMin) * (128 : Rational)⁻¹) := by rw [mul_inv_cancel _ hPos.ne']
                _ = (sepMin * outDenMin) * (128 : Rational)⁻¹ := by ring1
            rwa [hEq] at hMul
          have hV : algElemLipV T outNum aBound * dvOut ≤ sepMin * outDenMin / 128 := by
            have hPos := rat_pos_of_one_le_cm (one_le_algElemLipV T outNum aBound)
            have hMul := mul_le_mul_of_nonneg_left_direct hBounds.dvOut hPos.le
            have hEq : algElemLipV T outNum aBound * ((sepMin * outDenMin) / (128 * algElemLipV T outNum aBound)) =
                sepMin * outDenMin / 128 := by
              rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
              have hInv := mul_inv_cancel (128 * algElemLipV T outNum aBound)
                (mul_pos_direct (by decide +kernel) hPos).ne'
              have h128 := mul_inv_cancel (128 : Rational) (by decide +kernel)
              have hDist : (128 * algElemLipV T outNum aBound)⁻¹ =
                  (128 : Rational)⁻¹ * (algElemLipV T outNum aBound)⁻¹ := by
                calc (128 * algElemLipV T outNum aBound)⁻¹
                    = (128 * algElemLipV T outNum aBound)⁻¹ *
                        ((128 * (128 : Rational)⁻¹) *
                          (algElemLipV T outNum aBound * (algElemLipV T outNum aBound)⁻¹)) := by
                      rw [h128, mul_inv_cancel _ hPos.ne']; ring1
                  _ = ((128 * algElemLipV T outNum aBound) * (128 * algElemLipV T outNum aBound)⁻¹) *
                        ((128 : Rational)⁻¹ * (algElemLipV T outNum aBound)⁻¹) := by ring1
                  _ = 1 * ((128 : Rational)⁻¹ * (algElemLipV T outNum aBound)⁻¹) := by rw [hInv]
                  _ = (128 : Rational)⁻¹ * (algElemLipV T outNum aBound)⁻¹ := by ring1
              rw [hDist]
              calc algElemLipV T outNum aBound *
                    ((sepMin * outDenMin) * ((128 : Rational)⁻¹ * (algElemLipV T outNum aBound)⁻¹))
                  = (algElemLipV T outNum aBound * (algElemLipV T outNum aBound)⁻¹) *
                      ((sepMin * outDenMin) * (128 : Rational)⁻¹) := by ring1
                _ = 1 * ((sepMin * outDenMin) * (128 : Rational)⁻¹) := by rw [mul_inv_cancel _ hPos.ne']
                _ = (sepMin * outDenMin) * (128 : Rational)⁻¹ := by ring1
            rwa [hEq] at hMul
          have hSum : sepMin * outDenMin / 128 + sepMin * outDenMin / 128 = sepMin * outDenMin / 64 := by
            rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
            have hC : (128 : Rational)⁻¹ + (128 : Rational)⁻¹ = (64 : Rational)⁻¹ := by decide +kernel
            calc (sepMin * outDenMin) * (128 : Rational)⁻¹ + (sepMin * outDenMin) * (128 : Rational)⁻¹
                = (sepMin * outDenMin) * ((128 : Rational)⁻¹ + (128 : Rational)⁻¹) := by ring1
              _ = (sepMin * outDenMin) * (64 : Rational)⁻¹ := by rw [hC]
          calc algElemLipA T outNum aBound * coeffStep + algElemLipV T outNum aBound * dvOut
              ≤ sepMin * outDenMin / 128 + sepMin * outDenMin / 128 := add_le_add_direct hA hV
            _ = sepMin * outDenMin / 64 := hSum
        have hInv2Le : normSq d2⁻¹ ≤ outDenMin⁻¹ := by
          have h1 : normSq d2 * normSq d2⁻¹ = 1 := by
            rw [← normSq_mul, Canonical.mul_inv_cancel d2 hDen2Ne]; decide +kernel
          have hEq : normSq d2⁻¹ = (normSq d2)⁻¹ := by
            calc normSq d2⁻¹ = ((normSq d2)⁻¹ * normSq d2) * normSq d2⁻¹ := by
                  rw [mul_comm (normSq d2)⁻¹, mul_inv_cancel _ hDen2Pos.ne']; ring1
              _ = (normSq d2)⁻¹ * (normSq d2 * normSq d2⁻¹) := by ring1
              _ = (normSq d2)⁻¹ * 1 := by rw [h1]
              _ = (normSq d2)⁻¹ := by ring1
          rw [hEq]
          exact inv_le_inv_of_pos_direct hDenMin (hDen t2 (.tail _ (.head _)))
        have hTerm1 : NormSqLe (mul (sub n2 n1) (ofGaussian d2⁻¹)) (sepMin / 64) := by
          have hM := BallValue.NormSqLe.mul (div_pos_direct (mul_pos_direct hSep hDenMin) (by decide +kernel)).le
            (inv_pos_direct hDenMin).le
            (BallValue.NormSqLe.mono hNumDiff hNumStep)
            (BallValue.NormSqLe.mono (normSqLe_ofGaussian d2⁻¹) hInv2Le)
          have hEq : (sepMin * outDenMin / 64) * outDenMin⁻¹ = sepMin / 64 := by
            rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
            calc sepMin * outDenMin * (64 : Rational)⁻¹ * outDenMin⁻¹
                = (outDenMin * outDenMin⁻¹) * (sepMin * (64 : Rational)⁻¹) := by ring1
              _ = 1 * (sepMin * (64 : Rational)⁻¹) := by rw [mul_inv_cancel _ hDenMin.ne']
              _ = sepMin * (64 : Rational)⁻¹ := by ring1
          rwa [hEq] at hM
        have hTerm2 : NormSqLe (mul n1 (ofGaussian (d2⁻¹ - d1⁻¹))) (sepMin / 64) := by
          have hN1B : NormSqLe n1 (algElemBound T outNum aBound) :=
            evalAlg_normSqLe T outNum hAB (fun _ => t1) (fun _ => hB t1 (.head _)) v hVal
          have hDiffD : normSq (d2 - d1) ≤ (lipschitzSqBound outDen aBound + 1) * coeffStep := by
            have hL := Purelib.Polynomial.Multivariate.Gaussian.Bounds.normSq_eval_sub_le outDen
              (rat_nonneg_of_one_le_cm hAB) hCS.le (fun _ => t2) (fun _ => t1)
              (fun _ => hB t2 (.tail _ (.head _))) (fun _ => hB t1 (.head _)) (fun _ => hStepsT.1)
            have hInc : lipschitzSqBound outDen aBound ≤ lipschitzSqBound outDen aBound + 1 := by
              calc lipschitzSqBound outDen aBound = lipschitzSqBound outDen aBound + 0 := by ring1
                _ ≤ lipschitzSqBound outDen aBound + 1 := add_le_add_direct (le_refl _) (by decide +kernel)
            exact hL.trans (mul_le_mul_of_nonneg_right_direct hInc hCS.le)
          have hInvDiffEq : d2⁻¹ - d1⁻¹ = (-(d2 - d1)) * (d1⁻¹ * d2⁻¹) := by
            have h1 := Canonical.mul_inv_cancel d1 hDen1Ne
            have h2 := Canonical.mul_inv_cancel d2 hDen2Ne
            calc d2⁻¹ - d1⁻¹ = (d1 * d1⁻¹) * d2⁻¹ - (d2 * d2⁻¹) * d1⁻¹ := by rw [h1, h2]; ring1
              _ = (-(d2 - d1)) * (d1⁻¹ * d2⁻¹) := by ring1
          have hInv1Le : normSq d1⁻¹ ≤ outDenMin⁻¹ := by
            have h1 : normSq d1 * normSq d1⁻¹ = 1 := by
              rw [← normSq_mul, Canonical.mul_inv_cancel d1 hDen1Ne]; decide +kernel
            have hEq : normSq d1⁻¹ = (normSq d1)⁻¹ := by
              calc normSq d1⁻¹ = ((normSq d1)⁻¹ * normSq d1) * normSq d1⁻¹ := by
                    rw [mul_comm (normSq d1)⁻¹, mul_inv_cancel _ hDen1Pos.ne']; ring1
                _ = (normSq d1)⁻¹ * (normSq d1 * normSq d1⁻¹) := by ring1
                _ = (normSq d1)⁻¹ * 1 := by rw [h1]
                _ = (normSq d1)⁻¹ := by ring1
            rw [hEq]; exact inv_le_inv_of_pos_direct hDenMin (hDen t1 (.head _))
          have hInvDiffLe : normSq (d2⁻¹ - d1⁻¹) ≤
              (lipschitzSqBound outDen aBound + 1) * coeffStep * (outDenMin⁻¹ * outDenMin⁻¹) := by
            rw [hInvDiffEq, normSq_mul, Purelib.Data.Gaussian.Norm.Basic.normSq_neg, normSq_mul]
            exact mul_le_mul_direct hDiffD
              (mul_le_mul_direct hInv1Le hInv2Le (normSq_nonneg _) (inv_pos_direct hDenMin).le)
              (mul_nonneg_direct (normSq_nonneg _) (normSq_nonneg _))
              (mul_nonneg_direct (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
                calc (1 : Rational) = 0 + 1 := by ring1
                  _ ≤ lipschitzSqBound outDen aBound + 1 :=
                    add_le_add_direct (lipschitzSqBound_nonneg _ (rat_nonneg_of_one_le_cm hAB)) (le_refl _))).le hCS.le)
          have hM := BallValue.NormSqLe.mul (rat_nonneg_of_one_le_cm (one_le_algElemBound T outNum aBound))
            (mul_nonneg_direct (mul_nonneg_direct (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
              calc (1 : Rational) = 0 + 1 := by ring1
                _ ≤ lipschitzSqBound outDen aBound + 1 :=
                  add_le_add_direct (lipschitzSqBound_nonneg _ (rat_nonneg_of_one_le_cm hAB)) (le_refl _))).le hCS.le)
              (mul_nonneg_direct (inv_pos_direct hDenMin).le (inv_pos_direct hDenMin).le))
            hN1B (BallValue.NormSqLe.mono (normSqLe_ofGaussian _) hInvDiffLe)
          have hBound2 : algElemBound T outNum aBound *
              ((lipschitzSqBound outDen aBound + 1) * coeffStep * (outDenMin⁻¹ * outDenMin⁻¹)) ≤ sepMin / 64 := by
            have hBPos := rat_pos_of_one_le_cm (one_le_algElemBound T outNum aBound)
            have hL1Pos : 0 < lipschitzSqBound outDen aBound + 1 :=
              lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
                calc (1 : Rational) = 0 + 1 := by ring1
                  _ ≤ lipschitzSqBound outDen aBound + 1 :=
                    add_le_add_direct (lipschitzSqBound_nonneg _ (rat_nonneg_of_one_le_cm hAB)) (le_refl _))
            have hDenP : 0 < 64 * algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1) :=
              mul_pos_direct (mul_pos_direct (by decide +kernel) hBPos) hL1Pos
            have hMul := mul_le_mul_of_nonneg_left_direct hBounds.csOut2
              (mul_pos_direct hBPos hL1Pos).le
            have hCancel1 : (algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1)) *
                ((sepMin * (outDenMin * outDenMin)) /
                  (64 * algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1))) =
                (sepMin * (outDenMin * outDenMin)) / 64 := by
              rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
              have hInv := mul_inv_cancel _ hDenP.ne'
              have h64 := mul_inv_cancel (64 : Rational) (by decide +kernel)
              have hBL := mul_inv_cancel _ (mul_pos_direct hBPos hL1Pos).ne'
              have hDist : (64 * algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1))⁻¹ =
                  (64 : Rational)⁻¹ * (algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1))⁻¹ := by
                calc (64 * algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1))⁻¹
                    = (64 * algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1))⁻¹ *
                        ((64 * (64 : Rational)⁻¹) *
                          ((algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1)) *
                            (algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1))⁻¹)) := by
                      rw [h64, hBL]; ring1
                  _ = ((64 * algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1)) *
                        (64 * algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1))⁻¹) *
                        ((64 : Rational)⁻¹ *
                          (algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1))⁻¹) := by
                      ring1
                  _ = 1 * ((64 : Rational)⁻¹ *
                        (algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1))⁻¹) := by
                      rw [hInv]
                  _ = _ := by ring1
              rw [hDist]
              calc (algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1)) *
                    ((sepMin * (outDenMin * outDenMin)) *
                      ((64 : Rational)⁻¹ * (algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1))⁻¹))
                  = ((algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1)) *
                      (algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1))⁻¹) *
                    ((sepMin * (outDenMin * outDenMin)) * (64 : Rational)⁻¹) := by ring1
                _ = 1 * ((sepMin * (outDenMin * outDenMin)) * (64 : Rational)⁻¹) := by rw [hBL]
                _ = (sepMin * (outDenMin * outDenMin)) * (64 : Rational)⁻¹ := by ring1
            rw [hCancel1] at hMul
            have hMul2 := mul_le_mul_of_nonneg_right_direct hMul
              (mul_nonneg_direct (inv_pos_direct hDenMin).le (inv_pos_direct hDenMin).le)
            have hL : (algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1)) * coeffStep *
                (outDenMin⁻¹ * outDenMin⁻¹) =
                algElemBound T outNum aBound * ((lipschitzSqBound outDen aBound + 1) * coeffStep *
                  (outDenMin⁻¹ * outDenMin⁻¹)) := by ring1
            have hR : (sepMin * (outDenMin * outDenMin)) / 64 * (outDenMin⁻¹ * outDenMin⁻¹) = sepMin / 64 := by
              rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
              have hDI := mul_inv_cancel outDenMin hDenMin.ne'
              calc sepMin * (outDenMin * outDenMin) * (64 : Rational)⁻¹ * (outDenMin⁻¹ * outDenMin⁻¹)
                  = (outDenMin * outDenMin⁻¹) * (outDenMin * outDenMin⁻¹) * (sepMin * (64 : Rational)⁻¹) := by ring1
                _ = 1 * 1 * (sepMin * (64 : Rational)⁻¹) := by rw [hDI]
                _ = sepMin * (64 : Rational)⁻¹ := by ring1
            rwa [hL, hR] at hMul2
          exact BallValue.NormSqLe.mono hM hBound2
        have hSum := BallValue.NormSqLe.add hTerm1 hTerm2
        have hEq : 2 * (sepMin / 64 + sepMin / 64) = sepMin / 16 := by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
          have hC : (2 : Rational) * ((64 : Rational)⁻¹ + (64 : Rational)⁻¹) = (16 : Rational)⁻¹ := by decide +kernel
          calc 2 * (sepMin * (64 : Rational)⁻¹ + sepMin * (64 : Rational)⁻¹)
              = sepMin * (2 * ((64 : Rational)⁻¹ + (64 : Rational)⁻¹)) := by ring1
            _ = sepMin * (16 : Rational)⁻¹ := by rw [hC]
        rw [hEq] at hSum
        exact BallValue.NormSqLe.congr (approxEq_symm hSplit) hSum
      have hJk : j = k := by
        by_cases h : j = k
        · exact h
        · exfalso
          have hSepJk : sepMin ≤ normSq (r2 j - r2 k) := (hSpec (t2, r2) (.tail _ (.head _))).1 j k h
          have hSmall : NormSqLe (ofGaussian (r2 j - r2 k)) (sepMin / 4) := by
            have hEq : ApproxEq (ofGaussian (r2 j - r2 k))
                (add (sub (branchOutput T outNum outDen (fun _ => t2) s.val)
                    (branchOutput T outNum outDen (fun _ => t1) v))
                  (ofGaussian (r1 k - r2 k))) := by
              have hSub1 : ApproxEq (sub (ofGaussian (r2 j)) (ofGaussian (r1 k)))
                  (sub (branchOutput T outNum outDen (fun _ => t2) s.val)
                    (branchOutput T outNum outDen (fun _ => t1) v)) :=
                BallValue.sub_congr (approxEq_symm hjMatch) (approxEq_symm hMatch)
              have hAdd : ApproxEq (add (sub (ofGaussian (r2 j)) (ofGaussian (r1 k))) (ofGaussian (r1 k - r2 k)))
                  (ofGaussian (r2 j - r2 k)) := by
                have hA1 : ApproxEq (sub (ofGaussian (r2 j)) (ofGaussian (r1 k))) (ofGaussian (r2 j - r1 k)) :=
                  approxEq_symm (ofGaussian_sub_cm (r2 j) (r1 k))
                have hA2 := approxEq_symm (ringEval.embedding.ofGaussian_add (r2 j - r1 k) (r1 k - r2 k))
                have hR : (r2 j - r1 k) + (r1 k - r2 k) = r2 j - r2 k := by ring1
                rw [hR] at hA2
                exact approxEq_trans (BallValue.add_congr hA1 (approxEq_refl _)) hA2
              exact approxEq_trans (approxEq_symm hAdd) (BallValue.add_congr hSub1 (approxEq_refl _))
            have hRMove : NormSqLe (ofGaussian (r1 k - r2 k)) (sepMin / 16) :=
              BallValue.NormSqLe.mono (normSqLe_ofGaussian (r1 k - r2 k))
                (by rw [BallValue.normSq_sub_comm]; exact hStepsR.1 k)
            have hS := BallValue.NormSqLe.add hOutMove hRMove
            have hEq4 : 2 * (sepMin / 16 + sepMin / 16) = sepMin / 4 := by
              rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
              have hC : (2 : Rational) * ((16 : Rational)⁻¹ + (16 : Rational)⁻¹) = (4 : Rational)⁻¹ := by decide +kernel
              calc 2 * (sepMin * (16 : Rational)⁻¹ + sepMin * (16 : Rational)⁻¹)
                  = sepMin * (2 * ((16 : Rational)⁻¹ + (16 : Rational)⁻¹)) := by ring1
                _ = sepMin * (4 : Rational)⁻¹ := by rw [hC]
            rw [hEq4] at hS
            exact BallValue.NormSqLe.congr (approxEq_symm hEq) hS
          have hGe : BallValue.NormSqGe (ofGaussian (r2 j - r2 k)) sepMin :=
            BallValue.NormSqGe.mono (BallValue.NormSqGe.ofGaussian (r2 j - r2 k)) hSepJk
          have hLt : sepMin / 4 < sepMin := by
            have hSub : sepMin - sepMin / 4 = 3 * (sepMin / 4) := by
              rw [div_eq_mul_inv_direct]
              have hC : (1 : Rational) - (4 : Rational)⁻¹ = 3 * (4 : Rational)⁻¹ := by decide +kernel
              calc sepMin - sepMin * (4 : Rational)⁻¹ = sepMin * (1 - (4 : Rational)⁻¹) := by ring1
                _ = sepMin * (3 * (4 : Rational)⁻¹) := by rw [hC]
                _ = 3 * (sepMin * (4 : Rational)⁻¹) := by ring1
            exact (Basic.lt_iff_zero_lt_sub _ _).mpr
              (by rw [hSub]; exact mul_pos_direct (by decide +kernel) (div_pos_direct hSep (by decide +kernel)))
          exact false_of_normSqLe_and_normSqGe hLt hSmall hGe
      rw [hJk] at hjMatch
      change ApproxEq (branchOutput T outNum outDen
          (((fun _ => t1) :: (fun _ => t2) :: tTail.map (fun t _ => t)).getLast (by intro h; cases h))
          (transportChain T hDeg hAB hTExc hDv hBounds.stepLe (fun _ => t1)
            ((fun _ => t2) :: tTail.map (fun t _ => t)) _ _ _ v hVal).val)
        (ofGaussian (((r1 :: r2 :: rTail).getLast (by intro h; cases h)) k))
      rw [transportChain_cons]
      exact ih t2 r2 rTail (Nat.succ.inj hLen) s.val s.property.1 hjMatch
        (fun t ht => hB t (.tail _ ht))
        (fun t ht => hG t (.tail _ ht))
        (fun t ht => hDen t (.tail _ ht))
        (fun t ht => hRC t (.tail _ ht))
        hStepsT.2
        (fun p hp => hSpec p (.tail _ hp))
        hStepsR.2

private theorem action_generated_zero_all_id {d : Nat} (perms : Fin 0 → Bijection d d) :
    ∀ (p : Bijection d d), (Action.generated perms).contains p →
      ∀ idx : Fin d, p.forward idx = idx := by
  intro p hGen
  induction hGen with
  | identity => intro idx; rfl
  | generator g => exact Fin.elim0 g
  | reverse _ ih =>
      rename_i q _
      intro idx
      have h1 := ih (q.backward idx)
      rw [q.forward_backward] at h1
      exact h1.symm
  | comp _ _ ih1 ih2 => intro idx; rw [Bijection.comp_forward, ih1, ih2]
  | same _ hSame ih => intro idx; exact (hSame idx).symm.trans (ih idx)

private theorem curve_radical_formula_monodromy_core {d h m' : Nat}
    (Phi : RadicalFormula 1 h) (P : CurveFamily d)
    (t0 : Canonical) (roots0 : Fin d → Canonical)
    (hEp : (curveFormulaExceptionalPoly Phi P).eval (fun _ => t0) ≠ 0)
    (u0 : Fin h → BallValue) (val0 : BallValue)
    (hVal0 : Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian t0) u0)
    (hOut0 : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun _ => ofGaussian t0) u0) val0)
    (hRoot0 : IsZero (evalCurveMonic ringEval P t0 val0))
    (perms : Fin (m' + 1) → Bijection d d)
    (hLoops : ∀ (Eloop : BasePoly 1), Eloop.eval (fun _ => t0) ≠ 0 →
      ∃ (aBound excMin sepMin : Rational), 1 ≤ aBound ∧ 0 < excMin ∧ 0 < sepMin ∧
        ∀ (coeffStep : Rational), 0 < coeffStep →
          ∀ g : Fin (m' + 1),
            Nonempty (CertifiedCurveLoop P t0 roots0 Eloop aBound excMin sepMin coeffStep (perms g))) :
    ∃ (k0 : Fin d) (count : Nat) (srcAct : Action count) (obs : Fin count → Option (Fin d)) (s0 : Fin count),
      ApproxEq val0 (ofGaussian (roots0 k0)) ∧
      Action.Trivial (derivedAt srcAct h) ∧
      OptionLifts srcAct (Action.generated perms) obs ∧
      obs s0 = some k0 := by
  unfold curveFormulaExceptionalPoly at hEp
  cases hElim : eliminateFormula.{0} Phi with
  | invalid Eelim _ hRefute =>
      rw [hElim] at hEp
      exact False.elim (hRefute ringEval (fun _ => t0) u0 val0 hEp hVal0 hOut0)
  | regular r T hDeg scales _ outNum outDen _ Eelim _ _ outDenDiv towerGapDiv _ sound =>
      rw [hElim] at hEp
      have hEelim0 : Eelim.eval (fun _ => t0) ≠ 0 := eval_ne_zero_left_of_mul hEp
      have hEloop0 : (curveLoopExceptionalPoly T P outNum outDen).eval (fun _ => t0) ≠ 0 :=
        eval_ne_zero_right_of_mul hEp
      obtain ⟨hV0, hOut0Eq⟩ := sound ringEval (fun _ => t0) u0 val0 hEelim0 hVal0 hOut0
      let v0 : Fin h → BallValue := fun i => mul (ofGaussian ((scales i).eval (fun _ => t0))) (u0 i)
      let resElem := curveResidualElem T P outNum outDen
      let resDecomp := lowestTermDecomp (charPoly (mulMat T resElem)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)
      let Eloop := curveLoopExceptionalPoly T P outNum outDen
      obtain ⟨aBound, excLoopMin, sepMin, hAB, hExcLoopPos, hSepMinPos, hBuildLoop⟩ := hLoops Eloop hEloop0
      let left2Min : Rational := excLoopMin / (normSqBound resDecomp.coeff aBound + 1)
      have hLeft2Pos : 0 < left2Min :=
        div_pos_direct hExcLoopPos (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
          calc (1 : Rational) = 0 + 1 := by ring1
            _ ≤ normSqBound resDecomp.coeff aBound + 1 :=
              add_le_add_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le_cm hAB)) (le_refl _)))
      let towerExcMin : Rational := left2Min / (normSqBound outDen aBound + 1)
      have hTExcPos : 0 < towerExcMin :=
        div_pos_direct hLeft2Pos (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
          calc (1 : Rational) = 0 + 1 := by ring1
            _ ≤ normSqBound outDen aBound + 1 :=
              add_le_add_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le_cm hAB)) (le_refl _)))
      let outDenMin : Rational := left2Min / (normSqBound (integralTowerGapPoly T) aBound + 1)
      have hDenMinPos : 0 < outDenMin :=
        div_pos_direct hLeft2Pos (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
          calc (1 : Rational) = 0 + 1 := by ring1
            _ ≤ normSqBound (integralTowerGapPoly T) aBound + 1 :=
              add_le_add_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le_cm hAB)) (le_refl _)))
      let resCMin : Rational := excLoopMin / (normSqBound (integralTowerGapPoly T * outDen) aBound + 1)
      have hResCMinPos : 0 < resCMin :=
        div_pos_direct hExcLoopPos (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
          calc (1 : Rational) = 0 + 1 := by ring1
            _ ≤ normSqBound (integralTowerGapPoly T * outDen) aBound + 1 :=
              add_le_add_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le_cm hAB)) (le_refl _)))
      let resGap := elemGap T resElem aBound resCMin
      have hResGapPos : 0 < resGap := elemGap_pos T resElem aBound hResCMinPos
      let dvOut : Rational := min
        (resGap / (4 * algElemLipV T resElem aBound))
        ((sepMin * outDenMin) / (128 * algElemLipV T outNum aBound))
      have hDvPos : 0 < dvOut := Basic.lt_min
        (div_pos_direct hResGapPos
          (mul_pos_direct (by decide +kernel) (rat_pos_of_one_le_cm (one_le_algElemLipV T resElem aBound))))
        (div_pos_direct (mul_pos_direct hSepMinPos hDenMinPos)
          (mul_pos_direct (by decide +kernel) (rat_pos_of_one_le_cm (one_le_algElemLipV T outNum aBound))))
      let reqStep := stepReq T aBound towerExcMin dvOut
      have hReqPos : 0 < reqStep := stepReq_pos T hDeg hAB hTExcPos hDvPos
      have hDenLip1Pos : 0 < lipschitzSqBound outDen aBound + 1 :=
        lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
          calc (1 : Rational) = 0 + 1 := by ring1
            _ ≤ lipschitzSqBound outDen aBound + 1 :=
              add_le_add_direct (lipschitzSqBound_nonneg outDen (rat_nonneg_of_one_le_cm hAB)) (le_refl _))
      let cs1 := min reqStep (resGap / (4 * algElemLipA T resElem aBound))
      let cs2 := min ((sepMin * outDenMin) / (128 * algElemLipA T outNum aBound))
        ((sepMin * (outDenMin * outDenMin)) /
          (64 * algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1)))
      let coeffStep := min cs1 cs2
      have hCS1Pos : 0 < cs1 := Basic.lt_min hReqPos
        (div_pos_direct hResGapPos
          (mul_pos_direct (by decide +kernel) (rat_pos_of_one_le_cm (one_le_algElemLipA T resElem aBound))))
      have hCS2Pos : 0 < cs2 := Basic.lt_min
        (div_pos_direct (mul_pos_direct hSepMinPos hDenMinPos)
          (mul_pos_direct (by decide +kernel) (rat_pos_of_one_le_cm (one_le_algElemLipA T outNum aBound))))
        (div_pos_direct (mul_pos_direct hSepMinPos (mul_pos_direct hDenMinPos hDenMinPos))
          (mul_pos_direct (mul_pos_direct (by decide +kernel)
            (rat_pos_of_one_le_cm (one_le_algElemBound T outNum aBound))) hDenLip1Pos))
      have hCSPos : 0 < coeffStep := Basic.lt_min hCS1Pos hCS2Pos
      have hStepReq : coeffStep ≤ reqStep := (Basic.min_le_left cs1 cs2).trans (Basic.min_le_left _ _)
      -- Collect all `m' + 1` certified loops into a dependent tuple by induction (zero choice!):
      have hAllLoops : ∃ loops : (g : Fin (m' + 1)) →
          CertifiedCurveLoop P t0 roots0 Eloop aBound excLoopMin sepMin coeffStep (perms g), True := by
        have hBuild : ∀ (k : Nat) (hk : k ≤ m' + 1),
            ∃ f : (g : Fin k) → CertifiedCurveLoop P t0 roots0 Eloop aBound excLoopMin sepMin coeffStep
              (perms ⟨g.val, Nat.lt_of_lt_of_le g.isLt hk⟩), True := by
          intro k
          induction k with
          | zero => intro _; exact ⟨fun g => Fin.elim0 g, True.intro⟩
          | succ k ihk =>
              intro hk
              obtain ⟨fPrev, _⟩ := ihk (Nat.le_of_succ_le hk)
              obtain ⟨lLast⟩ := hBuildLoop coeffStep hCSPos ⟨k, hk⟩
              refine ⟨fun g => if hlt : g.val < k then fPrev ⟨g.val, hlt⟩
                else cast (by
                  have hEqVal : k = g.val := by have := g.isLt; omega0
                  have hFin : (⟨k, hk⟩ : Fin (m' + 1)) = ⟨g.val, Nat.lt_of_lt_of_le g.isLt hk⟩ :=
                    Fin.ext hEqVal
                  rw [hFin]) lLast, True.intro⟩
        obtain ⟨f, _⟩ := hBuild (m' + 1) (Nat.le_refl _)
        exact ⟨f, True.intro⟩
      obtain ⟨loops, _⟩ := hAllLoops
      have ht0Mem : t0 ∈ (loops 0).vertices := by
        have hH := (loops 0).starts_t
        cases hV : (loops 0).vertices with
        | nil => rw [hV] at hH; cases hH
        | cons x _ => rw [hV] at hH; injection hH with hEq; rw [hEq]; exact .head _
      have ha0 : ∀ _ : Fin 1, normSq ((fun _ => t0) (0 : Fin 1)) ≤ aBound := fun _ => (loops 0).bounded t0 ht0Mem
      have hEL0 : excLoopMin ≤ normSq (Eloop.eval (fun _ => t0)) := (loops 0).clear t0 ht0Mem
      have hGap0 : towerExcMin ≤ normSq ((integralTowerGapPoly T).eval (fun _ => t0)) :=
        normSq_factor_left_ge (integralTowerGapPoly T) outDen hAB (fun _ => t0) ha0
          (normSq_factor_left_ge (integralTowerGapPoly T * outDen) resDecomp.coeff hAB (fun _ => t0) ha0 hEL0)
      -- Convert each `loops g` into a `CoeffLoop T (fun _ => t0) aBound towerExcMin coeffStep`!
      let cLoops : Fin (m' + 1) → CoeffLoop T (fun _ => t0) aBound towerExcMin coeffStep := fun g =>
        { points := (loops g).vertices.map (fun t _ => t)
          starts := by rw [list_map_head_cm, (loops g).starts_t]; rfl
          ends := by rw [list_map_last_cm, (loops g).ends_t]; rfl
          bounded := fun a ha _ => by
            obtain ⟨w, hw, rfl⟩ := list_map_mem_elim_cm _ ha
            exact (loops g).bounded w hw
          gap_clear := fun a ha => by
            obtain ⟨w, hw, rfl⟩ := list_map_mem_elim_cm _ ha
            have hB := fun _ : Fin 1 => (loops g).bounded w hw
            exact normSq_factor_left_ge (integralTowerGapPoly T) outDen hAB (fun _ => w) hB
              (normSq_factor_left_ge (integralTowerGapPoly T * outDen) resDecomp.coeff hAB (fun _ => w) hB
                ((loops g).clear w hw))
          small_steps := adjacentSteps_map_cm (fun t _ => t) (fun _ _ h _ => h) (loops g).small_t }
      let tab := buildTowerTable T hDeg hAB hTExcPos (fun _ => t0) ha0 hGap0
      let srcAct := towerMonodromyAction T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0 cLoops
      have hSolv : Action.Trivial (derivedAt srcAct h) :=
        tower_monodromy_solvable T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0 cLoops
      -- Match `val0` with a unique root `roots0 k0`:
      have hOutV0 : ApproxEq (branchOutput T outNum outDen (fun _ => t0) v0) val0 := by
        unfold branchOutput
        have hDen0Ne := outDenDiv (fun _ => t0) hEelim0
        have hInv := Canonical.mul_inv_cancel _ hDen0Ne
        have h1 := BallValue.mul_congr (approxEq_symm hOut0Eq)
          (approxEq_refl (ofGaussian (outDen.eval (fun _ => t0))⁻¹))
        have h2 := BallValue.mul_assoc (ofGaussian (outDen.eval (fun _ => t0))) val0
          (ofGaussian (outDen.eval (fun _ => t0))⁻¹)
        have h3 := BallValue.mul_congr
          (approxEq_refl (ofGaussian (outDen.eval (fun _ => t0))))
          (BallValue.mul_comm val0 (ofGaussian (outDen.eval (fun _ => t0))⁻¹))
        have h4 := approxEq_symm (BallValue.mul_assoc (ofGaussian (outDen.eval (fun _ => t0)))
          (ofGaussian (outDen.eval (fun _ => t0))⁻¹) val0)
        have h5 : ApproxEq (mul (ofGaussian (outDen.eval (fun _ => t0)))
            (ofGaussian (outDen.eval (fun _ => t0))⁻¹)) (ofGaussian 1) := by
          have := ringEval.embedding.ofGaussian_mul (outDen.eval (fun _ => t0)) (outDen.eval (fun _ => t0))⁻¹
          rw [hInv] at this; exact approxEq_symm this
        exact approxEq_trans h1
          (approxEq_trans h2 (approxEq_trans h3 (approxEq_trans h4
            (approxEq_trans (BallValue.mul_congr h5 (approxEq_refl _)) (ringEval.arithmetic.one_mul val0)))))
      have hHeadPair : (t0, roots0) ∈ List.zip (loops 0).vertices (loops 0).tracked := by
        have htH := (loops 0).starts_t
        have hrH := (loops 0).starts_roots
        cases hV : (loops 0).vertices with
        | nil => rw [hV] at htH; cases htH
        | cons tx _ =>
            cases hR : (loops 0).tracked with
            | nil => rw [hR] at hrH; cases hrH
            | cons rx _ =>
                rw [hV] at htH; rw [hR] at hrH
                injection htH with h1; injection hrH with h2
                rw [h1, h2]; exact .head _
      have hSep0All : ∀ i j : Fin d, i ≠ j → sepMin ≤ normSq (roots0 i - roots0 j) :=
        ((loops 0).roots_spec (t0, roots0) hHeadPair).1
      have hRoots0 : ∀ z : BallValue, ApproxEq (evalCurveMonic ringEval P t0 z)
          (prodFin fun k : Fin d => sub z (ofGaussian (roots0 k))) :=
        ((loops 0).roots_spec (t0, roots0) hHeadPair).2
      have hSep0 : ∀ i j : Fin d, i ≠ j → roots0 i ≠ roots0 j := fun i j hNe hEq => by
        have hPos : 0 < normSq (roots0 i - roots0 j) := lt_of_lt_of_le hSepMinPos (hSep0All i j hNe)
        have hSub0 : roots0 i - roots0 j = 0 := by rw [hEq]; ring1
        rw [hSub0, normSq_zero] at hPos
        exact not_le_of_gt hPos (le_refl 0)
      exact by
          obtain ⟨k0, hk0⟩ := findMatchingGaussianRoot roots0 hSepMinPos hSep0All val0
            (approxEq_trans (approxEq_symm (hRoots0 val0)) hRoot0)
          have hCurveZeroOfResZ : ∀ (s : Fin tab.count),
              IsZero (evalAlg ringEval T (fun _ => t0) (tab.state s) resElem) →
              IsZero (evalCurveMonic ringEval P t0
                (branchOutput T outNum outDen (fun _ => t0) (tab.state s))) := fun s hResZ => by
            let den0Ne := outDenDiv (fun _ => t0) hEelim0
            have hNumS : ApproxEq (mul (ofGaussian (outDen.eval (fun _ => t0)))
                (branchOutput T outNum outDen (fun _ => t0) (tab.state s)))
                (evalAlg ringEval T (fun _ => t0) (tab.state s) outNum) := by
              unfold branchOutput
              have hInv := Canonical.mul_inv_cancel _ den0Ne
              have h3 : ApproxEq (mul (ofGaussian (outDen.eval (fun _ => t0))⁻¹)
                  (ofGaussian (outDen.eval (fun _ => t0)))) (ofGaussian 1) := by
                have := ringEval.embedding.ofGaussian_mul (outDen.eval (fun _ => t0))⁻¹ (outDen.eval (fun _ => t0))
                rw [mul_comm, hInv] at this; exact approxEq_symm this
              exact approxEq_trans (BallValue.mul_comm _ _)
                (approxEq_trans (BallValue.mul_assoc _ _ _)
                  (approxEq_trans (BallValue.mul_congr (approxEq_refl _) h3) (ringEval.mul_one _)))
            have hProd0 : IsZero (mul (pow (ofGaussian (outDen.eval (fun _ => t0))) d)
                (evalCurveMonic ringEval P t0 (branchOutput T outNum outDen (fun _ => t0) (tab.state s)))) :=
              approxEq_trans (approxEq_symm
                (evalAlg_curveResidualElem ringEval T P t0 (tab.state s) (tab.valid s) outNum outDen _ hNumS)) hResZ
            have hDenPowNz : ¬ IsZero (pow (ofGaussian (outDen.eval (fun _ => t0))) d) := fun hZ =>
              BallValue.ofGaussian_ne_zero den0Ne (ringEval.isZero_of_pow_zero hZ)
            exact zero_of_mul_zero_of_ne_zero hDenPowNz hProd0
          -- Build root observation `obs : Fin tab.count → Option (Fin d)` matching `branchOutput` to `roots0`:
          let decideRoot (s : Fin tab.count) : Option (Fin d) :=
            match decideAlgElemZeroOrGap T resElem hAB hResCMinPos (fun _ => t0) ha0
                (normSq_factor_right_ge (integralTowerGapPoly T * outDen) resDecomp.coeff hAB (fun _ => t0) ha0 hEL0)
                (tab.state s) (tab.valid s) with
            | PSum.inr _ => none
            | PSum.inl hResZ =>
                some (findMatchingGaussianRoot roots0 hSepMinPos hSep0All
                  (branchOutput T outNum outDen (fun _ => t0) (tab.state s))
                  (approxEq_trans (approxEq_symm (hRoots0 _)) (hCurveZeroOfResZ s hResZ))).val
          have hObsSpec : ∀ (s : Fin tab.count) (k : Fin d),
              decideRoot s = some k ↔ ApproxEq (branchOutput T outNum outDen (fun _ => t0) (tab.state s))
                (ofGaussian (roots0 k)) := by
            intro s k
            dsimp only [decideRoot]
            split
            · rename_i hNormGe _
              constructor
              · intro h; cases h
              · intro hMatch
                exfalso
                have hEv0 : IsZero (evalCurveMonic ringEval P t0
                    (branchOutput T outNum outDen (fun _ => t0) (tab.state s))) := by
                  have hF0 : IsZero (sub (branchOutput T outNum outDen (fun _ => t0) (tab.state s))
                      (ofGaussian (roots0 k))) :=
                    approxEq_trans (BallValue.sub_congr hMatch (approxEq_refl _)) (BallValue.sub_self _)
                  exact approxEq_trans (hRoots0 _) (prodFin_zero_of_factor _ k hF0)
                have hNumS : ApproxEq (mul (ofGaussian (outDen.eval (fun _ => t0)))
                    (branchOutput T outNum outDen (fun _ => t0) (tab.state s)))
                    (evalAlg ringEval T (fun _ => t0) (tab.state s) outNum) := by
                  unfold branchOutput
                  have hInv := Canonical.mul_inv_cancel _ (outDenDiv (fun _ => t0) hEelim0)
                  have h3 : ApproxEq (mul (ofGaussian (outDen.eval (fun _ => t0))⁻¹)
                      (ofGaussian (outDen.eval (fun _ => t0)))) (ofGaussian 1) := by
                    have := ringEval.embedding.ofGaussian_mul (outDen.eval (fun _ => t0))⁻¹ (outDen.eval (fun _ => t0))
                    rw [mul_comm, hInv] at this; exact approxEq_symm this
                  exact approxEq_trans (BallValue.mul_comm _ _)
                    (approxEq_trans (BallValue.mul_assoc _ _ _)
                      (approxEq_trans (BallValue.mul_congr (approxEq_refl _) h3) (ringEval.mul_one _)))
                have hResZ : IsZero (evalAlg ringEval T (fun _ => t0) (tab.state s) resElem) :=
                  approxEq_trans
                    (evalAlg_curveResidualElem ringEval T P t0 (tab.state s) (tab.valid s) outNum outDen _ hNumS)
                    (approxEq_trans (BallValue.mul_congr (approxEq_refl _) hEv0) (ringEval.mul_zero _))
                exact not_isZero_of_normSqGe hResGapPos hNormGe hResZ
            · rename_i hResZ _
              let fm := findMatchingGaussianRoot roots0 hSepMinPos hSep0All
                (branchOutput T outNum outDen (fun _ => t0) (tab.state s))
                (approxEq_trans (approxEq_symm (hRoots0 _)) (hCurveZeroOfResZ s hResZ))
              constructor
              · intro hEq
                have hK : fm.val = k := Option.some.inj hEq
                rw [← hK]; exact fm.property
              · intro hMatch
                refine congrArg some ?_
                by_cases hEq : fm.val = k
                · exact hEq
                · exfalso
                  have hSame := approxEq_trans (approxEq_symm fm.property) hMatch
                  exact BallValue.ofGaussian_ne_zero (fun h0 => hSep0 fm.val k hEq (by
                    calc roots0 fm.val = (roots0 fm.val - roots0 k) + roots0 k := by ring1
                      _ = 0 + roots0 k := by rw [h0]
                      _ = roots0 k := zero_add _))
                    (approxEq_trans (ofGaussian_sub_cm _ _)
                      (approxEq_trans (BallValue.sub_congr hSame (approxEq_refl _)) (BallValue.sub_self _)))
          have hObsNone : ∀ s : Fin tab.count,
              decideRoot s = none ↔ ¬ IsZero (evalAlg ringEval T (fun _ => t0) (tab.state s) resElem) := by
            intro s
            dsimp only [decideRoot]
            split
            · rename_i hNormGe _
              exact ⟨fun _ => not_isZero_of_normSqGe hResGapPos hNormGe, fun _ => rfl⟩
            · rename_i hResZ _
              exact ⟨fun h => (by cases h), fun hNz => False.elim (hNz hResZ)⟩
          -- Show `OptionLifts srcAct (Action.generated perms) decideRoot`:
          have hGenRel : ∀ g : Fin (m' + 1),
              OptionRelated decideRoot
                (loopBijection T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0 (cLoops g)) (perms g) := by
            intro g s
            cases hObs : decideRoot s with
            | none =>
                change decideRoot ((loopBijection T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0
                  (cLoops g)).forward s) = none
                apply (hObsNone _).mpr
                have hNzS : ¬ IsZero (evalAlg ringEval T (fun _ => t0) (tab.state s) resElem) :=
                  (hObsNone s).mp hObs
                cases hV : (loops g).vertices with
                | nil => exfalso; have := (loops g).starts_t; rw [hV] at this; cases this
                | cons tx tTail =>
                    have htx : tx = t0 := by have := (loops g).starts_t; rw [hV] at this; injection this
                    have hEndT : ((fun (_ : Fin 1) => tx) :: tTail.map (fun t (_ : Fin 1) => t)).getLast
                        (by intro h; cases h) = fun _ => t0 := by
                      have h := (cLoops g).ends
                      change ((loops g).vertices.map (fun t (_ : Fin 1) => t)).getLast? = some (fun _ => t0) at h
                      rw [hV] at h
                      have hGL : ∀ (a : Fin 1 → Canonical) (as : List (Fin 1 → Canonical)),
                          (a :: as).getLast? = some ((a :: as).getLast (by intro h; cases h)) := by
                        intro a as; induction as generalizing a with
                        | nil => rfl
                        | cons b bs ih => exact ih b
                      change ((fun (_ : Fin 1) => tx) :: tTail.map (fun t (_ : Fin 1) => t)).getLast? =
                        some (fun _ => t0) at h
                      rw [hGL] at h; injection h
                    have hPtsB : ∀ a ∈ (fun (_ : Fin 1) => tx) :: tTail.map (fun t (_ : Fin 1) => t),
                        ∀ k, normSq (a k) ≤ aBound :=
                      fun a ha _ => by
                        cases ha with
                        | head => exact (loops g).bounded tx (hV ▸ .head _)
                        | tail _ ht =>
                            obtain ⟨w, hw, rfl⟩ := list_map_mem_elim_cm _ ht
                            exact (loops g).bounded w (hV ▸ .tail _ hw)
                    have hPtsG : ∀ a ∈ (fun (_ : Fin 1) => tx) :: tTail.map (fun t (_ : Fin 1) => t),
                        towerExcMin ≤ normSq ((integralTowerGapPoly T).eval a) := fun a ha => by
                      have hB := hPtsB a ha
                      have hCl : excLoopMin ≤ normSq (Eloop.eval a) := by
                        cases ha with
                        | head => exact (loops g).clear tx (hV ▸ .head _)
                        | tail _ ht =>
                            obtain ⟨w, hw, rfl⟩ := list_map_mem_elim_cm _ ht
                            exact (loops g).clear w (hV ▸ .tail _ hw)
                      exact normSq_factor_left_ge (integralTowerGapPoly T) outDen hAB a hB
                        (normSq_factor_left_ge (integralTowerGapPoly T * outDen) resDecomp.coeff hAB a hB hCl)
                    have hPtsRC : ∀ a ∈ (fun (_ : Fin 1) => tx) :: tTail.map (fun t (_ : Fin 1) => t),
                        resCMin ≤ normSq (resDecomp.coeff.eval a) := fun a ha => by
                      have hB := hPtsB a ha
                      have hCl : excLoopMin ≤ normSq (Eloop.eval a) := by
                        cases ha with
                        | head => exact (loops g).clear tx (hV ▸ .head _)
                        | tail _ ht =>
                            obtain ⟨w, hw, rfl⟩ := list_map_mem_elim_cm _ ht
                            exact (loops g).clear w (hV ▸ .tail _ hw)
                      exact normSq_factor_right_ge (integralTowerGapPoly T * outDen) resDecomp.coeff hAB a hB hCl
                    have hPtsSteps : AdjacentSteps (StepClose coeffStep)
                        ((fun (_ : Fin 1) => tx) :: tTail.map (fun t (_ : Fin 1) => t)) :=
                      adjacentSteps_map_cm (fun t (_ : Fin 1) => t) (fun _ _ h _ => h) (hV ▸ (loops g).small_t)
                    have hTrNz := transportChain_preserves_resNonzero T hDeg resElem
                      hAB hTExcPos hResCMinPos hDvPos hCSPos hStepReq
                      (Basic.min_le_left _ _) ((Basic.min_le_left cs1 cs2).trans (Basic.min_le_right _ _))
                      (fun _ => tx) (tTail.map (fun t (_ : Fin 1) => t)) hPtsB hPtsG hPtsRC hPtsSteps
                      (tab.state s) (htx.symm ▸ tab.valid s) (htx.symm ▸ hNzS)
                    have hFwdSpec := loopBijection_forward_spec T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0
                      (cLoops g) (show (cLoops g).points = (fun _ => tx) :: tTail.map (fun t (_ : Fin 1) => t) by
                        change (loops g).vertices.map (fun t (_ : Fin 1) => t) = _; rw [hV]; rfl)
                      (congrArg (fun t (_ : Fin 1) => t) htx) hPtsB hPtsG hPtsSteps s
                    intro hZFwd
                    have hTcEq : ∀ (vEnd : Fin h → BallValue),
                        (∀ i, ApproxEq (vEnd i) (tab.state
                          ((loopBijection T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0 (cLoops g)).forward s) i)) →
                        ¬ IsZero (evalAlg ringEval T
                          (((fun (_ : Fin 1) => tx) :: tTail.map (fun t (_ : Fin 1) => t)).getLast
                            (by intro h; cases h)) vEnd resElem) → False := fun vEnd hVEq hVNz => by
                      rw [hEndT] at hVNz
                      exact hVNz (approxEq_trans
                        (evalAlg_congr_v ringEval T (fun _ => t0) hVEq resElem) hZFwd)
                    exact hTcEq _ hFwdSpec hTrNz
            | some k =>
                change decideRoot ((loopBijection T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0
                  (cLoops g)).forward s) = some ((perms g).forward k)
                have hMatchS : ApproxEq (branchOutput T outNum outDen (fun _ => t0) (tab.state s))
                    (ofGaussian (roots0 k)) := (hObsSpec s k).mp hObs
                apply (hObsSpec _ _).mpr
                cases hV : (loops g).vertices with
                | nil => exfalso; have := (loops g).starts_t; rw [hV] at this; cases this
                | cons tx tTail =>
                    cases hR : (loops g).tracked with
                    | nil => exfalso; have := (loops g).starts_roots; rw [hR] at this; cases this
                    | cons rx rTail =>
                        have htx : tx = t0 := by have := (loops g).starts_t; rw [hV] at this; injection this
                        have hrx : rx = roots0 := by have := (loops g).starts_roots; rw [hR] at this; injection this
                        have hLen : rTail.length = tTail.length := by
                          have hL := (loops g).len_eq; rw [hV, hR] at hL; exact Nat.succ.inj hL
                        have hEndR : (rx :: rTail).getLast (by intro h; cases h) =
                            fun i => roots0 ((perms g).forward i) := by
                          have h := (loops g).ends_roots; rw [hR] at h
                          have hGL : ∀ (a : Fin d → Canonical) (as : List (Fin d → Canonical)),
                              (a :: as).getLast? = some ((a :: as).getLast (by intro h; cases h)) := by
                            intro a as; induction as generalizing a with
                            | nil => rfl
                            | cons b bs ih => exact ih b
                          rw [hGL] at h; injection h
                        have hEndT : ((tx :: tTail).map (fun t (_ : Fin 1) => t)).getLast (by intro h; cases h) =
                            fun _ => t0 := by
                          have h := (cLoops g).ends
                          change ((loops g).vertices.map (fun t (_ : Fin 1) => t)).getLast? = some (fun _ => t0) at h
                          rw [hV] at h
                          have hGL : ∀ (a : Fin 1 → Canonical) (as : List (Fin 1 → Canonical)),
                              (a :: as).getLast? = some ((a :: as).getLast (by intro h; cases h)) := by
                            intro a as; induction as generalizing a with
                            | nil => rfl
                            | cons b bs ih => exact ih b
                          change ((fun (_ : Fin 1) => tx) :: tTail.map (fun t (_ : Fin 1) => t)).getLast? =
                            some (fun _ => t0) at h
                          rw [hGL] at h; injection h
                        have hTr := transportChain_tracks_curve_root T hDeg P outNum outDen
                          (sc := ⟨aBound, towerExcMin, outDenMin, resCMin, sepMin, dvOut, coeffStep⟩)
                          ⟨hAB, hTExcPos, hDenMinPos, hResCMinPos, hSepMinPos, hDvPos, hCSPos⟩
                          ⟨hStepReq, Basic.min_le_left _ _,
                            (Basic.min_le_left cs1 cs2).trans (Basic.min_le_right _ _),
                            Basic.min_le_right _ _,
                            (Basic.min_le_right cs1 cs2).trans (Basic.min_le_left _ _),
                            (Basic.min_le_right cs1 cs2).trans (Basic.min_le_right _ _)⟩
                          tx tTail rx rTail hLen
                          (fun t ht => (loops g).bounded t (hV ▸ ht))
                          (fun t ht => by
                            have hB := fun _ : Fin 1 => (loops g).bounded t (hV ▸ ht)
                            exact normSq_factor_left_ge (integralTowerGapPoly T) outDen hAB (fun _ => t) hB
                              (normSq_factor_left_ge (integralTowerGapPoly T * outDen) resDecomp.coeff
                                hAB (fun _ => t) hB ((loops g).clear t (hV ▸ ht))))
                          (fun t ht => by
                            have hB := fun _ : Fin 1 => (loops g).bounded t (hV ▸ ht)
                            exact normSq_factor_right_ge (integralTowerGapPoly T) outDen hAB (fun _ => t) hB
                              (normSq_factor_left_ge (integralTowerGapPoly T * outDen) resDecomp.coeff
                                hAB (fun _ => t) hB ((loops g).clear t (hV ▸ ht))))
                          (fun t ht => by
                            have hB := fun _ : Fin 1 => (loops g).bounded t (hV ▸ ht)
                            exact normSq_factor_right_ge (integralTowerGapPoly T * outDen) resDecomp.coeff
                              hAB (fun _ => t) hB ((loops g).clear t (hV ▸ ht)))
                          (hV ▸ (loops g).small_t)
                          (fun p hp => (loops g).roots_spec p (by rw [hV, hR]; exact hp))
                          (hR ▸ (loops g).small_roots)
                          (tab.state s) (htx.symm ▸ tab.valid s) k
                          (htx.symm ▸ hrx.symm ▸ hMatchS)
                        have hPtsB : ∀ a ∈ (fun (_ : Fin 1) => tx) :: tTail.map (fun t (_ : Fin 1) => t),
                            ∀ idx, normSq (a idx) ≤ aBound :=
                          fun a ha _ => by
                            cases ha with
                            | head => exact (loops g).bounded tx (hV ▸ .head _)
                            | tail _ ht =>
                                obtain ⟨w, hw, rfl⟩ := list_map_mem_elim_cm _ ht
                                exact (loops g).bounded w (hV ▸ .tail _ hw)
                        have hPtsG : ∀ a ∈ (fun (_ : Fin 1) => tx) :: tTail.map (fun t (_ : Fin 1) => t),
                            towerExcMin ≤ normSq ((integralTowerGapPoly T).eval a) := fun a ha => by
                          have hB := hPtsB a ha
                          have hCl : excLoopMin ≤ normSq (Eloop.eval a) := by
                            cases ha with
                            | head => exact (loops g).clear tx (hV ▸ .head _)
                            | tail _ ht =>
                                obtain ⟨w, hw, rfl⟩ := list_map_mem_elim_cm _ ht
                                exact (loops g).clear w (hV ▸ .tail _ hw)
                          exact normSq_factor_left_ge (integralTowerGapPoly T) outDen hAB a hB
                            (normSq_factor_left_ge (integralTowerGapPoly T * outDen) resDecomp.coeff hAB a hB hCl)
                        have hPtsSteps : AdjacentSteps (StepClose coeffStep)
                            ((fun (_ : Fin 1) => tx) :: tTail.map (fun t (_ : Fin 1) => t)) :=
                          adjacentSteps_map_cm (fun t (_ : Fin 1) => t) (fun _ _ h _ => h) (hV ▸ (loops g).small_t)
                        have hFwdSpec := loopBijection_forward_spec T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0
                          (cLoops g) (show (cLoops g).points = (fun _ => tx) :: tTail.map (fun t (_ : Fin 1) => t) by
                            change (loops g).vertices.map (fun t (_ : Fin 1) => t) = _; rw [hV]; rfl)
                          (congrArg (fun t (_ : Fin 1) => t) htx) hPtsB hPtsG hPtsSteps s
                        have hCombine : ∀ (vEnd : Fin h → BallValue),
                            (∀ i, ApproxEq (vEnd i) (tab.state
                              ((loopBijection T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0 (cLoops g)).forward s) i)) →
                            ApproxEq (branchOutput T outNum outDen
                              (((tx :: tTail).map (fun t (_ : Fin 1) => t)).getLast (by intro h; cases h)) vEnd)
                              (ofGaussian (((rx :: rTail).getLast (by intro h; cases h)) k)) →
                            ApproxEq (branchOutput T outNum outDen (fun _ => t0)
                              (tab.state ((loopBijection T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0
                                (cLoops g)).forward s)))
                              (ofGaussian (roots0 ((perms g).forward k))) := fun vEnd hVEq hVTr => by
                          rw [hEndT, hEndR] at hVTr
                          have hOutCongr : ApproxEq
                              (branchOutput T outNum outDen (fun _ => t0)
                                (tab.state ((loopBijection T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0
                                  (cLoops g)).forward s)))
                              (branchOutput T outNum outDen (fun _ => t0) vEnd) := by
                            unfold branchOutput
                            exact BallValue.mul_congr
                              (evalAlg_congr_v ringEval T (fun _ => t0) (fun i => approxEq_symm (hVEq i)) outNum)
                              (approxEq_refl _)
                          exact approxEq_trans hOutCongr hVTr
                        exact hCombine _ hFwdSpec hTr
          have hLifts : OptionLifts srcAct (Action.generated perms) decideRoot :=
            OptionLifts.of_generated (fun g => ⟨_, .generator g, hGenRel g⟩)
          -- Find the table index `s0` matching `v0`, so `decideRoot s0 = some k0`:
          let s0Sub := tab.lookup v0 hV0
          have hObs0 : decideRoot s0Sub.val = some k0 := by
            apply (hObsSpec s0Sub.val k0).mpr
            have hCongr : ApproxEq (branchOutput T outNum outDen (fun _ => t0) (tab.state s0Sub.val))
                (branchOutput T outNum outDen (fun _ => t0) v0) := by
              unfold branchOutput
              exact BallValue.mul_congr
                (evalAlg_congr_v ringEval T (fun _ => t0) (fun i => approxEq_symm (s0Sub.property i)) outNum)
                (approxEq_refl _)
            exact approxEq_trans hCongr (approxEq_trans hOutV0 hk0)
          exact ⟨k0, tab.count, srcAct, decideRoot, s0Sub.val, hk0, hSolv, hLifts, hObs0⟩

/-- **Positive Curve-Monodromy Root-Fixing Theorem** (no transitivity or nonsolvability required):
For any `RadicalFormula 1 h`, any monic 1-parameter family `P(z, t)`, any regular basepoint `t0`
where `Phi` evaluates to a root `val0` of `P(z, t0) = 0`, and any nonempty family of `m` certified
root-tracking loops realizing `perms`, there exists a root index `k0 : Fin d` with
`val0 ≈ roots0 k0` fixed by every element of `derivedAt (Action.generated perms) h`. -/
theorem curve_radical_formula_monodromy_fixes_root {d h m : Nat} (hm : 0 < m)
    (Phi : RadicalFormula 1 h) (P : CurveFamily d)
    (t0 : Canonical) (roots0 : Fin d → Canonical)
    (hEp : (curveFormulaExceptionalPoly Phi P).eval (fun _ => t0) ≠ 0)
    (u0 : Fin h → BallValue) (val0 : BallValue)
    (hVal0 : Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian t0) u0)
    (hOut0 : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun _ => ofGaussian t0) u0) val0)
    (hRoot0 : IsZero (evalCurveMonic ringEval P t0 val0))
    (perms : Fin m → Bijection d d)
    (hLoops : ∀ (Eloop : BasePoly 1), Eloop.eval (fun _ => t0) ≠ 0 →
      ∃ (aBound excMin sepMin : Rational), 1 ≤ aBound ∧ 0 < excMin ∧ 0 < sepMin ∧
        ∀ (coeffStep : Rational), 0 < coeffStep →
          ∀ g : Fin m, Nonempty (CertifiedCurveLoop P t0 roots0 Eloop aBound excMin sepMin coeffStep (perms g))) :
    ∃ k0 : Fin d, ApproxEq val0 (ofGaussian (roots0 k0)) ∧
      ∀ ⦃perm⦄, (derivedAt (Action.generated perms) h).contains perm → perm.forward k0 = k0 := by
  cases m with
  | zero => cases hm
  | succ m' =>
      obtain ⟨k0, _, _, obs, s0, hk0, hSolv, hLifts, hObs0⟩ :=
        curve_radical_formula_monodromy_core Phi P t0 roots0 hEp u0 val0 hVal0 hOut0 hRoot0 perms hLoops
      refine ⟨k0, hk0, fun perm hMem => ?_⟩
      obtain ⟨sPerm, hSMem, hRel⟩ := OptionLifts.derivedAt hLifts h hMem
      have hFixS : sPerm.forward s0 = s0 := hSolv hSMem s0
      have hEq : some k0 = some (perm.forward k0) := by
        calc some k0 = obs s0 := hObs0.symm
          _ = obs (sPerm.forward s0) := by rw [hFixS]
          _ = Option.map perm.forward (obs s0) := hRel s0
          _ = some (perm.forward k0) := by rw [hObs0]; rfl
      exact (Option.some.inj hEq).symm

/-- **One-Parameter Curve-Monodromy Obstruction without Transitivity**:
If every root index `k : Fin d` is moved by at least one element of
`derivedAt (Action.generated perms) h` (no transitivity, separation, or separate base-fiber
factorization hypothesis required), then `Phi` cannot validly evaluate at `t0` to any root of
`P(z, t0) = 0`. -/
theorem curve_radical_obstruction_of_no_fixed_point {d h m : Nat}
    (Phi : RadicalFormula 1 h) (P : CurveFamily d)
    (t0 : Canonical) (roots0 : Fin d → Canonical)
    (hEp : (curveFormulaExceptionalPoly Phi P).eval (fun _ => t0) ≠ 0)
    (u0 : Fin h → BallValue) (val0 : BallValue)
    (hVal0 : Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian t0) u0)
    (hOut0 : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun _ => ofGaussian t0) u0) val0)
    (hRoot0 : IsZero (evalCurveMonic ringEval P t0 val0))
    (perms : Fin m → Bijection d d)
    (hLoops : ∀ (Eloop : BasePoly 1), Eloop.eval (fun _ => t0) ≠ 0 →
      ∃ (aBound excMin sepMin : Rational), 1 ≤ aBound ∧ 0 < excMin ∧ 0 < sepMin ∧
        ∀ (coeffStep : Rational), 0 < coeffStep →
          ∀ g : Fin m, Nonempty (CertifiedCurveLoop P t0 roots0 Eloop aBound excMin sepMin coeffStep (perms g)))
    (hNoFixed : ∀ k : Fin d, ∃ perm, (derivedAt (Action.generated perms) h).contains perm ∧
      perm.forward k ≠ k) :
    False := by
  cases m with
  | zero =>
      cases d with
      | zero =>
          have hOne0 : IsZero (ofGaussian 1) :=
            approxEq_trans (approxEq_symm (ringEval.add_zero (ofGaussian 1))) hRoot0
          exact BallValue.ofGaussian_ne_zero (by decide) hOne0
      | succ d' =>
          obtain ⟨perm, hMem, hMove⟩ := hNoFixed ⟨0, Nat.succ_pos d'⟩
          exact hMove (action_generated_zero_all_id perms perm
            (Purelib.Data.Fin.Bijection.Action.derivedAt_included _ h hMem) ⟨0, Nat.succ_pos d'⟩)
  | succ m' =>
      obtain ⟨k0, _, hFix⟩ := curve_radical_formula_monodromy_fixes_root (Nat.succ_pos m')
        Phi P t0 roots0 hEp u0 val0 hVal0 hOut0 hRoot0 perms hLoops
      obtain ⟨perm, hMem, hMove⟩ := hNoFixed k0
      exact hMove (hFix hMem)

/-- **Reusable One-Parameter Curve-Monodromy Obstruction Theorem**:
For any `RadicalFormula 1 h`, any monic 1-parameter polynomial family `P(z, t)` of degree `d`,
any basepoint `t0 : Canonical` avoiding `curveFormulaExceptionalPoly Phi P`, and any finite family
of `m` permutations `perms` realized by certified root-tracking loops (at arbitrarily fine step
size) whose generated action is transitive and nonsolvable at derived depth `h`, `Phi` cannot
validly evaluate at `t0` to any root of `P(z, t0) = 0`. -/
theorem curve_radical_obstruction_of_nonsolvable_monodromy {d h m : Nat}
    (Phi : RadicalFormula 1 h) (P : CurveFamily d)
    (t0 : Canonical) (roots0 : Fin d → Canonical)
    (hEp : (curveFormulaExceptionalPoly Phi P).eval (fun _ => t0) ≠ 0)
    (u0 : Fin h → BallValue) (val0 : BallValue)
    (hVal0 : Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian t0) u0)
    (hOut0 : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun _ => ofGaussian t0) u0) val0)
    (hRoot0 : IsZero (evalCurveMonic ringEval P t0 val0))
    (perms : Fin m → Bijection d d)
    (hLoops : ∀ (Eloop : BasePoly 1), Eloop.eval (fun _ => t0) ≠ 0 →
      ∃ (aBound excMin sepMin : Rational), 1 ≤ aBound ∧ 0 < excMin ∧ 0 < sepMin ∧
        ∀ (coeffStep : Rational), 0 < coeffStep →
          ∀ g : Fin m, Nonempty (CertifiedCurveLoop P t0 roots0 Eloop aBound excMin sepMin coeffStep (perms g)))
    (hTrans : ∀ i j : Fin d, ∃ perm, (Action.generated perms).contains perm ∧ perm.forward i = j)
    (hNonsolv : ¬ Action.Trivial (derivedAt (Action.generated perms) h)) :
    False := by
  cases m with
  | zero =>
      apply hNonsolv
      intro perm hMem idx
      exact action_generated_zero_all_id perms perm
        (Purelib.Data.Fin.Bijection.Action.derivedAt_included _ h hMem) idx
  | succ m' =>
      obtain ⟨k0, _, _, obs, s0, _, hSolv, hLifts, hObs0⟩ :=
        curve_radical_formula_monodromy_core Phi P t0 roots0 hEp u0 val0 hVal0 hOut0 hRoot0 perms hLoops
      have hSurj : ∀ k : Fin d, ∃ s, obs s = some k := fun k => by
        obtain ⟨perm, hPermMem, hFwd⟩ := hTrans k0 k
        obtain ⟨sPerm, _, hRel⟩ := hLifts hPermMem
        refine ⟨sPerm.forward s0, ?_⟩
        rw [hRel s0, hObs0]
        exact congrArg some hFwd
      exact hNonsolv (OptionLifts.trivial_derivedAt hLifts hSurj h hSolv)

/-- **Plane-Curve Radical Obstruction without Transitivity**:
For any separable plane curve `y^d + ∑_{k < d} P_k(x) y^k = 0` whose `h`-th derived monodromy
action moves every fiber root, no `RadicalFormula 1 h` evaluates at any regular basepoint `x0` to
a root of the fiber `y^d + ∑ P_k(x0) y^k = 0`. -/
theorem plane_curve_radical_obstruction_of_no_fixed_point {d h m : Nat}
    (Phi : RadicalFormula 1 h) (F : CurveFamily d)
    (x0 : Canonical) (y0 : Fin d → Canonical)
    (hEp : (curveFormulaExceptionalPoly Phi F).eval (fun _ => x0) ≠ 0)
    (u0 : Fin h → BallValue) (val0 : BallValue)
    (hVal0 : Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian x0) u0)
    (hOut0 : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun _ => ofGaussian x0) u0) val0)
    (hRoot0 : IsZero (evalCurveMonic ringEval F x0 val0))
    (perms : Fin m → Bijection d d)
    (hLoops : ∀ (Eloop : BasePoly 1), Eloop.eval (fun _ => x0) ≠ 0 →
      ∃ (aBound excMin sepMin : Rational), 1 ≤ aBound ∧ 0 < excMin ∧ 0 < sepMin ∧
        ∀ (coeffStep : Rational), 0 < coeffStep →
          ∀ g : Fin m, Nonempty (CertifiedCurveLoop F x0 y0 Eloop aBound excMin sepMin coeffStep (perms g)))
    (hNoFixed : ∀ k : Fin d, ∃ perm, (derivedAt (Action.generated perms) h).contains perm ∧
      perm.forward k ≠ k) :
    False :=
  curve_radical_obstruction_of_no_fixed_point Phi F x0 y0 hEp u0 val0
    hVal0 hOut0 hRoot0 perms hLoops hNoFixed

/-- **Plane-Curve Radical Obstruction Corollary**:
For any separable plane curve `y^d + ∑_{k < d} P_k(x) y^k = 0` (`F : CurveFamily d`) whose
monodromy loops generate a transitive action nonsolvable at depth `h`, no `RadicalFormula 1 h`
evaluates at any regular basepoint `x0` to a root of the fiber `y^d + ∑ P_k(x0) y^k = 0`. -/
theorem plane_curve_radical_obstruction {d h m : Nat}
    (Phi : RadicalFormula 1 h) (F : CurveFamily d)
    (x0 : Canonical) (y0 : Fin d → Canonical)
    (hEp : (curveFormulaExceptionalPoly Phi F).eval (fun _ => x0) ≠ 0)
    (u0 : Fin h → BallValue) (val0 : BallValue)
    (hVal0 : Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian x0) u0)
    (hOut0 : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun _ => ofGaussian x0) u0) val0)
    (hRoot0 : IsZero (evalCurveMonic ringEval F x0 val0))
    (perms : Fin m → Bijection d d)
    (hLoops : ∀ (Eloop : BasePoly 1), Eloop.eval (fun _ => x0) ≠ 0 →
      ∃ (aBound excMin sepMin : Rational), 1 ≤ aBound ∧ 0 < excMin ∧ 0 < sepMin ∧
        ∀ (coeffStep : Rational), 0 < coeffStep →
          ∀ g : Fin m, Nonempty (CertifiedCurveLoop F x0 y0 Eloop aBound excMin sepMin coeffStep (perms g)))
    (hTrans : ∀ i j : Fin d, ∃ perm, (Action.generated perms).contains perm ∧ perm.forward i = j)
    (hNonsolv : ¬ Action.Trivial (derivedAt (Action.generated perms) h)) :
    False :=
  curve_radical_obstruction_of_nonsolvable_monodromy Phi F x0 y0 hEp u0 val0
    hVal0 hOut0 hRoot0 perms hLoops hTrans hNonsolv

end Purelib.Algebra.Radical.CurveMonodromy
