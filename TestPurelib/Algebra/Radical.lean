module

import Purelib.Algebra.Radical.AbelRuffini
import Purelib.Algebra.Radical.BallValue
import Purelib.Algebra.Radical.CharPoly
import Purelib.Algebra.Radical.Continuation
import Purelib.Algebra.Radical.Elimination
import Purelib.Algebra.Radical.Newton
import Purelib.Algebra.Radical.RootTable
import Purelib.Algebra.Radical.Sufficiency
import Purelib.Algebra.Radical.Syntax
import Purelib.Data.Fin.Bijection.Derived
import Purelib.Data.Fin.Bijection.Generated
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Gaussian.Avoidance
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Polynomial.Vieta.Basic
import Purelib.Tactic.Ring

/-!
# Radical elimination, solvable tower monodromy, and Topological Abel–Ruffini regressions
-/

namespace TestPurelib.Algebra.Radical

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Multivariate.Gaussian.Avoidance (avoidBoxes terms_ne_nil_of_ne_zero)
open Purelib.Polynomial.Vieta (vietaCoeffs)
open Purelib.Algebra.Radical
open Purelib.Algebra.Radical.BallValue (ApproxEq IsZero NormSqGe ofGaussian zero one add neg sub mul pow ringEval
  approxEq_refl approxEq_symm approxEq_trans)
open Purelib.Algebra.Radical.CharPoly (charPoly lowestTermDecomp charPoly_terms_ne_nil)
open Purelib.Algebra.Radical.Elimination
open Purelib.Algebra.Radical.Newton (inv mul_inv_cancel_ball)
open Purelib.Algebra.Radical.RootTable (allDthRoots)
open Purelib.Algebra.Radical.Continuation
open Purelib.Algebra.Radical.AbelRuffini
open Purelib.Algebra.Radical.Sufficiency

/-! ## Stage 4 Drazin elimination regressions -/

/-- Reducible/split radical tower `u_1^2 = a_0`, `u_2^2 = a_0` with zero-divisor denominator
`1 / (u_1 - u_2)`: Drazin elimination succeeds with a `.regular` certificate rather than falsely
rejecting the zero-divisor denominator. -/
private def splitDenomFormula : RadicalFormula 1 2 :=
  let t1 : RadicalTower 1 1 := .snoc .nil ⟨2, Nat.le_refl 2, .var 0⟩
  let t2 : RadicalTower 1 2 := .snoc t1 ⟨2, Nat.le_refl 2, .var 0⟩
  ⟨t2, .div (.const 1) (.sub (.var 1) (.var 2))⟩

private def isRegularResult {n h : Nat} {Phi : RadicalFormula n h} : FormulaElimResult.{0} Phi → Bool
  | .regular .. => true
  | .invalid .. => false

/-- Drazin elimination accepts the split-tower zero-divisor denominator `1 / (u_1 - u_2)`. -/
example : isRegularResult (eliminateFormula splitDenomFormula) = true := by
  cases hRes : eliminateFormula splitDenomFormula with
  | regular => rfl
  | invalid E hENz hRefute =>
      exfalso
      have hProdNz : E * Sparse.atom (R := Canonical) (arity := 1) 0 ≠ 0 := by
        apply basePoly_mul_ne_zero hENz
        intro hZ
        have h1 : (Sparse.atom (R := Canonical) (arity := 1) 0).eval (fun _ => 1) = 0 := by
          rw [hZ]; exact Sparse.eval_zero _
        have h2 : (Sparse.atom (R := Canonical) (arity := 1) 0).eval (fun _ => 1) = 1 :=
          Sparse.eval_atom _ _
        rw [h2] at h1
        exact (by decide : (1 : Canonical) ≠ 0) h1
      let pt := avoidBoxes (E * Sparse.atom 0) (terms_ne_nil_of_ne_zero hProdNz)
        (fun _ => Box.unit) (fun _ => ⟨by decide, by decide⟩)
      have hEa : E.eval pt.val ≠ 0 := eval_ne_zero_left_of_mul pt.property.2
      have ha0Ne : pt.val 0 ≠ 0 := by
        have h := eval_ne_zero_right_of_mul pt.property.2
        rwa [Sparse.eval_atom] at h
      let v0 := ofGaussian (pt.val 0)
      have hNormPos : 0 < normSq (pt.val 0) := normSq_pos ha0Ne
      have hv0Ge : BallValue.NormSqGe v0 (normSq (pt.val 0)) := by
        intro tol hTol
        refine ⟨1, by decide +kernel, fun _ _ _ => ?_⟩
        change normSq (pt.val 0) ≤ normSq (pt.val 0) + tol
        calc normSq (pt.val 0) = normSq (pt.val 0) + 0 := by ring1
        _ ≤ normSq (pt.val 0) + tol := Arithmetic.add_le_add_direct (Basic.le_refl _) hTol.le
      have hv0Le : BallValue.NormSqLe v0 (max 1 (normSq (pt.val 0))) := by
        intro tol hTol
        refine ⟨1, by decide +kernel, fun _ _ _ => ?_⟩
        change normSq (pt.val 0) ≤ max 1 (normSq (pt.val 0)) + tol
        calc normSq (pt.val 0) ≤ max 1 (normSq (pt.val 0)) := Basic.le_max_right _ _
        _ = max 1 (normSq (pt.val 0)) + 0 := by ring1
        _ ≤ max 1 (normSq (pt.val 0)) + tol := Arithmetic.add_le_add_direct (Basic.le_refl _) hTol.le
      let rTab := allDthRoots 2 (by decide) v0 hNormPos (Basic.le_max_left _ _) hv0Ge hv0Le
      let r0 := rTab.roots 0
      let u : Fin 2 → BallValue := fun i => if i.val = 0 then r0 else neg r0
      have hr0Sq : ApproxEq (pow r0 2) v0 := rTab.pow_eq 0
      have hNegSq : ApproxEq (pow (neg r0) 2) v0 := by
        have hP : ApproxEq (pow (neg r0) 2) (pow r0 2) := by
          change ApproxEq (mul (mul one (neg r0)) (neg r0)) (mul (mul one r0) r0)
          have h1 : ApproxEq (mul one (neg r0)) (neg r0) := BallValue.one_mul (neg r0)
          have h2 : ApproxEq (mul one r0) r0 := BallValue.one_mul r0
          have hNegMul : ApproxEq (mul (neg r0) (neg r0)) (mul r0 r0) :=
            approxEq_trans (ringEval.neg_mul r0 (neg r0))
              (approxEq_trans (BallValue.neg_congr (ringEval.mul_neg r0 r0)) (ringEval.neg_neg _))
          exact approxEq_trans (BallValue.mul_congr h1 (approxEq_refl _))
            (approxEq_trans hNegMul (BallValue.mul_congr (approxEq_symm h2) (approxEq_refl _)))
        exact approxEq_trans hP hr0Sq
      have hDiffNz : ¬ IsZero (sub r0 (neg r0)) := by
        intro hZ
        have h2r : ApproxEq (mul (ofGaussian 2) r0) (sub r0 (neg r0)) := by
          have h2Eq : (2 : Canonical) = 1 + 1 := by decide
          have hAdd : ApproxEq (mul (ofGaussian 2) r0) (add r0 r0) := by
            rw [h2Eq]
            exact approxEq_trans (BallValue.mul_congr (BallValue.ofGaussian_add 1 1) (approxEq_refl _))
              (approxEq_trans (BallValue.mul_comm _ _)
                (approxEq_trans (ringEval.arithmetic.left_distrib r0 one one)
                  (BallValue.add_congr (ringEval.mul_one r0) (ringEval.mul_one r0))))
          exact approxEq_trans hAdd (BallValue.add_congr (approxEq_refl _) (approxEq_symm (ringEval.neg_neg r0)))
        have h2rZ : IsZero (mul (ofGaussian 2) r0) := approxEq_trans h2r hZ
        have hr0Z : IsZero r0 := BallValue.zero_of_mul_zero_of_ne_zero
          (BallValue.ofGaussian_ne_zero (by decide : (2 : Canonical) ≠ 0)) h2rZ
        have hv0Z : IsZero v0 := approxEq_trans (approxEq_symm hr0Sq)
          (approxEq_trans (BallValue.mul_congr (approxEq_refl _) hr0Z) (ringEval.mul_zero _))
        exact BallValue.ofGaussian_ne_zero ha0Ne hv0Z
      have hDiffGe : ∃ eta : Rational, 0 < eta ∧ BallValue.NormSqGe (sub r0 (neg r0)) eta := by
        have h2r : ApproxEq (mul (ofGaussian 2) r0) (sub r0 (neg r0)) := by
          have h2Eq : (2 : Canonical) = 1 + 1 := by decide
          have hAdd : ApproxEq (mul (ofGaussian 2) r0) (add r0 r0) := by
            rw [h2Eq]
            exact approxEq_trans (BallValue.mul_congr (BallValue.ofGaussian_add 1 1) (approxEq_refl _))
              (approxEq_trans (BallValue.mul_comm _ _)
                (approxEq_trans (ringEval.arithmetic.left_distrib r0 one one)
                  (BallValue.add_congr (ringEval.mul_one r0) (ringEval.mul_one r0))))
          exact approxEq_trans hAdd (BallValue.add_congr (approxEq_refl _) (approxEq_symm (ringEval.neg_neg r0)))
        have hr0Ge : BallValue.NormSqGe r0 (min 1 (normSq (pt.val 0))) :=
          BallValue.normSqGe_of_pow_ge (by decide : 0 < 2) hNormPos
            (BallValue.NormSqGe.congr (approxEq_symm hr0Sq) hv0Ge)
        have hmPos : 0 < min 1 (normSq (pt.val 0)) := Basic.lt_min (by decide +kernel) hNormPos
        have h4Ge : BallValue.NormSqGe (ofGaussian 2) 4 := by
          intro tol hTol; refine ⟨1, by decide +kernel, fun _ _ _ => ?_⟩
          change (4 : Rational) ≤ normSq (2 : Canonical) + tol
          have hN2 : normSq (2 : Canonical) = 4 := by decide +kernel
          rw [hN2]
          calc (4 : Rational) = 4 + 0 := by ring1
          _ ≤ 4 + tol := Arithmetic.add_le_add_direct (Basic.le_refl _) hTol.le
        exact ⟨4 * min 1 (normSq (pt.val 0)),
          Arithmetic.mul_pos_direct (by decide +kernel) hmPos,
          BallValue.NormSqGe.congr h2r
            (BallValue.NormSqGe.mul (by decide +kernel) hmPos.le h4Ge hr0Ge)⟩
      obtain ⟨eta, hEtaPos, hEtaGe⟩ := hDiffGe
      let invDiff := inv (sub r0 (neg r0)) hEtaPos hEtaGe
      have hTowerValid : splitDenomFormula.tower.ValidIn ringEval.toEvalStructure
          (fun k => ofGaussian (pt.val k)) u := by
        refine ⟨⟨True.intro, v0, .var 0 v0 (approxEq_refl v0), hr0Sq⟩,
          v0, .var 0 v0 (approxEq_refl v0), hNegSq⟩
      have hOutEval : splitDenomFormula.output.EvalIn ringEval.toEvalStructure
          (combineEnv (fun k => ofGaussian (pt.val k)) u) invDiff := by
        refine .div (.const 1 one (approxEq_refl one))
          (.sub (.var 1 r0 (approxEq_refl r0)) (.var 2 (neg r0) (approxEq_refl (neg r0)))
            (approxEq_refl (sub r0 (neg r0)))) hDiffNz ?_
        exact approxEq_trans (BallValue.mul_comm _ _) (mul_inv_cancel_ball _ hEtaPos hEtaGe)
      exact hRefute (V := BallValue) ringEval pt.val u invDiff hEa hTowerValid hOutEval

/-- Zero radicand `u_1^2 = 0` with output `a_0 + u_1` eliminates to a `.regular` integral tower. -/
private def zeroRadicandFormula : RadicalFormula 1 1 :=
  let t1 : RadicalTower 1 1 := .snoc .nil ⟨2, Nat.le_refl 2, .const 0⟩
  ⟨t1, .add (.var 0) (.var 1)⟩

/-- Zero radicand stages are handled cleanly without false invalidity. -/
example : isRegularResult (eliminateFormula zeroRadicandFormula) = true := by
  cases hRes : eliminateFormula zeroRadicandFormula with
  | regular => rfl
  | invalid E hENz hRefute =>
      exfalso
      let pt := avoidBoxes E (terms_ne_nil_of_ne_zero hENz)
        (fun _ => Box.unit) (fun _ => ⟨by decide, by decide⟩)
      have hPowZ : ApproxEq (pow zero 2) zero := by
        change ApproxEq (mul (mul one zero) zero) zero
        exact ringEval.mul_zero _
      have hTowerValid : zeroRadicandFormula.tower.ValidIn ringEval.toEvalStructure
          (fun k => ofGaussian (pt.val k)) (fun _ => zero) :=
        ⟨True.intro, zero, .const 0 zero (approxEq_refl zero), hPowZ⟩
      have hOutEval : zeroRadicandFormula.output.EvalIn ringEval.toEvalStructure
          (combineEnv (fun k => ofGaussian (pt.val k)) (fun _ => zero))
          (add (ofGaussian (pt.val 0)) zero) :=
        .add (.var 0 (ofGaussian (pt.val 0)) (approxEq_refl _))
          (.var 1 zero (approxEq_refl zero)) (approxEq_refl _)
      exact hRefute (V := BallValue) ringEval pt.val (fun _ => zero) (add (ofGaussian (pt.val 0)) zero)
        pt.property.2 hTowerValid hOutEval

/-- Nilpotent denominator `1 / u_1` when `u_1^2 = 0` has no valid evaluation and its multiplication
matrix has minimal Drazin order equal to the tower rank (`2`). -/
private def zeroRadTower : IntegralTower 1 1 2 :=
  .snoc .nil 2 (by decide) (fun _ => 0)

private def nilpotentU1 : AlgElem 1 2 :=
  fun i => if i.val = 1 then Sparse.constant 1 else 0

/-- Drazin characteristic-polynomial analysis classifies `u_1` (`u_1^2 = 0`) as nilpotent (order 2 = rank). -/
example : (lowestTermDecomp (charPoly (mulMat zeroRadTower nilpotentU1))
    (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).order = 2 := by
  decide +kernel

/-- Nilpotent denominator `1 / u_1` (`u_1^2 = 0`) admits no valid evaluation at any point. -/
private def nilpotentDenomFormula : RadicalFormula 1 1 :=
  let t1 : RadicalTower 1 1 := .snoc .nil ⟨2, Nat.le_refl 2, .const 0⟩
  ⟨t1, .div (.const 1) (.var 1)⟩

example (a : Fin 1 → Canonical) (u : Fin 1 → BallValue) (val : BallValue) :
    ¬ (nilpotentDenomFormula.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u ∧
      nilpotentDenomFormula.output.EvalIn ringEval.toEvalStructure
        (combineEnv (fun k => ofGaussian (a k)) u) val) := by
  rintro ⟨⟨_, rVal, hR, hPow⟩, hOut⟩
  cases hR with
  | const _ _ hReq =>
      have huZ : IsZero (u 0) := ringEval.isZero_of_pow_zero (approxEq_trans hPow hReq)
      cases hOut with
      | div _ hDen hDenNz _ =>
          cases hDen with
          | var _ _ hDeq =>
              exact hDenNz (approxEq_trans hDeq huZ)

/-- Explicit division by zero `1 / 0` admits no valid evaluation at any point. -/
private def divZeroFormula : RadicalFormula 1 0 :=
  ⟨.nil, .div (.const 1) (.const 0)⟩

example (a : Fin 1 → Canonical) (u : Fin 0 → BallValue) (val : BallValue) :
    ¬ divZeroFormula.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun k => ofGaussian (a k)) u) val := by
  intro hOut
  cases hOut with
  | div _ hDen hDenNz _ =>
      cases hDen with
      | const _ _ hDeq =>
          exact hDenNz hDeq

/-! ## Solvable positive controls (heights 1 and 2) -/

/-- Height-1 quadratic radical tower `u_0^2 = a_0` (`z^2 - a`). -/
private def quadraticTower : IntegralTower 1 1 2 :=
  .snoc .nil 2 (by decide) (fun _ => Sparse.atom 0)

/-- Height-1 cubic radical tower `u_0^3 = a_0` (`z^3 - a`). -/
private def cubicTower : IntegralTower 1 1 3 :=
  .snoc .nil 3 (by decide) (fun _ => Sparse.atom 0)

/-- Height-2 nested radical tower `u_0^2 = a_0`, `u_1^2 = a_1 + u_0`. -/
private def nestedHeight2Tower : IntegralTower 2 2 4 :=
  let base : IntegralTower 2 1 2 := .snoc .nil 2 (by decide) (fun _ => Sparse.atom 0)
  .snoc base 2 (by decide) (fun i => if i.val = 0 then Sparse.atom 1 else Sparse.constant 1)

/-- Positive control: any family of regular loops on `u^2 = a` has abelian (depth-1 trivial) monodromy. -/
example {m : Nat} {aBound excMin dvOut stepBound : Rational}
    (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq quadraticTower aBound excMin dvOut)
    {a0 : Fin 1 → Canonical} (ha0 : ∀ k, normSq (a0 k) ≤ aBound)
    (hGap0 : excMin ≤ normSq ((integralTowerGapPoly quadraticTower).eval a0))
    (loops : Fin m → CoeffLoop quadraticTower a0 aBound excMin stepBound) :
    Action.Trivial (derivedAt
      (towerMonodromyAction quadraticTower ⟨True.intro, Nat.le_refl 2⟩ hAB hExc hDv hStepLe ha0 hGap0 loops) 1) :=
  tower_monodromy_solvable quadraticTower ⟨True.intro, Nat.le_refl 2⟩ hAB hExc hDv hStepLe ha0 hGap0 loops

/-- Positive control: any family of regular loops on `u^3 = a` has abelian (depth-1 trivial) monodromy. -/
example {m : Nat} {aBound excMin dvOut stepBound : Rational}
    (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq cubicTower aBound excMin dvOut)
    {a0 : Fin 1 → Canonical} (ha0 : ∀ k, normSq (a0 k) ≤ aBound)
    (hGap0 : excMin ≤ normSq ((integralTowerGapPoly cubicTower).eval a0))
    (loops : Fin m → CoeffLoop cubicTower a0 aBound excMin stepBound) :
    Action.Trivial (derivedAt
      (towerMonodromyAction cubicTower ⟨True.intro, by decide⟩ hAB hExc hDv hStepLe ha0 hGap0 loops) 1) :=
  tower_monodromy_solvable cubicTower ⟨True.intro, by decide⟩ hAB hExc hDv hStepLe ha0 hGap0 loops

/-- Positive control: any family of regular loops on the height-2 nested radical `u_0^2 = a_0`,
`u_1^2 = a_1 + u_0` has solvable (depth-2 trivial) monodromy. -/
example {m : Nat} {aBound excMin dvOut stepBound : Rational}
    (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepLe : stepBound ≤ stepReq nestedHeight2Tower aBound excMin dvOut)
    {a0 : Fin 2 → Canonical} (ha0 : ∀ k, normSq (a0 k) ≤ aBound)
    (hGap0 : excMin ≤ normSq ((integralTowerGapPoly nestedHeight2Tower).eval a0))
    (loops : Fin m → CoeffLoop nestedHeight2Tower a0 aBound excMin stepBound) :
    Action.Trivial (derivedAt
      (towerMonodromyAction nestedHeight2Tower ⟨⟨True.intro, Nat.le_refl 2⟩, Nat.le_refl 2⟩
        hAB hExc hDv hStepLe ha0 hGap0 loops) 2) :=
  tower_monodromy_solvable nestedHeight2Tower ⟨⟨True.intro, Nat.le_refl 2⟩, Nat.le_refl 2⟩
    hAB hExc hDv hStepLe ha0 hGap0 loops

/-! ## Pole avoidance and Topological Abel–Ruffini theorem checks -/

/-- Formula-specific pole avoidance inside an arbitrary open ball around `0` in degree `5`. -/
private def poleLocus5 : BasePoly 5 :=
  Sparse.mul (Sparse.atom 0) (Sparse.add (Sparse.atom 1) (Sparse.constant (-1 : Canonical)))

private theorem poleLocus5_ne_zero : poleLocus5 ≠ 0 := by
  intro hZ
  have hEval : poleLocus5.eval (fun _ => (2 : Canonical)) = 0 := by
    rw [hZ]; exact Sparse.eval_zero _
  have hVal : poleLocus5.eval (fun _ => (2 : Canonical)) = 2 := by
    decide +kernel
  rw [hVal] at hEval
  exact (by decide : (2 : Canonical) ≠ 0) hEval

/-- `regular_vieta_point_in_ball` constructs a distinct quintic root tuple inside `B(0, 1/4)`
avoiding `a_0 * (a_1 - 1) = 0`. -/
example : ∃ p : Fin 5 → Canonical,
    (∀ i j : Fin 5, i ≠ j → p i ≠ p j) ∧
    poleLocus5.eval (vietaCoeffs p) ≠ 0 ∧
    (∀ j : Fin 5, normSq (vietaCoeffs p j - 0) < (1 / 4 : Rational)) :=
  let res := regular_vieta_point_in_ball poleLocus5 poleLocus5_ne_zero
    (fun _ => 0) (by decide : (0 : Rational) < 1 / 4)
  ⟨res.val, res.property.1, res.property.2.1, res.property.2.2⟩

private theorem atom0_ne_zero_1 : (Sparse.atom (0 : Fin 1) : BasePoly 1) ≠ 0 := by
  intro hZ
  have hEval : (Sparse.atom (0 : Fin 1) : BasePoly 1).eval (fun _ => (1 : Canonical)) = 0 := by
    rw [hZ]; exact Sparse.eval_zero _
  have hVal : (Sparse.atom (0 : Fin 1) : BasePoly 1).eval (fun _ => (1 : Canonical)) = 1 := by
    decide +kernel
  rw [hVal] at hEval
  exact (by decide : (1 : Canonical) ≠ 0) hEval

/-- `regular_vieta_point_in_ball` also works below degree 2 (e.g. `n = 1`, no `2 ≤ n` guard). -/
example : ∃ p : Fin 1 → Canonical,
    (∀ i j : Fin 1, i ≠ j → p i ≠ p j) ∧
    (Sparse.atom (0 : Fin 1) : BasePoly 1).eval (vietaCoeffs p) ≠ 0 ∧
    (∀ j : Fin 1, normSq (vietaCoeffs p j - 0) < (1 / 4 : Rational)) :=
  let res := regular_vieta_point_in_ball (Sparse.atom (0 : Fin 1) : BasePoly 1) atom0_ne_zero_1
    (fun _ => 0) (by decide : (0 : Rational) < 1 / 4)
  ⟨res.val, res.property.1, res.property.2.1, res.property.2.2⟩

/-- Positive formula-level monodromy root-fixing check (no transitivity or nonsolvability required). -/
example {n h m : Nat} (Phi : RadicalFormula n h)
    (p : Fin n → Canonical) (hpDist : ∀ i j : Fin n, i ≠ j → p i ≠ p j)
    (hEp : (formulaExceptionalPoly Phi).eval (vietaCoeffs p) ≠ 0)
    (u0 : Fin h → BallValue) (val0 : BallValue)
    (hVal0 : Phi.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (vietaCoeffs p k)) u0)
    (hOut0 : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun k => ofGaussian (vietaCoeffs p k)) u0) val0)
    (k0 : Fin n) (hk0 : ApproxEq val0 (ofGaussian (p k0)))
    (perms : Fin m → Bijection n n) :
    ∀ ⦃perm⦄, (derivedAt (Action.generated perms) h).contains perm →
      perm.forward k0 = k0 :=
  radical_formula_monodromy_fixes_root Phi p hpDist hEp u0 val0 hVal0 hOut0 k0 hk0 perms

/-- Non-transitive obstruction check: moving every root at derived depth `h` suffices. -/
example {n h m : Nat} (Phi : RadicalFormula n h)
    (p : Fin n → Canonical) (hpDist : ∀ i j : Fin n, i ≠ j → p i ≠ p j)
    (hEp : (formulaExceptionalPoly Phi).eval (vietaCoeffs p) ≠ 0)
    (u0 : Fin h → BallValue) (val0 : BallValue)
    (hVal0 : Phi.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (vietaCoeffs p k)) u0)
    (hOut0 : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun k => ofGaussian (vietaCoeffs p k)) u0) val0)
    (hRoot0 : IsZero (evalGenericMonic ringEval (vietaCoeffs p) val0))
    (perms : Fin m → Bijection n n)
    (hNoFix : ∀ k : Fin n, ∃ perm,
      (derivedAt (Action.generated perms) h).contains perm ∧ perm.forward k ≠ k) :
    False :=
  radical_obstruction_of_no_fixed_point Phi p hpDist hEp u0 val0 hVal0 hOut0 hRoot0 perms hNoFix

/-- Simplified general nonsolvable-monodromy obstruction taking `Phi` directly. -/
example {n h m : Nat} (Phi : RadicalFormula n h)
    (p : Fin n → Canonical) (hpDist : ∀ i j : Fin n, i ≠ j → p i ≠ p j)
    (hEp : (formulaExceptionalPoly Phi).eval (vietaCoeffs p) ≠ 0)
    (u0 : Fin h → BallValue) (val0 : BallValue)
    (hVal0 : Phi.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (vietaCoeffs p k)) u0)
    (hOut0 : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun k => ofGaussian (vietaCoeffs p k)) u0) val0)
    (hRoot0 : IsZero (evalGenericMonic ringEval (vietaCoeffs p) val0))
    (perms : Fin m → Bijection n n)
    (hTrans : ∀ i j : Fin n, ∃ perm, (Action.generated perms).contains perm ∧ perm.forward i = j)
    (hNonsolv : ¬ Action.Trivial (derivedAt (Action.generated perms) h)) :
    False :=
  radical_obstruction_of_nonsolvable_monodromy Phi p hpDist hEp u0 val0 hVal0 hOut0 hRoot0 perms hTrans hNonsolv

/-- Pointwise Abel–Ruffini check even at the repeated-root point `a = 0` (when `E_Phi(0) ≠ 0`). -/
example {h : Nat} (Phi : RadicalFormula 5 h)
    (hE0 : (formulaExceptionalPoly Phi).eval (fun _ : Fin 5 => 0) ≠ 0)
    (u : Fin h → BallValue) (val : BallValue)
    (hVal : Phi.tower.ValidIn ringEval.toEvalStructure (fun _ : Fin 5 => ofGaussian 0) u)
    (hOut : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun _ : Fin 5 => ofGaussian 0) u) val) :
    ¬ IsZero (evalGenericMonic ringEval (fun _ : Fin 5 => 0) val) :=
  topological_abel_ruffini_pointwise (Nat.le_refl 5) Phi (fun _ : Fin 5 => 0) hE0 u val hVal hOut

/-- Quantitative apartness check: explicit positive rational lower bound `|G_n(val, a)|² ≥ eta`
uniform over all valid evaluations of `Phi` at any `a` avoiding `formulaExceptionalPoly Phi`. -/
example {n h : Nat} (hn : 5 ≤ n) (Phi : RadicalFormula n h)
    (a : Fin n → Canonical) (ha : (formulaExceptionalPoly Phi).eval a ≠ 0) :
    ∃ eta : Rational, 0 < eta ∧
      ∀ (u : Fin h → BallValue) (val : BallValue),
        Phi.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u →
        Phi.output.EvalIn ringEval.toEvalStructure (combineEnv (fun k => ofGaussian (a k)) u) val →
        NormSqGe (evalGenericMonic ringEval a val) eta :=
  let res := topological_abel_ruffini_apartness hn Phi a ha
  ⟨res.val, res.property.1, res.property.2⟩

/-- Zariski-open obstruction check (no open ball required). -/
example {n h : Nat} (hn : 5 ≤ n) (Phi : RadicalFormula n h) :
    ¬ ∃ E : BasePoly n, E ≠ 0 ∧
      ∀ a : Fin n → Canonical, E.eval a ≠ 0 →
        ∃ (u : Fin h → BallValue) (val : BallValue),
          Phi.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u ∧
          Phi.output.EvalIn ringEval.toEvalStructure (combineEnv (fun k => ofGaussian (a k)) u) val ∧
          IsZero (evalGenericMonic ringEval a val) :=
  no_zariski_root_branch hn Phi

/-- Headline quintic unsolvability check for any radical formula of arbitrary height `h`. -/
example {h : Nat} (Phi : RadicalFormula 5 h) (center : Fin 5 → Canonical) {radius : Rational}
    (hRad : 0 < radius) : ¬ RepresentsLocalRootBranch Phi center radius :=
  quintic_unsolvable_by_radicals Phi center hRad

/-- Uniform Topological Abel–Ruffini check instantiated at degree `6` and arbitrary height `h`. -/
example {h : Nat} (Phi : RadicalFormula 6 h) (center : Fin 6 → Canonical) {radius : Rational}
    (hRad : 0 < radius) : ¬ RepresentsLocalRootBranch Phi center radius :=
  topological_abel_ruffini (by decide : 5 ≤ 6) Phi center hRad

/-- Uniform Topological Abel–Ruffini check for arbitrary `n ≥ 5` and arbitrary height `h`. -/
example {n h : Nat} (hn : 5 ≤ n) (Phi : RadicalFormula n h) (center : Fin n → Canonical)
    {radius : Rational} (hRad : 0 < radius) : ¬ RepresentsLocalRootBranch Phi center radius :=
  topological_abel_ruffini hn Phi center hRad

/-! ## Generic sufficiency (`n ≤ 4`) and complete radical-solvability biconditional -/

/-- Generic linear (`n = 1`) and quadratic (`n = 2`) formulas solve everywhere on `BallValue`. -/
example (a : Fin 1 → Canonical) :
    ∃ (u : Fin 0 → BallValue) (val : BallValue),
      linearFormula.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u ∧
      linearFormula.output.EvalIn ringEval.toEvalStructure (combineEnv (fun k => ofGaussian (a k)) u) val ∧
      IsZero (evalGenericMonic ringEval a val) :=
  linearFormula_global_solves a

example (a : Fin 2 → Canonical) :
    ∃ (u : Fin 1 → BallValue) (val : BallValue),
      quadraticFormula.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u ∧
      quadraticFormula.output.EvalIn ringEval.toEvalStructure (combineEnv (fun k => ofGaussian (a k)) u) val ∧
      IsZero (evalGenericMonic ringEval a val) :=
  quadraticFormula_global_solves a

/-- Generic cubic Cardano (`n = 3`) and quartic Ferrari (`n = 4`) formulas solve on their
nonempty Zariski-open loci on `BallValue`. -/
example (a : Fin 3 → Canonical) (ha : cardanoExceptional.eval a ≠ 0) :
    ∃ (u : Fin 2 → BallValue) (val : BallValue),
      cardanoFormula.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u ∧
      cardanoFormula.output.EvalIn ringEval.toEvalStructure (combineEnv (fun k => ofGaussian (a k)) u) val ∧
      IsZero (evalGenericMonic ringEval a val) :=
  cardanoFormula_global_solves a ha

example (a : Fin 4 → Canonical) (ha : ferrariExceptional.eval a ≠ 0) :
    ∃ (u : Fin 4 → BallValue) (val : BallValue),
      ferrariFormula.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u ∧
      ferrariFormula.output.EvalIn ringEval.toEvalStructure (combineEnv (fun k => ofGaussian (a k)) u) val ∧
      IsZero (evalGenericMonic ringEval a val) :=
  ferrariFormula_global_solves a ha

/-- `S_4` is solvable and `S_5` is nonsolvable via `fullSymmetricAction_solvable_iff`. -/
example : ∃ d : Nat, Action.Trivial (derivedAt (fullSymmetricAction 4) d) :=
  (fullSymmetricAction_solvable_iff 4).mpr (Nat.le_refl 4)

example : ¬ ∃ d : Nat, Action.Trivial (derivedAt (fullSymmetricAction 5) d) :=
  fun h => (by decide : ¬ 5 ≤ 4) ((fullSymmetricAction_solvable_iff 5).mp h)

/-- Guard-free generic degree biconditional instantiated at `n = 0` (negative), `n = 4` (positive),
and `n = 5` (negative). -/
example : ¬ ∃ (h : Nat) (Phi : RadicalFormula 0 h) (center : Fin 0 → Canonical) (radius : Rational),
    0 < radius ∧ RepresentsLocalRootBranch Phi center radius :=
  fun h => (by decide : ¬ (1 ≤ 0 ∧ 0 ≤ 4)) ((generic_radical_solvability_iff 0).mp h)

example : ∃ (h : Nat) (Phi : RadicalFormula 4 h) (center : Fin 4 → Canonical) (radius : Rational),
    0 < radius ∧ RepresentsLocalRootBranch Phi center radius :=
  (generic_radical_solvability_iff 4).mpr ⟨by decide, Nat.le_refl 4⟩

example : ¬ ∃ (h : Nat) (Phi : RadicalFormula 5 h) (center : Fin 5 → Canonical) (radius : Rational),
    0 < radius ∧ RepresentsLocalRootBranch Phi center radius :=
  fun h => (by decide : ¬ (1 ≤ 5 ∧ 5 ≤ 4)) ((generic_radical_solvability_iff 5).mp h)

/-- Global Zariski-open and universal-ball generic radical-solvability biconditionals (no `1 ≤ n` guard). -/
example (n : Nat) :
    (∃ (h : Nat) (Phi : RadicalFormula n h), RepresentsZariskiRootBranch Phi) ↔
      1 ≤ n ∧ n ≤ 4 :=
  generic_zariski_radical_solvability_iff n

example (n : Nat) :
    (∃ (h : Nat) (Phi : RadicalFormula n h),
        ∀ (center : Fin n → Canonical) (radius : Rational),
          RepresentsLocalRootBranch Phi center radius) ↔
      1 ≤ n ∧ n ≤ 4 :=
  generic_universal_ball_solvability_iff n

/-- Complete 4-way generic solvable-group biconditionals for arbitrary degree `n ≥ 1`. -/
example {n : Nat} (hn : 1 ≤ n) :
    (∃ (h : Nat) (Phi : RadicalFormula n h) (center : Fin n → Canonical)
        (radius : Rational), 0 < radius ∧ RepresentsLocalRootBranch Phi center radius) ↔
      (∃ d : Nat, Action.Trivial (derivedAt (fullSymmetricAction n) d)) :=
  generic_radical_solvability_iff_solvable hn

example {n : Nat} (hn : 1 ≤ n) :
    (∃ (h : Nat) (Phi : RadicalFormula n h),
        ∀ (center : Fin n → Canonical) (radius : Rational),
          RepresentsLocalRootBranch Phi center radius) ↔
      (∃ d : Nat, Action.Trivial (derivedAt (fullSymmetricAction n) d)) :=
  generic_universal_ball_solvability_iff_solvable hn

example {n : Nat} (hn : 1 ≤ n) :
    (∃ (h : Nat) (Phi : RadicalFormula n h), RepresentsZariskiRootBranch Phi) ↔
      (∃ d : Nat, Action.Trivial (derivedAt (fullSymmetricAction n) d)) :=
  generic_zariski_radical_solvability_iff_solvable hn

end TestPurelib.Algebra.Radical
