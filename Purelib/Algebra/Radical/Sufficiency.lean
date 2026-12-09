module

public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.CyclotomicRadical
public import Purelib.Algebra.Galois.KummerDescent
public import Purelib.Algebra.Radical.AbelRuffini
public import Purelib.Algebra.Radical.BallValue
public import Purelib.Algebra.Radical.Elimination
public import Purelib.Algebra.Radical.Syntax
public import Purelib.Data.Fin.Bijection.Derived
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Polynomial.Dense.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Galois.SolvableSeries
import Purelib.Algebra.NatCast
import Purelib.Algebra.Radical.Newton
import Purelib.Algebra.Radical.RootTable
import Purelib.Data.Fin.Bijection.Perfect.Five
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Gaussian.Avoidance
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Radical sufficiency, tower compilation, and the generic degree biconditional

Compiles any purely rational `PureRadicalTower` into a denominator-free
`RadicalFormula 0 h` with universal branch soundness across every `RingEval V`,
exhibits explicit generic radical formulas for degrees `n = 1, 2, 3, 4` on
`BallValue` (linear, quadratic, Cardano cubic, Ferrari quartic), and combines
them with `topological_abel_ruffini` to prove the complete generic biconditional
`generic_radical_solvability_iff` and `generic_radical_solvability_iff_solvable`.
-/

public section

namespace Purelib.Algebra.Radical.Sufficiency

open Purelib.Algebra.Galois
open Purelib.Algebra.Radical
open Purelib.Algebra.Radical.AbelRuffini
open Purelib.Algebra.Radical.BallValue
  (ApproxEq IsZero NormSqLe NormSqGe ofGaussian zero one add neg sub mul pow ringEval
   approxEq_refl approxEq_symm approxEq_trans div_pos_direct
   normSqGe_of_pow_ge normSqGe_of_mul_eqv_ofGaussian not_isZero_of_normSqGe)
open Purelib.Algebra.Radical.Elimination
open Purelib.Algebra.Radical.Newton (inv mul_inv_cancel_ball)
open Purelib.Algebra.Radical.RootTable (allDthRoots)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.Gaussian.Basic (Canonical add_re add_im neg_re neg_im sub_re sub_im mul_re mul_im)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_pos normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_le_add_direct)
open Purelib.Data.Rat.Fraction.Order.Basic renaming
  le_max_left → rat_le_max_left,
  min_le_left → rat_min_le_left,
  min_le_right → rat_min_le_right,
  lt_min → rat_lt_min
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Multivariate

/-! ## Section 1: Ring-evaluation reflection for `Sparse Canonical k` and `EvalIn` uniqueness -/

/-- Exact embedding of a canonical rational number into `Canonical` (`im = 0`). -/
@[expose] def ratToGaussian (q : Rational) : Canonical := ⟨q, 0⟩

theorem ratToGaussian_zero : ratToGaussian 0 = 0 := rfl

theorem ratToGaussian_one : ratToGaussian 1 = 1 := rfl

theorem ratToGaussian_add (a b : Rational) :
    ratToGaussian (a + b) = ratToGaussian a + ratToGaussian b := by
  apply Canonical.ext
  · rfl
  · change (0 : Rational) = 0 + 0; ring1

theorem ratToGaussian_neg (a : Rational) :
    ratToGaussian (-a) = -ratToGaussian a := by
  apply Canonical.ext
  · rfl
  · change (0 : Rational) = -0; ring1

theorem ratToGaussian_sub (a b : Rational) :
    ratToGaussian (a - b) = ratToGaussian a - ratToGaussian b := by
  apply Canonical.ext
  · rfl
  · change (0 : Rational) = 0 - 0; ring1

theorem ratToGaussian_mul (a b : Rational) :
    ratToGaussian (a * b) = ratToGaussian a * ratToGaussian b := by
  apply Canonical.ext
  · change a * b = a * b - 0 * 0; ring1
  · change (0 : Rational) = a * 0 + 0 * b; ring1

/-- Evaluation of a `RatExpr` in a `RingEval` is unique up to `R.eqv`. -/
theorem evalIn_unique {V : Type*} (R : RingEval V) {arity : Nat} (env : Fin arity → V)
    {e : RatExpr arity} {v1 v2 : V}
    (h1 : e.EvalIn R.toEvalStructure env v1) (h2 : e.EvalIn R.toEvalStructure env v2) :
    R.eqv v1 v2 := by
  induction h1 generalizing v2 with
  | const c v1 hc1 =>
      cases h2 with
      | const _ _ hc2 => exact R.equivalence.eqv_trans hc1 (R.equivalence.eqv_symm hc2)
  | var i v1 hi1 =>
      cases h2 with
      | var _ _ hi2 => exact R.equivalence.eqv_trans hi1 (R.equivalence.eqv_symm hi2)
  | add _ _ hAdd1 ihL ihR =>
      cases h2 with
      | add hl2 hr2 hAdd2 =>
          exact R.equivalence.eqv_trans hAdd1
            (R.equivalence.eqv_trans (R.equivalence.add_congr (ihL hl2) (ihR hr2)) (R.equivalence.eqv_symm hAdd2))
  | neg _ hNeg1 ih =>
      cases h2 with
      | neg he2 hNeg2 =>
          exact R.equivalence.eqv_trans hNeg1 (R.equivalence.eqv_trans (R.equivalence.neg_congr (ih he2))
            (R.equivalence.eqv_symm hNeg2))
  | sub _ _ hSub1 ihL ihR =>
      cases h2 with
      | sub hl2 hr2 hSub2 =>
          exact R.equivalence.eqv_trans hSub1
            (R.equivalence.eqv_trans (R.equivalence.sub_congr (ihL hl2) (ihR hr2)) (R.equivalence.eqv_symm hSub2))
  | mul _ _ hMul1 ihL ihR =>
      cases h2 with
      | mul hl2 hr2 hMul2 =>
          exact R.equivalence.eqv_trans hMul1
            (R.equivalence.eqv_trans (R.equivalence.mul_congr (ihL hl2) (ihR hr2)) (R.equivalence.eqv_symm hMul2))
  | div _ _ hDenNz1 hDiv1 ihNum ihDen =>
      cases h2 with
      | div hNum2 hDen2 _ hDiv2 =>
          have hD := ihDen hDen2
          have hN := ihNum hNum2
          have hEqMul :=
            R.equivalence.eqv_trans hDiv1
              (R.equivalence.eqv_trans hN (R.equivalence.eqv_trans (R.equivalence.eqv_symm hDiv2)
                (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (R.equivalence.eqv_symm hD))))
          exact R.eqv_of_mul_cancel_right hDenNz1 hEqMul

/-- `EvalIn` is invariant under `R.eqv`-equivalent environments and values. -/
theorem evalIn_congr {V : Type*} (R : RingEval V) {arity : Nat}
    {env1 env2 : Fin arity → V} (hEnv : ∀ i, R.eqv (env1 i) (env2 i))
    {e : RatExpr arity} {v1 v2 : V} (hv : R.eqv v1 v2)
    (h1 : e.EvalIn R.toEvalStructure env1 v1) :
    e.EvalIn R.toEvalStructure env2 v2 := by
  induction h1 generalizing v2 with
  | const c _ hc => exact .const c v2 (R.equivalence.eqv_trans (R.equivalence.eqv_symm hv) hc)
  | var i _ hi => exact .var i v2 (R.equivalence.eqv_trans (R.equivalence.eqv_symm hv) (R.equivalence.eqv_trans hi
      (hEnv i)))
  | add _ _ hAdd ihL ihR =>
      exact .add (ihL (R.equivalence.eqv_refl _)) (ihR (R.equivalence.eqv_refl _)) (R.equivalence.eqv_trans
        (R.equivalence.eqv_symm hv) hAdd)
  | neg _ hNeg ih =>
      exact .neg (ih (R.equivalence.eqv_refl _)) (R.equivalence.eqv_trans (R.equivalence.eqv_symm hv) hNeg)
  | sub _ _ hSub ihL ihR =>
      exact .sub (ihL (R.equivalence.eqv_refl _)) (ihR (R.equivalence.eqv_refl _)) (R.equivalence.eqv_trans
        (R.equivalence.eqv_symm hv) hSub)
  | mul _ _ hMul ihL ihR =>
      exact .mul (ihL (R.equivalence.eqv_refl _)) (ihR (R.equivalence.eqv_refl _)) (R.equivalence.eqv_trans
        (R.equivalence.eqv_symm hv) hMul)
  | div _ _ hNz hDiv ihN ihD =>
      exact .div (ihN (R.equivalence.eqv_refl _)) (ihD (R.equivalence.eqv_refl _)) hNz
        (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_symm hv) (R.equivalence.eqv_refl _)) hDiv)

private def evalMonomialRing {V : Type*} (R : RingEval V) :
    {k : Nat} → Monomial k → (Fin k → V) → V
  | 0, .nil, _ => R.ofGaussian 1
  | _ + 1, .cons e tail, env =>
      R.mul (R.pow (env 0) e) (evalMonomialRing R tail (fun i => env i.succ))

private theorem evalMonomialRing_zero {V : Type*} (R : RingEval V) :
    (k : Nat) → (env : Fin k → V) → R.eqv (evalMonomialRing R (Monomial.zero k) env) (R.ofGaussian 1)
  | 0, _ => R.equivalence.eqv_refl _
  | k + 1, env =>
      R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.pow_zero (env 0)) (evalMonomialRing_zero R k
        (fun i => env i.succ)))
        (R.arithmetic.one_mul _)

private theorem evalMonomialRing_atom {V : Type*} (R : RingEval V) :
    {k : Nat} → (idx : Fin k) → (env : Fin k → V) →
      R.eqv (evalMonomialRing R (Monomial.atom k idx) env) (env idx)
  | 0, idx, _ => Fin.elim0 idx
  | k + 1, idx, env => by
      refine Fin.cases ?_ ?_ idx
      · change R.eqv (R.mul (R.pow (env 0) 1) (evalMonomialRing R (Monomial.zero k) _)) (env 0)
        have hP1 : R.eqv (R.pow (env 0) 1) (env 0) :=
          R.equivalence.eqv_trans (R.arithmetic.pow_succ (env 0) 0)
            (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.pow_zero (env 0))
              (R.equivalence.eqv_refl _)) (R.arithmetic.one_mul _))
        exact R.equivalence.eqv_trans (R.equivalence.mul_congr hP1 (evalMonomialRing_zero R k _)) (R.mul_one _)
      · intro j
        change R.eqv (R.mul (R.pow (env 0) 0) (evalMonomialRing R (Monomial.atom k j) _)) (env j.succ)
        exact R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.pow_zero (env 0))
          (evalMonomialRing_atom R j _)) (R.arithmetic.one_mul _)

private theorem ringEval_mul_mul_comm {V : Type*} (R : RingEval V) (a b c d : V) :
    R.eqv (R.mul (R.mul a b) (R.mul c d)) (R.mul (R.mul a c) (R.mul b d)) := by
  have u1 := R.arithmetic.mul_assoc a b (R.mul c d)
  have u2 : R.eqv (R.mul b (R.mul c d)) (R.mul c (R.mul b d)) :=
    R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.mul_assoc b c d))
      (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.mul_comm b c) (R.equivalence.eqv_refl d))
        (R.arithmetic.mul_assoc c b d))
  exact R.equivalence.eqv_trans u1 (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl a) u2)
    (R.equivalence.eqv_symm (R.arithmetic.mul_assoc a c _)))

private theorem evalMonomialRing_add {V : Type*} (R : RingEval V) :
    {k : Nat} → (m1 m2 : Monomial k) → (env : Fin k → V) →
      R.eqv (evalMonomialRing R (Monomial.add m1 m2) env)
        (R.mul (evalMonomialRing R m1 env) (evalMonomialRing R m2 env))
  | 0, .nil, .nil, _ => R.equivalence.eqv_symm (R.arithmetic.one_mul _)
  | _ + 1, .cons e1 t1, .cons e2 t2, env => by
      change R.eqv (R.mul (R.pow (env 0) (e1 + e2)) (evalMonomialRing R (Monomial.add t1 t2) _))
        (R.mul (R.mul (R.pow (env 0) e1) (evalMonomialRing R t1 _))
          (R.mul (R.pow (env 0) e2) (evalMonomialRing R t2 _)))
      have s1 := R.equivalence.mul_congr (R.pow_add (env 0) e1 e2) (evalMonomialRing_add R t1 t2 (fun i => env i.succ))
      exact R.equivalence.eqv_trans s1 (ringEval_mul_mul_comm R _ _ _ _)

private def evalTermRing {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (t : Term Canonical k) : V :=
  R.mul (R.ofGaussian t.coefficient) (evalMonomialRing R t.monomial env)

private theorem evalTermRing_product {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (t1 t2 : Term Canonical k) :
    R.eqv (evalTermRing R env ⟨Monomial.add t1.monomial t2.monomial, t1.coefficient * t2.coefficient⟩)
      (R.mul (evalTermRing R env t1) (evalTermRing R env t2)) := by
  unfold evalTermRing
  have s1 := R.equivalence.mul_congr (R.embedding.ofGaussian_mul t1.coefficient t2.coefficient)
    (evalMonomialRing_add R t1.monomial t2.monomial env)
  exact R.equivalence.eqv_trans s1 (ringEval_mul_mul_comm R _ _ _ _)

private def evalTermsRing {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V) :
    List (Term Canonical k) → V
  | [] => R.ofGaussian 0
  | t :: rest => R.add (evalTermRing R env t) (evalTermsRing R env rest)

private theorem evalTermsRing_insert {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (t : Term Canonical k) (ts : List (Term Canonical k)) :
    R.eqv (evalTermsRing R env (Terms.insert t ts))
      (R.add (evalTermRing R env t) (evalTermsRing R env ts)) := by
  induction ts with
  | nil =>
      unfold Terms.insert
      split
      · rename_i hZ
        change R.eqv (R.ofGaussian 0) (R.add (R.mul (R.ofGaussian t.coefficient) _) (R.ofGaussian 0))
        rw [hZ]
        exact R.equivalence.eqv_symm (R.equivalence.eqv_trans (R.add_zero _) (R.zero_mul _))
      · exact R.equivalence.eqv_refl _
  | cons hd tl ih =>
      unfold Terms.insert
      split
      · rename_i hZ
        have hTZ : R.eqv (evalTermRing R env t) (R.ofGaussian 0) := by
          unfold evalTermRing; rw [hZ]; exact R.zero_mul _
        exact R.equivalence.eqv_symm (R.equivalence.eqv_trans (R.equivalence.add_congr hTZ (R.equivalence.eqv_refl _))
          (R.arithmetic.zero_add _))
      · split
        · exact R.equivalence.eqv_refl _
        · split
          · rename_i hSame
            split
            · rename_i hCancel
              have hSum0 : R.eqv (R.add (evalTermRing R env t) (evalTermRing R env hd)) (R.ofGaussian 0) := by
                unfold evalTermRing
                rw [hSame]
                have s1 := R.equivalence.eqv_symm (R.right_distrib (R.ofGaussian t.coefficient)
                  (R.ofGaussian hd.coefficient) (evalMonomialRing R hd.monomial env))
                have s2 := R.equivalence.mul_congr (R.equivalence.eqv_symm
                  (R.embedding.ofGaussian_add t.coefficient hd.coefficient))
                  (R.equivalence.eqv_refl (evalMonomialRing R hd.monomial env))
                rw [hCancel] at s2
                exact R.equivalence.eqv_trans s1 (R.equivalence.eqv_trans s2 (R.zero_mul _))
              exact R.equivalence.eqv_symm (R.equivalence.eqv_trans (R.equivalence.eqv_symm
                (R.arithmetic.add_assoc _ _ _))
                (R.equivalence.eqv_trans (R.equivalence.add_congr hSum0 (R.equivalence.eqv_refl _))
                  (R.arithmetic.zero_add _)))
            · change R.eqv (R.add (R.mul (R.ofGaussian (t.coefficient + hd.coefficient))
                (evalMonomialRing R hd.monomial env)) (evalTermsRing R env tl))
                (R.add (evalTermRing R env t) (R.add (evalTermRing R env hd) (evalTermsRing R env tl)))
              have hComb : R.eqv (R.mul (R.ofGaussian (t.coefficient + hd.coefficient))
                  (evalMonomialRing R hd.monomial env))
                  (R.add (evalTermRing R env t) (evalTermRing R env hd)) := by
                unfold evalTermRing; rw [hSame]
                exact R.equivalence.eqv_trans (R.equivalence.mul_congr
                  (R.embedding.ofGaussian_add t.coefficient hd.coefficient) (R.equivalence.eqv_refl _))
                  (R.right_distrib _ _ _)
              exact R.equivalence.eqv_trans (R.equivalence.add_congr hComb (R.equivalence.eqv_refl _))
                (R.arithmetic.add_assoc _ _ _)
          · change R.eqv (R.add (evalTermRing R env hd) (evalTermsRing R env (Terms.insert t tl)))
              (R.add (evalTermRing R env t) (R.add (evalTermRing R env hd) (evalTermsRing R env tl)))
            exact R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _) ih)
              (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.add_assoc _ _ _))
                (R.equivalence.eqv_trans (R.equivalence.add_congr (R.arithmetic.add_comm _ _)
                  (R.equivalence.eqv_refl _)) (R.arithmetic.add_assoc _ _ _)))

private theorem evalTermsRing_accumulate {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (input result : List (Term Canonical k)) :
    R.eqv (evalTermsRing R env (Terms.accumulate input result))
      (R.add (evalTermsRing R env input) (evalTermsRing R env result)) := by
  induction input generalizing result with
  | nil => exact R.equivalence.eqv_symm (R.arithmetic.zero_add _)
  | cons hd tl ih =>
      change R.eqv (evalTermsRing R env (Terms.accumulate tl (Terms.insert hd result)))
        (R.add (R.add (evalTermRing R env hd) (evalTermsRing R env tl)) (evalTermsRing R env result))
      have s1 := R.equivalence.eqv_trans (ih (Terms.insert hd result))
        (R.equivalence.add_congr (R.equivalence.eqv_refl _) (evalTermsRing_insert R env hd result))
      have s2 : R.eqv (R.add (evalTermsRing R env tl) (R.add (evalTermRing R env hd) (evalTermsRing R env result)))
          (R.add (R.add (evalTermRing R env hd) (evalTermsRing R env tl)) (evalTermsRing R env result)) :=
        R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.add_assoc _ _ _))
          (R.equivalence.add_congr (R.arithmetic.add_comm _ _) (R.equivalence.eqv_refl _))
      exact R.equivalence.eqv_trans s1 s2

private theorem evalTermsRing_multiplyTerm {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (t : Term Canonical k) (input result : List (Term Canonical k)) :
    R.eqv (evalTermsRing R env (Terms.multiplyTerm t input result))
      (R.add (R.mul (evalTermRing R env t) (evalTermsRing R env input)) (evalTermsRing R env result)) := by
  induction input generalizing result with
  | nil => exact R.equivalence.eqv_symm (R.equivalence.eqv_trans (R.equivalence.add_congr (R.mul_zero _)
      (R.equivalence.eqv_refl _)) (R.arithmetic.zero_add _))
  | cons hd tl ih =>
      change R.eqv (evalTermsRing R env (Terms.multiplyTerm t tl (Terms.insert _ result)))
        (R.add (R.mul (evalTermRing R env t) (R.add (evalTermRing R env hd) (evalTermsRing R env tl)))
          (evalTermsRing R env result))
      have s1 := R.equivalence.eqv_trans (ih _)
        (R.equivalence.add_congr (R.equivalence.eqv_refl _)
          (R.equivalence.eqv_trans (evalTermsRing_insert R env _ result)
            (R.equivalence.add_congr (evalTermRing_product R env t hd) (R.equivalence.eqv_refl _))))
      have s2 : R.eqv (R.add (R.mul (evalTermRing R env t) (evalTermsRing R env tl))
            (R.add (R.mul (evalTermRing R env t) (evalTermRing R env hd)) (evalTermsRing R env result)))
          (R.add (R.mul (evalTermRing R env t) (R.add (evalTermRing R env hd) (evalTermsRing R env tl)))
            (evalTermsRing R env result)) :=
        R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.add_assoc _ _ _))
          (R.equivalence.add_congr
            (R.equivalence.eqv_trans (R.arithmetic.add_comm _ _) (R.equivalence.eqv_symm
              (R.arithmetic.left_distrib _ _ _)))
            (R.equivalence.eqv_refl _))
      exact R.equivalence.eqv_trans s1 s2

private theorem evalTermsRing_multiply {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (left right result : List (Term Canonical k)) :
    R.eqv (evalTermsRing R env (Terms.multiply left right result))
      (R.add (R.mul (evalTermsRing R env left) (evalTermsRing R env right)) (evalTermsRing R env result)) := by
  induction left generalizing result with
  | nil => exact R.equivalence.eqv_symm (R.equivalence.eqv_trans (R.equivalence.add_congr (R.zero_mul _)
      (R.equivalence.eqv_refl _)) (R.arithmetic.zero_add _))
  | cons hd tl ih =>
      change R.eqv (evalTermsRing R env (Terms.multiply tl right (Terms.multiplyTerm hd right result)))
        (R.add (R.mul (R.add (evalTermRing R env hd) (evalTermsRing R env tl)) (evalTermsRing R env right))
          (evalTermsRing R env result))
      have s1 := R.equivalence.eqv_trans (ih _)
        (R.equivalence.add_congr (R.equivalence.eqv_refl _) (evalTermsRing_multiplyTerm R env hd right result))
      have s2 : R.eqv (R.add (R.mul (evalTermsRing R env tl) (evalTermsRing R env right))
            (R.add (R.mul (evalTermRing R env hd) (evalTermsRing R env right)) (evalTermsRing R env result)))
          (R.add (R.mul (R.add (evalTermRing R env hd) (evalTermsRing R env tl)) (evalTermsRing R env right))
            (evalTermsRing R env result)) :=
        R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.add_assoc _ _ _))
          (R.equivalence.add_congr
            (R.equivalence.eqv_trans (R.arithmetic.add_comm _ _) (R.equivalence.eqv_symm (R.right_distrib _ _ _)))
            (R.equivalence.eqv_refl _))
      exact R.equivalence.eqv_trans s1 s2

private theorem evalTermsRing_negated {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (ts : List (Term Canonical k)) :
    R.eqv (evalTermsRing R env (ts.map fun t => ⟨t.monomial, -t.coefficient⟩))
      (R.neg (evalTermsRing R env ts)) := by
  induction ts with
  | nil =>
      have h0 : (-0 : Canonical) = 0 := by decide +kernel
      have hEq := R.embedding.ofGaussian_neg 0
      rw [h0] at hEq
      exact hEq
  | cons hd tl ih =>
      change R.eqv (R.add (R.mul (R.ofGaussian (-hd.coefficient)) (evalMonomialRing R hd.monomial env))
        (evalTermsRing R env (tl.map _))) (R.neg (R.add (evalTermRing R env hd) (evalTermsRing R env tl)))
      have hHd : R.eqv (R.mul (R.ofGaussian (-hd.coefficient)) (evalMonomialRing R hd.monomial env))
          (R.neg (evalTermRing R env hd)) :=
        R.equivalence.eqv_trans (R.equivalence.mul_congr (R.embedding.ofGaussian_neg hd.coefficient)
          (R.equivalence.eqv_refl _)) (R.neg_mul _ _)
      exact R.equivalence.eqv_trans (R.equivalence.add_congr hHd ih) (R.equivalence.eqv_symm (R.neg_add _ _))

/-- Evaluate a sparse polynomial over `Canonical` inside any `RingEval V`. -/
private def evalSparseRing {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (p : Sparse Canonical k) : V :=
  evalTermsRing R env p.terms

private theorem evalSparseRing_eq {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    {p q : Sparse Canonical k} (h : p = q) :
    R.eqv (evalSparseRing R env p) (evalSparseRing R env q) := by
  rw [h]; exact R.equivalence.eqv_refl _

private theorem ringEval_ofGaussian_sub {V : Type*} (R : RingEval V) (a b : Canonical) :
    R.eqv (R.ofGaussian (a - b)) (R.sub (R.ofGaussian a) (R.ofGaussian b)) := by
  rw [sub_eq_add_neg]
  exact R.equivalence.eqv_trans (R.embedding.ofGaussian_add a (-b))
    (R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _) (R.embedding.ofGaussian_neg b))
      (R.equivalence.eqv_symm (R.arithmetic.sub_eq_add_neg _ _)))

private theorem sparse_const_neg {k : Nat} (a : Canonical) :
    (Sparse.constant (-a) : Sparse Canonical k) = -Sparse.constant a := by
  have h0 : Sparse.constant (arity := k) a + Sparse.constant (-a) = 0 := by
    rw [← Sparse.constant_add, add_neg_cancel, Sparse.constant_zero]
  have h1 : Sparse.constant (arity := k) (-a) =
      (Sparse.constant a + Sparse.constant (-a)) - Sparse.constant a := by ring1
  rw [h1, h0]; ring1

private theorem sparse_const_natCast {k : Nat} :
    (n : Nat) → (Sparse.constant (n : Canonical) : Sparse Canonical k) = (n : Sparse Canonical k)
  | 0 => by
      change Sparse.constant (0 : Canonical) = 0
      exact Sparse.constant_zero
  | n + 1 => by
      rw [Purelib.Algebra.NatCast.add n 1, Purelib.Algebra.NatCast.add n 1,
        Sparse.constant_add, sparse_const_natCast n]
      have h1C : ((1 : Nat) : Canonical) = 1 := by decide +kernel
      have h1S : ((1 : Nat) : Sparse Canonical k) = 1 := Nat.cast_one
      rw [h1C, h1S, Sparse.constant_one]

private theorem sparse_const_ofNat {k : Nat} (n : Nat) [n.AtLeastTwo] :
    (Sparse.constant (OfNat.ofNat n : Canonical) : Sparse Canonical k) = OfNat.ofNat n :=
  sparse_const_natCast n

private theorem basePoly_eval_zero {n : Nat} (a : Fin n → Canonical) :
    (0 : BasePoly n).eval a = 0 := Sparse.eval_zero a

private theorem basePoly_eval_add {n : Nat} (a : Fin n → Canonical) (p q : BasePoly n) :
    (p + q).eval a = p.eval a + q.eval a := Sparse.eval_add a p q

private theorem basePoly_eval_sub {n : Nat} (a : Fin n → Canonical) (p q : BasePoly n) :
    (p - q).eval a = p.eval a - q.eval a := Sparse.eval_sub a p q

private theorem basePoly_eval_neg {n : Nat} (a : Fin n → Canonical) (p : BasePoly n) :
    (-p).eval a = -(p.eval a) := Sparse.eval_neg a p

private theorem evalSparseRing_ofTerms {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (ts : List (Term Canonical k)) :
    R.eqv (evalSparseRing R env (Sparse.ofTerms ts)) (evalTermsRing R env ts) :=
  R.equivalence.eqv_trans (evalTermsRing_accumulate R env ts []) (R.add_zero _)

private theorem evalSparseRing_constant {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (c : Canonical) : R.eqv (evalSparseRing R env (Sparse.constant c)) (R.ofGaussian c) :=
  R.equivalence.eqv_trans (evalSparseRing_ofTerms R env [⟨Monomial.zero k, c⟩])
    (R.equivalence.eqv_trans (R.add_zero _)
      (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (evalMonomialRing_zero R k env))
        (R.mul_one _)))

private theorem evalSparseRing_atom {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (i : Fin k) : R.eqv (evalSparseRing R env (Sparse.atom i)) (env i) :=
  R.equivalence.eqv_trans (evalSparseRing_ofTerms R env [⟨Monomial.atom k i, 1⟩])
    (R.equivalence.eqv_trans (R.add_zero _)
      (R.equivalence.eqv_trans (R.arithmetic.one_mul _) (evalMonomialRing_atom R i env)))

private theorem evalSparseRing_add {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (p q : Sparse Canonical k) :
    R.eqv (evalSparseRing R env (p + q)) (R.add (evalSparseRing R env p) (evalSparseRing R env q)) := by
  change R.eqv (evalTermsRing R env (Terms.merge p.terms q.terms)) _
  rw [Terms.merge_eq_accumulate p.canonical q.canonical]
  exact evalTermsRing_accumulate R env p.terms q.terms

private theorem evalSparseRing_neg {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (p : Sparse Canonical k) :
    R.eqv (evalSparseRing R env (-p)) (R.neg (evalSparseRing R env p)) :=
  R.equivalence.eqv_trans (evalSparseRing_ofTerms R env _) (evalTermsRing_negated R env p.terms)

private theorem evalSparseRing_sub {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (p q : Sparse Canonical k) :
    R.eqv (evalSparseRing R env (p - q)) (R.sub (evalSparseRing R env p) (evalSparseRing R env q)) :=
  R.equivalence.eqv_trans (evalSparseRing_add R env p (-q))
    (R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _) (evalSparseRing_neg R env q))
      (R.equivalence.eqv_symm (R.arithmetic.sub_eq_add_neg _ _)))

private theorem evalSparseRing_mul {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (p q : Sparse Canonical k) :
    R.eqv (evalSparseRing R env (p * q)) (R.mul (evalSparseRing R env p) (evalSparseRing R env q)) := by
  change R.eqv (evalTermsRing R env (Terms.multiplyBalanced p.terms q.terms)) _
  have bal : R.eqv (evalTermsRing R env (Terms.multiplyBalanced p.terms q.terms))
      (evalTermsRing R env (Terms.multiply p.terms q.terms [])) :=
    Terms.multiplyBalanced_hom R.eqv (R.ofGaussian 0) R.add R.equivalence.eqv_refl R.equivalence.eqv_symm
      R.equivalence.eqv_trans R.equivalence.add_congr R.add_zero R.arithmetic.add_assoc R.arithmetic.add_comm
      (evalTermsRing R env) (R.equivalence.eqv_refl _) (evalTermsRing_accumulate R env)
      (fun t rs => R.mul (evalTermRing R env t) (evalTermsRing R env rs))
      (evalTermsRing_multiplyTerm R env) p.terms q.terms q.canonical
  exact R.equivalence.eqv_trans bal
    (R.equivalence.eqv_trans (evalTermsRing_multiply R env p.terms q.terms []) (R.add_zero _))

private theorem evalSparseRing_pow {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    (p : Sparse Canonical k) : (m : Nat) →
    R.eqv (evalSparseRing R env (p ^ m)) (R.pow (evalSparseRing R env p) m)
  | 0 => R.equivalence.eqv_trans (evalSparseRing_constant R env 1) (R.equivalence.eqv_symm (R.arithmetic.pow_zero _))
  | m + 1 => by
      rw [_root_.pow_succ]
      exact R.equivalence.eqv_trans (evalSparseRing_mul R env (p ^ m) p)
        (R.equivalence.eqv_trans (R.equivalence.mul_congr (evalSparseRing_pow R env p m) (R.equivalence.eqv_refl _))
          (R.equivalence.eqv_symm (R.arithmetic.pow_succ _ m)))

private theorem evalSparseRing_ofGaussian {V : Type*} (R : RingEval V) {k : Nat}
    (a : Fin k → Canonical) (p : Sparse Canonical k) :
    R.eqv (evalSparseRing R (fun i => R.ofGaussian (a i)) p) (R.ofGaussian (p.eval a)) := by
  have hMon : ∀ {m : Nat} (mon : Monomial m) (b : Fin m → Canonical),
      R.eqv (evalMonomialRing R mon (fun i => R.ofGaussian (b i))) (R.ofGaussian (mon.eval b)) := by
    intro m mon
    induction mon with
    | nil => intro _; exact R.equivalence.eqv_refl _
    | cons e tail ih =>
        intro b
        change R.eqv (R.mul (R.pow (R.ofGaussian (b 0)) e) _) (R.ofGaussian (b 0 ^ e * tail.eval _))
        exact R.equivalence.eqv_trans
          (R.equivalence.mul_congr (R.equivalence.eqv_symm (R.ofGaussian_pow (b 0) e)) (ih (fun i => b i.succ)))
          (R.equivalence.eqv_symm (R.embedding.ofGaussian_mul _ _))
  unfold evalSparseRing Sparse.eval
  induction p.terms with
  | nil => exact R.equivalence.eqv_refl _
  | cons hd tl ih =>
      change R.eqv (R.add (R.mul (R.ofGaussian hd.coefficient) (evalMonomialRing R hd.monomial _)) _)
        (R.ofGaussian (hd.coefficient * hd.monomial.eval a + Terms.eval a tl))
      exact R.equivalence.eqv_trans
        (R.equivalence.add_congr
          (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (hMon hd.monomial a))
            (R.equivalence.eqv_symm (R.embedding.ofGaussian_mul _ _)))
          ih)
        (R.equivalence.eqv_symm (R.embedding.ofGaussian_add _ _))

private theorem esr_add {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    {p q : Sparse Canonical k} {vp vq : V}
    (hp : R.eqv (evalSparseRing R env p) vp) (hq : R.eqv (evalSparseRing R env q) vq) :
    R.eqv (evalSparseRing R env (p + q)) (R.add vp vq) :=
  R.equivalence.eqv_trans (evalSparseRing_add R env p q) (R.equivalence.add_congr hp hq)

private theorem esr_sub {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    {p q : Sparse Canonical k} {vp vq : V}
    (hp : R.eqv (evalSparseRing R env p) vp) (hq : R.eqv (evalSparseRing R env q) vq) :
    R.eqv (evalSparseRing R env (p - q)) (R.sub vp vq) :=
  R.equivalence.eqv_trans (evalSparseRing_sub R env p q) (R.equivalence.sub_congr hp hq)

private theorem esr_neg {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    {p : Sparse Canonical k} {vp : V}
    (hp : R.eqv (evalSparseRing R env p) vp) :
    R.eqv (evalSparseRing R env (-p)) (R.neg vp) :=
  R.equivalence.eqv_trans (evalSparseRing_neg R env p) (R.equivalence.neg_congr hp)

private theorem esr_mul {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    {p q : Sparse Canonical k} {vp vq : V}
    (hp : R.eqv (evalSparseRing R env p) vp) (hq : R.eqv (evalSparseRing R env q) vq) :
    R.eqv (evalSparseRing R env (p * q)) (R.mul vp vq) :=
  R.equivalence.eqv_trans (evalSparseRing_mul R env p q) (R.equivalence.mul_congr hp hq)

private theorem esr_pow {V : Type*} (R : RingEval V) {k : Nat} (env : Fin k → V)
    {p : Sparse Canonical k} {vp : V}
    (hp : R.eqv (evalSparseRing R env p) vp) (m : Nat) :
    R.eqv (evalSparseRing R env (p ^ m)) (R.pow vp m) :=
  R.equivalence.eqv_trans (evalSparseRing_pow R env p m) (R.pow_congr hp m)

attribute [local irreducible] evalSparseRing Sparse.add Sparse.sub Sparse.neg Sparse.mul Sparse.pow
  Sparse.ofTerms Sparse.constant Sparse.atom

/-! ## Section 2: Compiling `PureRadicalTower` to `RadicalFormula` with universal branch soundness -/

/-- Lift a `RatExpr` into a larger variable arity `a ≤ b` preserving variable indices. -/
@[expose] def RatExpr.liftArity {a b : Nat} (h : a ≤ b) : RatExpr a → RatExpr b
  | .const c => .const c
  | .var i => .var ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
  | .add l r => .add (RatExpr.liftArity h l) (RatExpr.liftArity h r)
  | .neg e => .neg (RatExpr.liftArity h e)
  | .sub l r => .sub (RatExpr.liftArity h l) (RatExpr.liftArity h r)
  | .mul l r => .mul (RatExpr.liftArity h l) (RatExpr.liftArity h r)
  | .div n d => .div (RatExpr.liftArity h n) (RatExpr.liftArity h d)

/-- Natural-number power of a `RatExpr`. -/
@[expose] def RatExpr.pow {arity : Nat} (e : RatExpr arity) : Nat → RatExpr arity
  | 0 => .const 1
  | k + 1 => .mul (RatExpr.pow e k) e

/-- Finite sum of `RatExpr` terms indexed by `Fin m`. -/
@[expose] def RatExpr.sumFin {arity : Nat} : {m : Nat} → (Fin m → RatExpr arity) → RatExpr arity
  | 0, _ => .const 0
  | _ + 1, f => .add (f 0) (RatExpr.sumFin fun i => f i.succ)

/-- Substitute `RatExpr` subexpressions for every variable of a `RatExpr`. -/
@[expose] def RatExpr.subst {a b : Nat} (f : Fin a → RatExpr b) : RatExpr a → RatExpr b
  | .const c => .const c
  | .var i => f i
  | .add l r => .add (RatExpr.subst f l) (RatExpr.subst f r)
  | .neg e => .neg (RatExpr.subst f e)
  | .sub l r => .sub (RatExpr.subst f l) (RatExpr.subst f r)
  | .mul l r => .mul (RatExpr.subst f l) (RatExpr.subst f r)
  | .div n d => .div (RatExpr.subst f n) (RatExpr.subst f d)

theorem RatExpr.evalIn_liftArity {V : Type*} (R : RingEval V) {a b : Nat} (h : a ≤ b)
    (envA : Fin a → V) (envB : Fin b → V)
    (hAgree : ∀ i : Fin a, R.eqv (envA i) (envB ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩))
    {e : RatExpr a} {v : V} (he : e.EvalIn R.toEvalStructure envA v) :
    (RatExpr.liftArity h e).EvalIn R.toEvalStructure envB v := by
  induction he with
  | const c v hc => exact .const c v hc
  | var i v hi => exact .var ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ v (R.equivalence.eqv_trans hi (hAgree i))
  | add _ _ hAdd ihL ihR => exact .add ihL ihR hAdd
  | neg _ hNeg ih => exact .neg ih hNeg
  | sub _ _ hSub ihL ihR => exact .sub ihL ihR hSub
  | mul _ _ hMul ihL ihR => exact .mul ihL ihR hMul
  | div _ _ hNz hDiv ihN ihD => exact .div ihN ihD hNz hDiv

theorem RatExpr.evalIn_pow {V : Type*} (R : RingEval V) {arity : Nat} (env : Fin arity → V)
    {e : RatExpr arity} {v : V} (he : e.EvalIn R.toEvalStructure env v) :
    (k : Nat) → (RatExpr.pow e k).EvalIn R.toEvalStructure env (R.pow v k)
  | 0 => .const 1 (R.pow v 0) (R.arithmetic.pow_zero v)
  | k + 1 => .mul (RatExpr.evalIn_pow R env he k) he (R.arithmetic.pow_succ v k)

theorem RatExpr.evalIn_sumFin {V : Type*} (R : RingEval V) {arity : Nat} (env : Fin arity → V) :
    {m : Nat} → {f : Fin m → RatExpr arity} → {vals : Fin m → V} →
    (∀ i, (f i).EvalIn R.toEvalStructure env (vals i)) →
    (RatExpr.sumFin f).EvalIn R.toEvalStructure env (R.sumFin vals)
  | 0, _, _, _ => .const 0 (R.ofGaussian 0) (R.equivalence.eqv_refl _)
  | _ + 1, f, vals, hf =>
      .add (hf 0) (RatExpr.evalIn_sumFin R env (f := fun i => f i.succ) (vals := fun i => vals i.succ)
        (fun i => hf i.succ)) (R.equivalence.eqv_refl _)

theorem RatExpr.evalIn_subst {V : Type*} (R : RingEval V) {a b : Nat}
    (subExpr : Fin a → RatExpr b) (envA : Fin a → V) (envB : Fin b → V)
    (hSub : ∀ i : Fin a, (subExpr i).EvalIn R.toEvalStructure envB (envA i))
    {e : RatExpr a} {v : V} (he : e.EvalIn R.toEvalStructure envA v) :
    (RatExpr.subst subExpr e).EvalIn R.toEvalStructure envB v := by
  induction he with
  | const c v hc => exact .const c v hc
  | var i v hi => exact evalIn_congr R (fun _ => R.equivalence.eqv_refl _) (R.equivalence.eqv_symm hi) (hSub i)
  | add _ _ hAdd ihL ihR => exact .add ihL ihR hAdd
  | neg _ hNeg ih => exact .neg ih hNeg
  | sub _ _ hSubE ihL ihR => exact .sub ihL ihR hSubE
  | mul _ _ hMul ihL ihR => exact .mul ihL ihR hMul
  | div _ _ hNz hDiv ihN ihD => exact .div ihN ihD hNz hDiv

/-- Compile an element of a purely rational `PureRadicalTower` algebra into a
denominator-free `RatExpr (0 + h)` in the `h` tower radicals. -/
def PureRadicalTower.toRatExpr :
    {h rank : Nat} → {A : FinAlgebra Rational rank} →
    PureRadicalTower Rational h rank A → AlgElem A → RatExpr (0 + h)
  | 0, 1, _, .nil, e => .const (ratToGaussian (e.val ⟨0, Nat.zero_lt_one⟩))
  | j + 1, _, _, .snoc base deg _ _, e =>
      RatExpr.sumFin fun k : Fin deg =>
        .mul (RatExpr.liftArity (Nat.le_succ (0 + j)) (PureRadicalTower.toRatExpr base (radicalSlot e k)))
          (RatExpr.pow (RatExpr.var ⟨0 + j, Nat.lt_succ_self (0 + j)⟩) k.val)

/-- Compile a purely rational `PureRadicalTower` into a denominator-free `RadicalTower 0 h`. -/
def PureRadicalTower.toRadicalTower :
    {h rank : Nat} → {A : FinAlgebra Rational rank} →
    PureRadicalTower Rational h rank A → RadicalTower 0 h
  | 0, 1, _, .nil => .nil
  | _ + 1, _, _, .snoc base deg hDeg rad =>
      .snoc (PureRadicalTower.toRadicalTower base) ⟨deg, hDeg, PureRadicalTower.toRatExpr base rad⟩

/-- Compile a `PureRadicalTower` and element `e : AlgElem A` into a denominator-free
`RadicalFormula 0 h`. -/
@[expose] def PureRadicalTower.toRadicalFormula {h rank : Nat} {A : FinAlgebra Rational rank}
    (T : PureRadicalTower Rational h rank A) (e : AlgElem A) : RadicalFormula 0 h :=
  ⟨PureRadicalTower.toRadicalTower T, PureRadicalTower.toRatExpr T e⟩

/-- Evaluate an element of a `PureRadicalTower` algebra inside any `RingEval V`
at any radical tuple `u : Fin h → V`. -/
def PureRadicalTower.evalAlgElem {V : Type*} (R : RingEval V) :
    {h rank : Nat} → {A : FinAlgebra Rational rank} →
    PureRadicalTower Rational h rank A → (Fin h → V) → AlgElem A → V
  | 0, 1, _, .nil, _, e => R.ofGaussian (ratToGaussian (e.val ⟨0, Nat.zero_lt_one⟩))
  | j + 1, _, _, .snoc base deg _ _, u, e =>
      R.sumFin fun k : Fin deg =>
        R.mul (PureRadicalTower.evalAlgElem R base (fun i => u i.castSucc) (radicalSlot e k))
          (R.pow (u ⟨j, Nat.lt_succ_self j⟩) k.val)

/-- The compiled `RatExpr` always evaluates (with zero divisions) to `PureRadicalTower.evalAlgElem R T u e`. -/
theorem PureRadicalTower.toRatExpr_evalIn {V : Type*} (R : RingEval V) :
    {h rank : Nat} → {A : FinAlgebra Rational rank} →
    (T : PureRadicalTower Rational h rank A) → (u : Fin h → V) → (e : AlgElem A) →
    (PureRadicalTower.toRatExpr T e).EvalIn R.toEvalStructure (combineEnv Fin.elim0 u)
      (PureRadicalTower.evalAlgElem R T u e)
  | 0, 1, _, .nil, _, e => .const _ _ (R.equivalence.eqv_refl _)
  | j + 1, _, _, .snoc base deg _ _, u, e => by
      unfold PureRadicalTower.toRatExpr PureRadicalTower.evalAlgElem
      apply RatExpr.evalIn_sumFin R (combineEnv Fin.elim0 u)
      intro k
      have hLift : (RatExpr.liftArity (Nat.le_succ (0 + j))
            (PureRadicalTower.toRatExpr base (radicalSlot e k))).EvalIn
          R.toEvalStructure (combineEnv Fin.elim0 u)
          (PureRadicalTower.evalAlgElem R base (fun i => u i.castSucc) (radicalSlot e k)) := by
        apply RatExpr.evalIn_liftArity R (Nat.le_succ (0 + j))
          (combineEnv Fin.elim0 (fun i => u i.castSucc)) (combineEnv Fin.elim0 u)
        · intro i
          have hLtJ : i.val < j := by omega0
          have hLtJ1 : i.val < j + 1 := Nat.lt_succ_of_lt hLtJ
          have hEqL : combineEnv Fin.elim0 (fun m => u m.castSucc) i = u (⟨i.val, hLtJ⟩ : Fin j).castSucc := by
            have hIdx : i = ⟨0 + i.val, Nat.add_lt_add_left hLtJ 0⟩ := Fin.ext (by dsimp only; omega0)
            have hR := combineEnv_right (V := V) Fin.elim0 (fun m => u m.castSucc) ⟨i.val, hLtJ⟩
            rwa [← hIdx] at hR
          have hEqR : combineEnv Fin.elim0 u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ (0 + j))⟩ =
              u ⟨i.val, hLtJ1⟩ := by
            have hIdx : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ (0 + j))⟩ : Fin (0 + (j + 1))) =
                ⟨0 + i.val, Nat.add_lt_add_left hLtJ1 0⟩ := Fin.ext (by dsimp only; omega0)
            have hR := combineEnv_right (V := V) Fin.elim0 u ⟨i.val, hLtJ1⟩
            rwa [← hIdx] at hR
          rw [hEqL, hEqR]
          exact R.equivalence.eqv_refl _
        · exact PureRadicalTower.toRatExpr_evalIn R base (fun i => u i.castSucc) (radicalSlot e k)
      have hVar : (RatExpr.var ⟨0 + j, Nat.lt_succ_self (0 + j)⟩ : RatExpr (0 + (j + 1))).EvalIn
          R.toEvalStructure (combineEnv Fin.elim0 u) (u ⟨j, Nat.lt_succ_self j⟩) := by
        refine .var ⟨0 + j, Nat.lt_succ_self (0 + j)⟩ _ ?_
        have hR := combineEnv_right (V := V) Fin.elim0 u ⟨j, Nat.lt_succ_self j⟩
        rw [hR]
        exact R.equivalence.eqv_refl _
      exact .mul hLift (RatExpr.evalIn_pow R _ hVar k.val) (R.equivalence.eqv_refl _)

private theorem ringEval_sumFin_of_algSumFin {V : Type*} (R : RingEval V)
    {d : Nat} {B : FinAlgebra Rational d} (φ : AlgElem B → V)
    (hZero : R.eqv (φ 0) (R.ofGaussian 0))
    (hAdd : ∀ x y, R.eqv (φ (x + y)) (R.add (φ x) (φ y))) :
    {N : Nat} → (f : Fin N → AlgElem B) →
    R.eqv (φ (Purelib.Algebra.FiniteSum.Fin.sumFin f)) (R.sumFin fun i => φ (f i))
  | 0, _ => hZero
  | _ + 1, f => by
      rw [Purelib.Algebra.FiniteSum.Fin.sumFin_succ]
      exact R.equivalence.eqv_trans (hAdd (f 0) _)
        (R.equivalence.add_congr (R.equivalence.eqv_refl _) (ringEval_sumFin_of_algSumFin R φ hZero hAdd fun i =>
          f i.succ))

/-- `PureRadicalTower.evalAlgElem` respects `0`. -/
theorem PureRadicalTower.evalAlgElem_zero {V : Type*} (R : RingEval V) :
    {h rank : Nat} → {A : FinAlgebra Rational rank} →
    (T : PureRadicalTower Rational h rank A) → (u : Fin h → V) →
    R.eqv (PureRadicalTower.evalAlgElem R T u 0) (R.ofGaussian 0)
  | 0, 1, _, .nil, _ => R.equivalence.eqv_refl _
  | j + 1, _, _, .snoc (A := B) base deg hDeg rad, u => by
      have hp1 : 1 ≤ deg := Nat.le_trans (Nat.le_succ 1) hDeg
      unfold PureRadicalTower.evalAlgElem
      have hTerm : ∀ k : Fin deg,
          R.eqv (R.mul (PureRadicalTower.evalAlgElem R base (fun i => u i.castSucc)
              (radicalSlot (0 : AlgElem (radicalStepAlg B deg hp1 rad)) k))
            (R.pow (u ⟨j, Nat.lt_succ_self j⟩) k.val)) (R.ofGaussian 0) := fun k => by
        have hSl : radicalSlot (0 : AlgElem (radicalStepAlg B deg hp1 rad)) k = 0 := by
          apply AlgElem.ext; intro i
          change rowSlice (0 : AlgElem (radicalStepAlg B deg hp1 rad)).val k i = (0 : AlgElem B).val i
          rw [rowSlice_apply, AlgElem.zero_val, AlgElem.zero_val, vecZero_apply, vecZero_apply]
        rw [hSl]
        exact R.equivalence.eqv_trans (R.equivalence.mul_congr (evalAlgElem_zero R base (fun i => u i.castSucc))
          (R.equivalence.eqv_refl _))
          (R.zero_mul _)
      exact R.equivalence.eqv_trans (R.sumFin_congr hTerm) (R.sumFin_zero deg)

/-- `PureRadicalTower.evalAlgElem` respects `1`. -/
theorem PureRadicalTower.evalAlgElem_one {V : Type*} (R : RingEval V) :
    {h rank : Nat} → {A : FinAlgebra Rational rank} →
    (T : PureRadicalTower Rational h rank A) → (u : Fin h → V) →
    R.eqv (PureRadicalTower.evalAlgElem R T u 1) (R.ofGaussian 1)
  | 0, 1, _, .nil, _ => by
      unfold PureRadicalTower.evalAlgElem
      have h1 : (1 : AlgElem (baseAlg Rational)).val ⟨0, Nat.zero_lt_one⟩ = 1 :=
        PureRadicalTower.one_zero_eq_one .nil
      rw [h1]; exact R.equivalence.eqv_refl _
  | j + 1, _, _, .snoc (A := B) base deg hDeg rad, u => by
      have hp1 : 1 ≤ deg := Nat.le_trans (Nat.le_succ 1) hDeg
      unfold PureRadicalTower.evalAlgElem
      have hTerm : ∀ k : Fin deg,
          R.eqv (R.mul (PureRadicalTower.evalAlgElem R base (fun i => u i.castSucc) (radicalSlot 1 k))
            (R.pow (u ⟨j, Nat.lt_succ_self j⟩) k.val))
            (if k = ⟨0, hp1⟩ then R.ofGaussian 1 else R.ofGaussian 0) := fun k => by
        have hSl : radicalSlot (1 : AlgElem (radicalStepAlg B deg hp1 rad)) k =
            if k.val = 0 then 1 else 0 := by
          apply AlgElem.ext_val
          unfold radicalSlot
          change rowSlice (radicalStepAlg B deg hp1 rad).one k = _
          rw [radicalStepAlg_one, rowSlice_unflattenVec]
          by_cases hk : k.val = 0
          · rw [ite_eq_left hk, ite_eq_left hk]; rfl
          · rw [ite_eq_right hk, ite_eq_right hk]; rfl
        rw [hSl]
        by_cases hk : k = ⟨0, hp1⟩
        · subst hk
          rw [ite_eq_left rfl, ite_eq_left rfl]
          exact R.equivalence.eqv_trans
            (R.equivalence.mul_congr (evalAlgElem_one R base (fun i => u i.castSucc)) (R.arithmetic.pow_zero _))
            (R.arithmetic.one_mul _)
        · have hk0 : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
          rw [ite_eq_right hk0, ite_eq_right hk]
          exact R.equivalence.eqv_trans
            (R.equivalence.mul_congr (evalAlgElem_zero R base (fun i => u i.castSucc)) (R.equivalence.eqv_refl _))
            (R.zero_mul _)
      exact R.equivalence.eqv_trans (R.sumFin_congr hTerm) (R.sumFin_single ⟨0, hp1⟩ (R.ofGaussian 1))

/-- `PureRadicalTower.evalAlgElem` respects addition. -/
theorem PureRadicalTower.evalAlgElem_add {V : Type*} (R : RingEval V) :
    {h rank : Nat} → {A : FinAlgebra Rational rank} →
    (T : PureRadicalTower Rational h rank A) → (u : Fin h → V) → (x y : AlgElem A) →
    R.eqv (PureRadicalTower.evalAlgElem R T u (x + y))
      (R.add (PureRadicalTower.evalAlgElem R T u x) (PureRadicalTower.evalAlgElem R T u y))
  | 0, 1, _, .nil, _, x, y => by
      unfold PureRadicalTower.evalAlgElem
      have hAdd : (x + y).val ⟨0, Nat.zero_lt_one⟩ = x.val ⟨0, Nat.zero_lt_one⟩ + y.val ⟨0, Nat.zero_lt_one⟩ :=
        vecAdd_apply x.val y.val ⟨0, Nat.zero_lt_one⟩
      rw [hAdd, ratToGaussian_add]
      exact R.embedding.ofGaussian_add _ _
  | j + 1, _, _, .snoc (A := B) base deg hDeg rad, u, x, y => by
      unfold PureRadicalTower.evalAlgElem
      have hTerm : ∀ k : Fin deg,
          R.eqv (R.mul (PureRadicalTower.evalAlgElem R base (fun i => u i.castSucc) (radicalSlot (x + y) k))
            (R.pow (u ⟨j, Nat.lt_succ_self j⟩) k.val))
            (R.add
              (R.mul (PureRadicalTower.evalAlgElem R base (fun i => u i.castSucc) (radicalSlot x k))
                (R.pow (u ⟨j, Nat.lt_succ_self j⟩) k.val))
              (R.mul (PureRadicalTower.evalAlgElem R base (fun i => u i.castSucc) (radicalSlot y k))
                (R.pow (u ⟨j, Nat.lt_succ_self j⟩) k.val))) := fun k => by
        have hSl : radicalSlot (x + y) k = radicalSlot x k + radicalSlot y k := by
          apply AlgElem.ext; intro i
          unfold radicalSlot
          rw [rowSlice_apply, AlgElem.add_val, AlgElem.add_val, vecAdd_apply, vecAdd_apply,
            rowSlice_apply, rowSlice_apply]
        rw [hSl]
        exact R.equivalence.eqv_trans
          (R.equivalence.mul_congr (evalAlgElem_add R base (fun i => u i.castSucc) _ _) (R.equivalence.eqv_refl _))
          (R.right_distrib _ _ _)
      exact R.equivalence.eqv_trans (R.sumFin_congr hTerm) (R.sumFin_add _ _)

/-- `PureRadicalTower.evalAlgElem` respects scalar multiplication `AlgElem.smul q x`. -/
theorem PureRadicalTower.evalAlgElem_smul {V : Type*} (R : RingEval V) :
    {h rank : Nat} → {A : FinAlgebra Rational rank} →
    (T : PureRadicalTower Rational h rank A) → (u : Fin h → V) → (q : Rational) → (x : AlgElem A) →
    R.eqv (PureRadicalTower.evalAlgElem R T u (AlgElem.smul q x))
      (R.mul (R.ofGaussian (ratToGaussian q)) (PureRadicalTower.evalAlgElem R T u x))
  | 0, 1, _, .nil, _, q, x => by
      unfold PureRadicalTower.evalAlgElem
      have hSm : (AlgElem.smul q x).val ⟨0, Nat.zero_lt_one⟩ = q * x.val ⟨0, Nat.zero_lt_one⟩ :=
        vecSmul_apply q x.val ⟨0, Nat.zero_lt_one⟩
      rw [hSm, ratToGaussian_mul]
      exact R.embedding.ofGaussian_mul _ _
  | j + 1, _, _, .snoc (A := B) base deg hDeg rad, u, q, x => by
      unfold PureRadicalTower.evalAlgElem
      have hTerm : ∀ k : Fin deg,
          R.eqv (R.mul (PureRadicalTower.evalAlgElem R base (fun i => u i.castSucc) (radicalSlot (AlgElem.smul q x) k))
            (R.pow (u ⟨j, Nat.lt_succ_self j⟩) k.val))
            (R.mul (R.ofGaussian (ratToGaussian q))
              (R.mul (PureRadicalTower.evalAlgElem R base (fun i => u i.castSucc) (radicalSlot x k))
                (R.pow (u ⟨j, Nat.lt_succ_self j⟩) k.val))) := fun k => by
        have hSl : radicalSlot (AlgElem.smul q x) k = AlgElem.smul q (radicalSlot x k) := by
          apply AlgElem.ext; intro i
          unfold radicalSlot
          rw [rowSlice_apply, AlgElem.smul_val, AlgElem.smul_val, vecSmul_apply, vecSmul_apply, rowSlice_apply]
        rw [hSl]
        exact R.equivalence.eqv_trans
          (R.equivalence.mul_congr (evalAlgElem_smul R base (fun i => u i.castSucc) q _) (R.equivalence.eqv_refl _))
          (R.arithmetic.mul_assoc _ _ _)
      exact R.equivalence.eqv_trans (R.sumFin_congr hTerm) (R.sumFin_mul_left _ _)

/-- `PureRadicalTower.evalAlgElem` respects `AlgElem.scalar q`. -/
theorem PureRadicalTower.evalAlgElem_scalar {V : Type*} (R : RingEval V)
    {h rank : Nat} {A : FinAlgebra Rational rank}
    (T : PureRadicalTower Rational h rank A) (u : Fin h → V) (q : Rational) :
    R.eqv (PureRadicalTower.evalAlgElem R T u (AlgElem.scalar q)) (R.ofGaussian (ratToGaussian q)) :=
  R.equivalence.eqv_trans (evalAlgElem_smul R T u q 1)
    (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (evalAlgElem_one R T u)) (R.mul_one _))

/-- `PureRadicalTower.evalAlgElem` respects multiplication on every valid radical branch. -/
theorem PureRadicalTower.evalAlgElem_mul {V : Type*} (R : RingEval V) :
    {h rank : Nat} → {A : FinAlgebra Rational rank} →
    (T : PureRadicalTower Rational h rank A) → (u : Fin h → V) →
    (PureRadicalTower.toRadicalTower T).ValidIn R.toEvalStructure Fin.elim0 u →
    (x y : AlgElem A) →
    R.eqv (PureRadicalTower.evalAlgElem R T u (x * y))
      (R.mul (PureRadicalTower.evalAlgElem R T u x) (PureRadicalTower.evalAlgElem R T u y))
  | 0, 1, _, .nil, _, _, x, y => by
      unfold PureRadicalTower.evalAlgElem
      have hMul : (x * y).val ⟨0, Nat.zero_lt_one⟩ =
          x.val ⟨0, Nat.zero_lt_one⟩ * y.val ⟨0, Nat.zero_lt_one⟩ := by
        change (baseAlg Rational).mul x.val y.val ⟨0, Nat.zero_lt_one⟩ = _
        unfold baseAlg; dsimp only; exact Purelib.Data.Vector.Basic.vectorOfFn_apply _ _
      rw [hMul, ratToGaussian_mul]
      exact R.embedding.ofGaussian_mul _ _
  | j + 1, _, _, .snoc (A := B) base deg hDeg rad, u, hValid, x, y => by
      have hp1 : 1 ≤ deg := Nat.le_trans (Nat.le_succ 1) hDeg
      let uInit : Fin j → V := fun i => u i.castSucc
      let uj : V := u ⟨j, Nat.lt_succ_self j⟩
      let φ : AlgElem B → V := PureRadicalTower.evalAlgElem R base uInit
      obtain ⟨hValidBase, rVal, hrEval, hPowEq⟩ := hValid
      have hrMatch : R.eqv rVal (φ rad) :=
        evalIn_unique R _ hrEval (PureRadicalTower.toRatExpr_evalIn R base uInit rad)
      have hUjPow : R.eqv (R.pow uj deg) (φ rad) := R.equivalence.eqv_trans hPowEq hrMatch
      have hφZero : R.eqv (φ 0) (R.ofGaussian 0) := evalAlgElem_zero R base uInit
      have hφAdd : ∀ a b, R.eqv (φ (a + b)) (R.add (φ a) (φ b)) := evalAlgElem_add R base uInit
      have hφMul : ∀ a b, R.eqv (φ (a * b)) (R.mul (φ a) (φ b)) :=
        evalAlgElem_mul R base uInit hValidBase
      -- Termwise expansion matching `radicalStepLift`
      let cell (m a b : Fin deg) : V :=
        if a.val + b.val = m.val then
          R.mul (R.mul (φ (radicalSlot x a)) (φ (radicalSlot y b))) (R.pow uj m.val)
        else if a.val + b.val = m.val + deg then
          R.mul (R.mul (φ rad) (R.mul (φ (radicalSlot x a)) (φ (radicalSlot y b)))) (R.pow uj m.val)
        else R.ofGaussian 0
      have hStep1 : ∀ m : Fin deg,
          R.eqv (R.mul (φ (radicalSlot (x * y) m)) (R.pow uj m.val))
            (R.sumFin fun a : Fin deg => R.sumFin fun b : Fin deg => cell m a b) := fun m => by
        have hSl : radicalSlot (x * y) m = radicalSlotMul B deg rad x.val y.val m := by
          apply AlgElem.ext_val; unfold radicalSlot
          change rowSlice ((radicalStepAlg B deg hp1 rad).mul x.val y.val) m = _
          rw [radicalStepAlg_mul, rowSlice_unflattenVec]
        rw [hSl]; unfold radicalSlotMul
        refine R.equivalence.eqv_trans (R.equivalence.mul_congr (ringEval_sumFin_of_algSumFin R φ hφZero hφAdd _)
          (R.equivalence.eqv_refl _)) ?_
        refine R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.sumFin_mul_right (R.pow uj m.val) _)) ?_
        apply R.sumFin_congr; intro a
        refine R.equivalence.eqv_trans (R.equivalence.mul_congr (ringEval_sumFin_of_algSumFin R φ hφZero hφAdd _)
          (R.equivalence.eqv_refl _)) ?_
        refine R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.sumFin_mul_right (R.pow uj m.val) _)) ?_
        apply R.sumFin_congr; intro b
        dsimp only [cell]
        by_cases h1 : a.val + b.val = m.val
        · rw [ite_eq_left h1, ite_eq_left h1]
          exact R.equivalence.mul_congr (hφMul (radicalSlot x a) (radicalSlot y b)) (R.equivalence.eqv_refl _)
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : a.val + b.val = m.val + deg
          · rw [ite_eq_left h2, ite_eq_left h2]
            exact R.equivalence.mul_congr
              (R.equivalence.eqv_trans (hφMul rad _) (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (hφMul
                (radicalSlot x a) (radicalSlot y b))))
              (R.equivalence.eqv_refl _)
          · rw [ite_eq_right h2, ite_eq_right h2]
            exact R.equivalence.eqv_trans (R.equivalence.mul_congr hφZero (R.equivalence.eqv_refl _)) (R.zero_mul _)
      have hLHS : R.eqv (PureRadicalTower.evalAlgElem R (.snoc base deg hDeg rad) u (x * y))
          (R.sumFin fun a : Fin deg => R.sumFin fun b : Fin deg =>
            R.sumFin fun m : Fin deg => cell m a b) := by
        unfold PureRadicalTower.evalAlgElem
        refine R.equivalence.eqv_trans (R.sumFin_congr hStep1) ?_
        refine R.equivalence.eqv_trans (R.sumFin_swap _) ?_
        apply R.sumFin_congr; intro a
        exact R.sumFin_swap (fun m b => cell m a b)
      have hCellSum : ∀ a b : Fin deg,
          R.eqv (R.sumFin fun m : Fin deg => cell m a b)
            (R.mul (R.mul (φ (radicalSlot x a)) (R.pow uj a.val))
              (R.mul (φ (radicalSlot y b)) (R.pow uj b.val))) := fun a b => by
        by_cases hLt : a.val + b.val < deg
        · let m0 : Fin deg := ⟨a.val + b.val, hLt⟩
          have hAt : ∀ m : Fin deg, R.eqv (cell m a b)
              (if m = m0 then R.mul (R.mul (φ (radicalSlot x a)) (R.pow uj a.val))
                (R.mul (φ (radicalSlot y b)) (R.pow uj b.val)) else R.ofGaussian 0) := fun m => by
            dsimp only [cell]
            by_cases hm : m = m0
            · subst hm
              rw [ite_eq_left rfl, ite_eq_left rfl]
              exact R.equivalence.eqv_trans
                (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (R.pow_add uj a.val b.val))
                (ringEval_mul_mul_comm R _ _ _ _)
            · have hNe1 : a.val + b.val ≠ m.val := fun e => hm (Fin.ext e.symm)
              have hNe2 : a.val + b.val ≠ m.val + deg := by omega0
              rw [ite_eq_right hNe1, ite_eq_right hNe2, ite_eq_right hm]
              exact R.equivalence.eqv_refl _
          exact R.equivalence.eqv_trans (R.sumFin_congr hAt) (R.sumFin_single m0 _)
        · let m0 : Fin deg := ⟨a.val + b.val - deg, by omega0⟩
          have hAt : ∀ m : Fin deg, R.eqv (cell m a b)
              (if m = m0 then R.mul (R.mul (φ (radicalSlot x a)) (R.pow uj a.val))
                (R.mul (φ (radicalSlot y b)) (R.pow uj b.val)) else R.ofGaussian 0) := fun m => by
            dsimp only [cell]
            by_cases hm : m = m0
            · subst hm
              have hNe1 : a.val + b.val ≠ a.val + b.val - deg := by omega0
              have hEq2 : a.val + b.val = (a.val + b.val - deg) + deg := by omega0
              rw [ite_eq_right hNe1, ite_eq_left hEq2, ite_eq_left rfl]
              have hPow : R.eqv (R.mul (R.pow uj deg) (R.pow uj (a.val + b.val - deg)))
                  (R.mul (R.pow uj a.val) (R.pow uj b.val)) := by
                have hAdd : deg + (a.val + b.val - deg) = a.val + b.val := by omega0
                exact R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.pow_add uj deg (a.val + b.val - deg)))
                  (by rw [hAdd]; exact R.pow_add uj a.val b.val)
              have s1 := R.equivalence.mul_congr
                (R.equivalence.mul_congr (R.equivalence.eqv_symm hUjPow) (R.equivalence.eqv_refl (R.mul (φ
                  (radicalSlot x a)) (φ (radicalSlot y b)))))
                (R.equivalence.eqv_refl (R.pow uj (a.val + b.val - deg)))
              have s2 : R.eqv (R.mul (R.mul (R.pow uj deg) (R.mul (φ (radicalSlot x a)) (φ (radicalSlot y b))))
                  (R.pow uj (a.val + b.val - deg)))
                  (R.mul (R.mul (φ (radicalSlot x a)) (φ (radicalSlot y b)))
                    (R.mul (R.pow uj deg) (R.pow uj (a.val + b.val - deg)))) :=
                R.equivalence.eqv_trans (R.equivalence.mul_congr (R.arithmetic.mul_comm _ _)
                  (R.equivalence.eqv_refl _)) (R.arithmetic.mul_assoc _ _ _)
              exact R.equivalence.eqv_trans s1
                (R.equivalence.eqv_trans s2 (R.equivalence.eqv_trans (R.equivalence.mul_congr
                  (R.equivalence.eqv_refl _) hPow)
                  (ringEval_mul_mul_comm R _ _ _ _)))
            · have hNe1 : a.val + b.val ≠ m.val := by omega0
              have hNe2 : a.val + b.val ≠ m.val + deg := fun e => hm (Fin.ext (by dsimp only [m0]; omega0))
              rw [ite_eq_right hNe1, ite_eq_right hNe2, ite_eq_right hm]
              exact R.equivalence.eqv_refl _
          exact R.equivalence.eqv_trans (R.sumFin_congr hAt) (R.sumFin_single m0 _)
      refine R.equivalence.eqv_trans hLHS ?_
      refine R.equivalence.eqv_trans (R.sumFin_congr fun a => R.sumFin_congr fun b => hCellSum a b) ?_
      refine R.equivalence.eqv_trans (R.sumFin_congr fun a => R.sumFin_mul_left _ _) ?_
      exact R.sumFin_mul_right _ _

/-- `PureRadicalTower.evalAlgElem` respects natural powers on every valid radical branch. -/
theorem PureRadicalTower.evalAlgElem_pow {V : Type*} (R : RingEval V)
    {h rank : Nat} {A : FinAlgebra Rational rank}
    (T : PureRadicalTower Rational h rank A) (u : Fin h → V)
    (hValid : (PureRadicalTower.toRadicalTower T).ValidIn R.toEvalStructure Fin.elim0 u) (x : AlgElem A) :
    (k : Nat) → R.eqv (PureRadicalTower.evalAlgElem R T u (x ^ k)) (R.pow (PureRadicalTower.evalAlgElem R T u x) k)
  | 0 => R.equivalence.eqv_trans (evalAlgElem_one R T u) (R.equivalence.eqv_symm (R.arithmetic.pow_zero _))
  | k + 1 => by
      rw [_root_.pow_succ]
      exact R.equivalence.eqv_trans (evalAlgElem_mul R T u hValid (x ^ k) x)
        (R.equivalence.eqv_trans (R.equivalence.mul_congr (evalAlgElem_pow R T u hValid x k) (R.equivalence.eqv_refl _))
          (R.equivalence.eqv_symm (R.arithmetic.pow_succ _ k)))

/-- Evaluate a descending rational polynomial coefficient list inside any `RingEval V` via Horner's rule. -/
@[expose] def evalPolyCoeffsRing {V : Type*} (R : RingEval V) (cs : List Rational) (v : V) : V :=
  cs.foldl (fun acc c => R.add (R.mul acc v) (R.ofGaussian (ratToGaussian c))) (R.ofGaussian 0)

/-- Evaluate a `DensePolynomial Rational` inside any `RingEval V`. -/
@[expose] def evalDensePolyRing {V : Type*} (R : RingEval V) (f : DensePolynomial Rational) (v : V) : V :=
  evalPolyCoeffsRing R f.coeffs v

theorem evalDensePolyRing_congr {V : Type*} (R : RingEval V) (f : DensePolynomial Rational)
    {v1 v2 : V} (hv : R.eqv v1 v2) :
    R.eqv (evalDensePolyRing R f v1) (evalDensePolyRing R f v2) := by
  have hFold : ∀ (cs : List Rational) (acc1 acc2 : V), R.eqv acc1 acc2 →
      R.eqv (cs.foldl (fun acc c => R.add (R.mul acc v1) (R.ofGaussian (ratToGaussian c))) acc1)
        (cs.foldl (fun acc c => R.add (R.mul acc v2) (R.ofGaussian (ratToGaussian c))) acc2) := by
    intro cs
    induction cs with
    | nil => intro _ _ hAcc; exact hAcc
    | cons c rest ih =>
        intro acc1 acc2 hAcc
        exact ih _ _ (R.equivalence.add_congr (R.equivalence.mul_congr hAcc hv) (R.equivalence.eqv_refl _))
  exact hFold f.coeffs (R.ofGaussian 0) (R.ofGaussian 0) (R.equivalence.eqv_refl _)

/-- `PureRadicalTower.evalAlgElem` intertwines `evalPolyAlg` with `evalDensePolyRing`. -/
theorem PureRadicalTower.evalAlgElem_evalPolyAlg {V : Type*} (R : RingEval V)
    {h rank : Nat} {A : FinAlgebra Rational rank}
    (T : PureRadicalTower Rational h rank A) (u : Fin h → V)
    (hValid : (PureRadicalTower.toRadicalTower T).ValidIn R.toEvalStructure Fin.elim0 u)
    (f : DensePolynomial Rational) (e : AlgElem A) :
    R.eqv (PureRadicalTower.evalAlgElem R T u (evalPolyAlg f e))
      (evalDensePolyRing R f (PureRadicalTower.evalAlgElem R T u e)) := by
  have hFold : ∀ (cs : List Rational) (accA : AlgElem A) (accV : V),
      R.eqv (PureRadicalTower.evalAlgElem R T u accA) accV →
      R.eqv (PureRadicalTower.evalAlgElem R T u (cs.foldl (fun acc c => acc * e + AlgElem.scalar c) accA))
        (cs.foldl (fun acc c => R.add (R.mul acc (PureRadicalTower.evalAlgElem R T u e))
          (R.ofGaussian (ratToGaussian c))) accV) := by
    intro cs
    induction cs with
    | nil => intro _ _ hAcc; exact hAcc
    | cons c rest ih =>
        intro accA accV hAcc
        apply ih
        exact R.equivalence.eqv_trans (evalAlgElem_add R T u _ _)
          (R.equivalence.add_congr
            (R.equivalence.eqv_trans (evalAlgElem_mul R T u hValid accA e) (R.equivalence.mul_congr hAcc
              (R.equivalence.eqv_refl _)))
            (evalAlgElem_scalar R T u c))
  exact hFold f.coeffs 0 (R.ofGaussian 0) (evalAlgElem_zero R T u)

/-- **Universal Branch Soundness for Compiled Pure Radical Towers**:
Given any purely rational radical tower `T` and any root `e : AlgElem A` of `f ∈ ℚ[X]`,
the compiled denominator-free `RadicalFormula 0 h` (`Phi := PureRadicalTower.toRadicalFormula T e`)
satisfies: for EVERY `RingEval V` (including `BallValue` over `ℂ`, exact fields, or finite rings)
and EVERY valid radical assignment `u : Fin h → V` for `Phi.tower`,
1. `Phi.output` always evaluates (with zero division failures) to some `val : V`, and
2. EVERY value `val : V` satisfying `Phi.output.EvalIn` annihilates `f`: `R.isZero (evalDensePolyRing R f val)`. -/
theorem PureRadicalTower.toRadicalFormula_universal_branch_soundness {h rank : Nat}
    {A : FinAlgebra Rational rank} (T : PureRadicalTower Rational h rank A)
    (f : DensePolynomial Rational) (e : AlgElem A) (hRoot : evalPolyAlg f e = 0) :
    let Phi := PureRadicalTower.toRadicalFormula T e
    ∀ {V : Type*} (R : RingEval V) (u : Fin h → V),
      Phi.tower.ValidIn R.toEvalStructure Fin.elim0 u →
      (∃ val : V, Phi.output.EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val) ∧
      (∀ val : V, Phi.output.EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val →
        R.isZero (evalDensePolyRing R f val)) := by
  intro Phi V R u hValid
  refine ⟨⟨PureRadicalTower.evalAlgElem R T u e, PureRadicalTower.toRatExpr_evalIn R T u e⟩, fun val hEval => ?_⟩
  have hEq : R.eqv val (PureRadicalTower.evalAlgElem R T u e) :=
    evalIn_unique R _ hEval (PureRadicalTower.toRatExpr_evalIn R T u e)
  apply (R.equivalence.isZero_iff _).mpr
  have h1 := evalDensePolyRing_congr R f hEq
  have h2 := R.equivalence.eqv_symm (PureRadicalTower.evalAlgElem_evalPolyAlg R T u hValid f e)
  rw [hRoot] at h2
  exact R.equivalence.eqv_trans h1 (R.equivalence.eqv_trans h2 (evalAlgElem_zero R T u))

private theorem validIn_congr_u {V : Type*} (R : RingEval V) {n : Nat} :
    {h : Nat} → (tw : RadicalTower n h) → (a : Fin n → V) →
    {u1 u2 : Fin h → V} → (∀ i, R.eqv (u1 i) (u2 i)) →
    tw.ValidIn R.toEvalStructure a u1 → tw.ValidIn R.toEvalStructure a u2
  | 0, .nil, _, _, _, _, h => h
  | j + 1, .snoc base stage, a, u1, u2, hU, ⟨hBase, r, hrEval, hPow⟩ => by
      have hUInit : ∀ i : Fin j, R.eqv (u1 i.castSucc) (u2 i.castSucc) := fun i => hU i.castSucc
      have hEnv : ∀ i : Fin (n + j),
          R.eqv (combineEnv a (fun k => u1 k.castSucc) i) (combineEnv a (fun k => u2 k.castSucc) i) := fun i => by
        by_cases hi : i.val < n
        · have h1 := combineEnv_left (V := V) a (fun k => u1 k.castSucc) ⟨i.val, hi⟩
          have h2 := combineEnv_left (V := V) a (fun k => u2 k.castSucc) ⟨i.val, hi⟩
          have hIdx : i = ⟨i.val, Nat.lt_of_lt_of_le hi (Nat.le_add_right n j)⟩ := Fin.ext rfl
          rw [hIdx, h1, h2]; exact R.equivalence.eqv_refl _
        · have hSub : i.val - n < j := by omega0
          have h1 := combineEnv_right (V := V) a (fun k => u1 k.castSucc) ⟨i.val - n, hSub⟩
          have h2 := combineEnv_right (V := V) a (fun k => u2 k.castSucc) ⟨i.val - n, hSub⟩
          have hIdx : i = ⟨n + (i.val - n), Nat.add_lt_add_left hSub n⟩ := Fin.ext (by dsimp only; omega0)
          rw [hIdx, h1, h2]; exact hUInit ⟨i.val - n, hSub⟩
      refine ⟨validIn_congr_u R base a hUInit hBase, r,
        evalIn_congr R hEnv (R.equivalence.eqv_refl r) hrEval,
        R.equivalence.eqv_trans (R.pow_congr (R.equivalence.eqv_symm (hU ⟨j, Nat.lt_succ_self j⟩)) stage.degree) hPow⟩

private theorem evalAlgElem_congr_u {V : Type*} (R : RingEval V) :
    {h rank : Nat} → {A : FinAlgebra Rational rank} →
    (T : PureRadicalTower Rational h rank A) →
    {u1 u2 : Fin h → V} → (∀ i, R.eqv (u1 i) (u2 i)) → (e : AlgElem A) →
    R.eqv (PureRadicalTower.evalAlgElem R T u1 e) (PureRadicalTower.evalAlgElem R T u2 e)
  | 0, 1, _, .nil, _, _, _, _ => R.equivalence.eqv_refl _
  | j + 1, _, _, .snoc base _ _ _, u1, u2, hU, e => by
      unfold PureRadicalTower.evalAlgElem
      apply R.sumFin_congr; intro k
      exact R.equivalence.mul_congr (evalAlgElem_congr_u R base (fun i => hU i.castSucc) (radicalSlot e k))
        (R.pow_congr (hU ⟨j, Nat.lt_succ_self j⟩) k.val)

/-- **Constructive Branch Existence from a `ℚ`-Algebra Homomorphism**:
Given any `RingEval V` and any `ℚ`-algebra homomorphism `ψ : AlgElem A → V` (preserving `0`, `1`,
`+`, `*`, and rational scalars up to `R.eqv`), constructively extract a valid radical assignment
`u : Fin h → V` for `PureRadicalTower.toRadicalTower T` whose compiled evaluation
`PureRadicalTower.evalAlgElem R T u` agrees pointwise with `ψ`. -/
theorem PureRadicalTower.exists_branch_of_hom {V : Type*} (R : RingEval V) :
    {h rank : Nat} → {A : FinAlgebra Rational rank} →
    (T : PureRadicalTower Rational h rank A) →
    (ψ : AlgElem A → V) →
    (hZero : R.eqv (ψ 0) (R.ofGaussian 0)) →
    (hOne : R.eqv (ψ 1) (R.ofGaussian 1)) →
    (hAdd : ∀ x y, R.eqv (ψ (x + y)) (R.add (ψ x) (ψ y))) →
    (hMul : ∀ x y, R.eqv (ψ (x * y)) (R.mul (ψ x) (ψ y))) →
    (hScalar : ∀ q : Rational, R.eqv (ψ (AlgElem.scalar q)) (R.ofGaussian (ratToGaussian q))) →
    ∃ u : Fin h → V,
      (PureRadicalTower.toRadicalTower T).ValidIn R.toEvalStructure Fin.elim0 u ∧
      ∀ e : AlgElem A, R.eqv (PureRadicalTower.evalAlgElem R T u e) (ψ e)
  | 0, 1, _, .nil, ψ, _, _, _, _, hScalar => by
      refine ⟨Fin.elim0, True.intro, fun e => ?_⟩
      have hSc : e = AlgElem.scalar (e.val ⟨0, Nat.zero_lt_one⟩) := by
        apply AlgElem.ext; intro i
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; omega0)
        subst hi
        change e.val ⟨0, Nat.zero_lt_one⟩ = (vecSmul (e.val ⟨0, Nat.zero_lt_one⟩) (baseAlg Rational).one)
          ⟨0, Nat.zero_lt_one⟩
        rw [vecSmul_apply]
        have h1 : (baseAlg Rational).one ⟨0, Nat.zero_lt_one⟩ = 1 := PureRadicalTower.one_zero_eq_one .nil
        rw [h1, mul_one]
      have hEq := R.equivalence.eqv_symm (hScalar (e.val ⟨0, Nat.zero_lt_one⟩))
      rw [← hSc] at hEq
      exact hEq
  | j + 1, _, _, .snoc (A := B) base deg hDeg rad, ψ, hZero, hOne, hAdd, hMul, hScalar => by
      have hp1 : 1 ≤ deg := Nat.le_trans (Nat.le_succ 1) hDeg
      let incl := radicalBaseIncl B deg hp1 rad
      let g := radicalGen B deg hDeg rad
      let ψB : AlgElem B → V := fun b => ψ (incl.toFun b)
      have hZeroB : R.eqv (ψB 0) (R.ofGaussian 0) := by
        dsimp only [ψB]; rw [incl.map_zero]; exact hZero
      have hOneB : R.eqv (ψB 1) (R.ofGaussian 1) := by
        dsimp only [ψB]; rw [incl.map_one]; exact hOne
      have hAddB : ∀ x y, R.eqv (ψB (x + y)) (R.add (ψB x) (ψB y)) := fun x y => by
        dsimp only [ψB]; rw [incl.map_add]; exact hAdd _ _
      have hMulB : ∀ x y, R.eqv (ψB (x * y)) (R.mul (ψB x) (ψB y)) := fun x y => by
        dsimp only [ψB]; rw [incl.map_mul]; exact hMul _ _
      have hScalarB : ∀ q : Rational, R.eqv (ψB (AlgElem.scalar q)) (R.ofGaussian (ratToGaussian q)) := fun q => by
        dsimp only [ψB]; rw [incl.map_scalar]; exact hScalar q
      obtain ⟨uInit, hValidBase, hEvalBase⟩ :=
        PureRadicalTower.exists_branch_of_hom R base ψB hZeroB hOneB hAddB hMulB hScalarB
      let u : Fin (j + 1) → V := fun i =>
        if hlt : i.val < j then uInit ⟨i.val, hlt⟩ else ψ g
      have hUInit : ∀ i : Fin j, u i.castSucc = uInit i := fun i => by
        change (if hlt : i.val < j then uInit ⟨i.val, hlt⟩ else ψ g) = uInit i
        rw [dite_eq_left i.isLt]
      have hULast : u ⟨j, Nat.lt_succ_self j⟩ = ψ g := by
        dsimp only [u]; rw [dite_eq_right (Nat.lt_irrefl j)]
      have hPowG : ∀ k : Nat, R.eqv (ψ (g ^ k)) (R.pow (ψ g) k) := by
        intro k
        induction k with
        | zero =>
            rw [_root_.pow_zero]
            exact R.equivalence.eqv_trans hOne (R.equivalence.eqv_symm (R.arithmetic.pow_zero _))
        | succ k ihk =>
            rw [_root_.pow_succ]
            exact R.equivalence.eqv_trans (hMul (g ^ k) g)
              (R.equivalence.eqv_trans (R.equivalence.mul_congr ihk (R.equivalence.eqv_refl _)) (R.equivalence.eqv_symm
                (R.arithmetic.pow_succ _ k)))
      have hValidU : (PureRadicalTower.toRadicalTower (.snoc base deg hDeg rad)).ValidIn
          R.toEvalStructure Fin.elim0 u := by
        refine ⟨validIn_congr_u R (PureRadicalTower.toRadicalTower base) Fin.elim0
            (fun i => by rw [hUInit i]; exact R.equivalence.eqv_refl _) hValidBase,
          PureRadicalTower.evalAlgElem R base (fun i => u i.castSucc) rad,
          PureRadicalTower.toRatExpr_evalIn R base (fun i => u i.castSucc) rad, ?_⟩
        change R.eqv (R.pow (u ⟨j, Nat.lt_succ_self j⟩) deg) _
        rw [hULast]
        have hGdeg : R.eqv (R.pow (ψ g) deg) (ψB rad) := by
          have h1 := R.equivalence.eqv_symm (hPowG deg)
          rw [radicalGen_pow_eq B deg hDeg rad] at h1
          exact h1
        have hEvRad : R.eqv (ψB rad) (PureRadicalTower.evalAlgElem R base (fun i => u i.castSucc) rad) :=
          R.equivalence.eqv_trans (R.equivalence.eqv_symm (hEvalBase rad))
            (evalAlgElem_congr_u R base (fun i => by rw [hUInit i]; exact R.equivalence.eqv_refl _) rad)
        exact R.equivalence.eqv_trans hGdeg hEvRad
      refine ⟨u, hValidU, fun e => ?_⟩
      unfold PureRadicalTower.evalAlgElem
      have hDecomp := radicalStep_eq_sumFin B deg hDeg rad e
      have hSumPsi : R.eqv (ψ e) (R.sumFin fun k : Fin deg => ψ (incl.toFun (radicalSlot e k) * g ^ k.val)) := by
        conv_lhs => rw [hDecomp]
        exact ringEval_sumFin_of_algSumFin R ψ hZero hAdd _
      refine R.equivalence.eqv_trans ?_ (R.equivalence.eqv_symm hSumPsi)
      apply R.sumFin_congr; intro k
      rw [hULast]
      have hBaseK : R.eqv (PureRadicalTower.evalAlgElem R base (fun i => u i.castSucc) (radicalSlot e k))
          (ψ (incl.toFun (radicalSlot e k))) :=
        R.equivalence.eqv_trans
          (evalAlgElem_congr_u R base (fun i => by rw [hUInit i]; exact R.equivalence.eqv_refl _) (radicalSlot e k))
          (hEvalBase (radicalSlot e k))
      exact R.equivalence.eqv_trans (R.equivalence.mul_congr hBaseK (R.equivalence.eqv_symm (hPowG k.val)))
        (R.equivalence.eqv_symm (hMul (incl.toFun (radicalSlot e k)) (g ^ k.val)))

/-- **End-to-End Solvable-Galois to `RadicalFormula` Compiler**:
Given any finite solvable Galois extension `(L, G)` over `ℚ` and any root `r ∈ L` of `f ∈ ℚ[X]`,
constructs a denominator-free `RadicalFormula 0 h` whose evaluation annihilates `f` uniformly
on EVERY valid branch in EVERY `RingEval V`. -/
def solvable_galois_to_radicalFormula {N : Nat} (L : FinFieldExt Rational N)
    (G : AutoGroup L) (hGal : G.IsGalois)
    {d : Nat} (hSolv : Action.Trivial (derivedAt G.regularAction d))
    (f : DensePolynomial Rational) (r : AlgElem L.toFinAlgebra)
    (hRoot : evalPolyAlg f r = 0) :
    Σ (h : Nat), { Phi : RadicalFormula 0 h //
      ∀ {V : Type*} (R : RingEval V) (u : Fin h → V),
        Phi.tower.ValidIn R.toEvalStructure Fin.elim0 u →
        (∃ val : V, Phi.output.EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val) ∧
        (∀ val : V, Phi.output.EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val →
          R.isZero (evalDensePolyRing R f val)) } :=
  let res := solvable_galois_radical_tower charZero_rational L G hGal hSolv
  let T := res.2.2.2.1
  let ι := res.2.2.2.2
  have hImgRoot : evalPolyAlg f (ι.toFun r) = 0 := by
    rw [← evalPolyAlg_hom ι.toAlgHom f r, hRoot, ι.toAlgHom.map_zero]
  ⟨res.1, PureRadicalTower.toRadicalFormula T (ι.toFun r),
    PureRadicalTower.toRadicalFormula_universal_branch_soundness T f (ι.toFun r) hImgRoot⟩

/-- Finite product `∏_{i : Fin m} f i` inside any `RingEval V`. -/
@[expose] def prodFinRing {V : Type*} (R : RingEval V) : {m : Nat} → (Fin m → V) → V
  | 0, _ => R.ofGaussian 1
  | _ + 1, f => R.mul (f 0) (prodFinRing R fun i => f i.succ)

theorem prodFinRing_congr {V : Type*} (R : RingEval V) :
    {m : Nat} → {f g : Fin m → V} → (∀ i, R.eqv (f i) (g i)) →
    R.eqv (prodFinRing R f) (prodFinRing R g)
  | 0, _, _, _ => R.equivalence.eqv_refl _
  | _ + 1, _, _, h => R.equivalence.mul_congr (h 0) (prodFinRing_congr R fun i => h i.succ)

private theorem prodFinRing_eq_zero_of_factor {V : Type*} (R : RingEval V) :
    {m : Nat} → (f : Fin m → V) → (j : Fin m) → R.eqv (f j) (R.ofGaussian 0) →
    R.eqv (prodFinRing R f) (R.ofGaussian 0)
  | 0, _, j, _ => Fin.elim0 j
  | _ + 1, f, j, hj => by
      cases j using Fin.cases with
      | zero =>
          unfold prodFinRing
          exact R.equivalence.eqv_trans (R.equivalence.mul_congr hj (R.equivalence.eqv_refl _)) (R.zero_mul _)
      | succ j' =>
          unfold prodFinRing
          exact R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _)
            (prodFinRing_eq_zero_of_factor R (fun k => f k.succ) j' hj)) (R.mul_zero _)

/-- `PureRadicalTower.evalAlgElem` respects negation. -/
theorem PureRadicalTower.evalAlgElem_neg {V : Type*} (R : RingEval V)
    {h rank : Nat} {A : FinAlgebra Rational rank}
    (T : PureRadicalTower Rational h rank A) (u : Fin h → V) (x : AlgElem A) :
    R.eqv (PureRadicalTower.evalAlgElem R T u (-x))
      (R.neg (PureRadicalTower.evalAlgElem R T u x)) := by
  have hEq : -x = AlgElem.smul (-1 : Rational) x := by
    apply AlgElem.ext; intro i
    rw [AlgElem.neg_val, vecNeg_apply, AlgElem.smul_val, vecSmul_apply]; ring1
  rw [hEq]
  have hNeg1 : R.eqv (R.ofGaussian (ratToGaussian (-1))) (R.neg (R.ofGaussian 1)) := by
    rw [ratToGaussian_neg, ratToGaussian_one]; exact R.embedding.ofGaussian_neg 1
  exact R.equivalence.eqv_trans (evalAlgElem_smul R T u (-1) x)
    (R.equivalence.eqv_trans (R.equivalence.mul_congr hNeg1 (R.equivalence.eqv_refl _))
      (R.equivalence.eqv_trans (R.neg_mul _ _) (R.equivalence.neg_congr (R.arithmetic.one_mul _))))

/-- `PureRadicalTower.evalAlgElem` respects subtraction. -/
theorem PureRadicalTower.evalAlgElem_sub {V : Type*} (R : RingEval V)
    {h rank : Nat} {A : FinAlgebra Rational rank}
    (T : PureRadicalTower Rational h rank A) (u : Fin h → V) (x y : AlgElem A) :
    R.eqv (PureRadicalTower.evalAlgElem R T u (x - y))
      (R.sub (PureRadicalTower.evalAlgElem R T u x) (PureRadicalTower.evalAlgElem R T u y)) := by
  rw [sub_eq_add_neg]
  exact R.equivalence.eqv_trans (evalAlgElem_add R T u x (-y))
    (R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _) (evalAlgElem_neg R T u y))
      (R.equivalence.eqv_symm (R.arithmetic.sub_eq_add_neg _ _)))

/-- `PureRadicalTower.evalAlgElem` respects finite products on every valid branch. -/
theorem PureRadicalTower.evalAlgElem_prodFin {V : Type*} (R : RingEval V)
    {h rank : Nat} {A : FinAlgebra Rational rank}
    (T : PureRadicalTower Rational h rank A) (u : Fin h → V)
    (hValid : (PureRadicalTower.toRadicalTower T).ValidIn R.toEvalStructure Fin.elim0 u) :
    {m : Nat} → (f : Fin m → AlgElem A) →
    R.eqv (PureRadicalTower.evalAlgElem R T u (prodFin f))
      (prodFinRing R fun i => PureRadicalTower.evalAlgElem R T u (f i))
  | 0, _ => evalAlgElem_one R T u
  | _ + 1, f => by
      unfold prodFin prodFinRing
      exact R.equivalence.eqv_trans (evalAlgElem_mul R T u hValid (f 0) _)
        (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (evalAlgElem_prodFin R T u hValid fun i => f i.succ))

private def evalRingCoeffsV {V : Type*} (R : RingEval V) (cs : List V) (x : V) : V :=
  cs.foldl (fun acc c => R.add (R.mul acc x) c) (R.ofGaussian 0)

private theorem evalRingCoeffsV_foldl_congr {V : Type*} (R : RingEval V) (x : V) :
    ∀ (cs : List V) {acc1 acc2 : V}, R.eqv acc1 acc2 →
      R.eqv (cs.foldl (fun acc c => R.add (R.mul acc x) c) acc1)
        (cs.foldl (fun acc c => R.add (R.mul acc x) c) acc2)
  | [], _, _, hAcc => hAcc
  | c :: rest, _, _, hAcc =>
      evalRingCoeffsV_foldl_congr R x rest (R.equivalence.add_congr (R.equivalence.mul_congr hAcc
        (R.equivalence.eqv_refl x)) (R.equivalence.eqv_refl c))

private theorem evalRingCoeffsV_add {V : Type*} (R : RingEval V) (x : V) :
    ∀ (cs : List V) (acc1 acc2 : V),
      R.eqv (cs.foldl (fun acc c => R.add (R.mul acc x) c) (R.add acc1 acc2))
        (R.add (cs.foldl (fun acc c => R.add (R.mul acc x) c) acc1)
          (R.mul acc2 (R.pow x cs.length)))
  | [], acc1, acc2 =>
      R.equivalence.eqv_symm (R.equivalence.add_congr (R.equivalence.eqv_refl acc1)
        (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl acc2) (R.arithmetic.pow_zero x))
          (R.mul_one acc2)))
  | c :: rest, acc1, acc2 => by
      change R.eqv (rest.foldl _ (R.add (R.mul (R.add acc1 acc2) x) c))
        (R.add (rest.foldl _ (R.add (R.mul acc1 x) c)) (R.mul acc2 (R.pow x (rest.length + 1))))
      have hStep : R.eqv (R.add (R.mul (R.add acc1 acc2) x) c)
          (R.add (R.add (R.mul acc1 x) c) (R.mul acc2 x)) :=
        R.equivalence.eqv_trans (R.equivalence.add_congr (R.right_distrib acc1 acc2 x) (R.equivalence.eqv_refl c))
          (R.equivalence.eqv_trans (R.arithmetic.add_assoc _ _ _)
            (R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl _) (R.arithmetic.add_comm _ _))
              (R.equivalence.eqv_symm (R.arithmetic.add_assoc _ _ _))))
      have h1 := R.equivalence.eqv_trans (evalRingCoeffsV_foldl_congr R x rest hStep)
        (evalRingCoeffsV_add R x rest (R.add (R.mul acc1 x) c) (R.mul acc2 x))
      have hPow : R.eqv (R.mul (R.mul acc2 x) (R.pow x rest.length))
          (R.mul acc2 (R.pow x (rest.length + 1))) :=
        R.equivalence.eqv_trans (R.arithmetic.mul_assoc acc2 x (R.pow x rest.length))
          (R.equivalence.mul_congr (R.equivalence.eqv_refl acc2)
            (R.equivalence.eqv_trans (R.arithmetic.mul_comm x (R.pow x rest.length)) (R.equivalence.eqv_symm
              (R.arithmetic.pow_succ x rest.length))))
      exact R.equivalence.eqv_trans h1 (R.equivalence.add_congr (R.equivalence.eqv_refl _) hPow)

private theorem evalRingCoeffsV_cons {V : Type*} (R : RingEval V) (c : V) (cs : List V) (x : V) :
    R.eqv (evalRingCoeffsV R (c :: cs) x)
      (R.add (R.mul c (R.pow x cs.length)) (evalRingCoeffsV R cs x)) := by
  unfold evalRingCoeffsV
  change R.eqv (cs.foldl _ (R.add (R.mul (R.ofGaussian 0) x) c)) _
  have hInit : R.eqv (R.add (R.mul (R.ofGaussian 0) x) c) (R.add (R.ofGaussian 0) c) :=
    R.equivalence.add_congr (R.zero_mul x) (R.equivalence.eqv_refl c)
  exact R.equivalence.eqv_trans (evalRingCoeffsV_foldl_congr R x cs hInit)
    (R.equivalence.eqv_trans (evalRingCoeffsV_add R x cs (R.ofGaussian 0) c) (R.arithmetic.add_comm _ _))

private theorem evalRingCoeffsV_dropWhile_zero {V : Type*} (R : RingEval V)
    {rank : Nat} {A : FinAlgebra Rational rank} (φ : AlgElem A → V)
    (hZero : R.eqv (φ 0) (R.ofGaussian 0)) (cs : List (AlgElem A)) (x : V) :
    R.eqv (evalRingCoeffsV R ((cs.dropWhile (fun c => decide (c = 0))).map φ) x)
      (evalRingCoeffsV R (cs.map φ) x) := by
  induction cs with
  | nil => exact R.equivalence.eqv_refl _
  | cons c rest ih =>
      by_cases hc : c = 0
      · subst hc
        have hDrop : ((0 : AlgElem A) :: rest).dropWhile (fun y => decide (y = 0)) =
            rest.dropWhile (fun y => decide (y = 0)) := by
          change (match decide ((0 : AlgElem A) = 0) with
            | true => rest.dropWhile (fun y => decide (y = 0))
            | false => (0 : AlgElem A) :: rest) = _
          rw [decide_eq_true rfl]
        rw [hDrop, List.map_cons]
        have hHead0 : R.eqv (R.add (R.mul (φ 0) (R.pow x (rest.map φ).length))
            (evalRingCoeffsV R (rest.map φ) x)) (evalRingCoeffsV R (rest.map φ) x) :=
          R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_trans (R.equivalence.mul_congr hZero
            (R.equivalence.eqv_refl _)) (R.zero_mul _))
            (R.equivalence.eqv_refl _)) (R.arithmetic.zero_add _)
        exact R.equivalence.eqv_trans ih (R.equivalence.eqv_trans (R.equivalence.eqv_symm hHead0)
          (R.equivalence.eqv_symm (evalRingCoeffsV_cons R _ _ x)))
      · have hDrop : (c :: rest).dropWhile (fun y => decide (y = 0)) = c :: rest := by
          change (match decide (c = 0) with
            | true => rest.dropWhile (fun y => decide (y = 0))
            | false => c :: rest) = _
          rw [decide_eq_false hc]
        rw [hDrop]; exact R.equivalence.eqv_refl _

private theorem evalRingCoeffsV_map_scalar {V : Type*} (R : RingEval V)
    {h rank : Nat} {A : FinAlgebra Rational rank}
    (T : PureRadicalTower Rational h rank A) (u : Fin h → V) (cs : List Rational) (x : V) :
    R.eqv (evalRingCoeffsV R ((cs.map (AlgElem.scalar (A := A))).map (PureRadicalTower.evalAlgElem R T u)) x)
      (evalPolyCoeffsRing R cs x) := by
  have hGo : ∀ (ls : List Rational) (acc1 acc2 : V), R.eqv acc1 acc2 →
      R.eqv (((ls.map (AlgElem.scalar (A := A))).map (PureRadicalTower.evalAlgElem R T u)).foldl
          (fun acc c => R.add (R.mul acc x) c) acc1)
        (ls.foldl (fun acc c => R.add (R.mul acc x) (R.ofGaussian (ratToGaussian c))) acc2) := by
    intro ls
    induction ls with
    | nil => intro _ _ hAcc; exact hAcc
    | cons c rest ih =>
        intro acc1 acc2 hAcc
        exact ih _ _ (R.equivalence.add_congr (R.equivalence.mul_congr hAcc (R.equivalence.eqv_refl x))
          (PureRadicalTower.evalAlgElem_scalar R T u c))
  exact hGo cs (R.ofGaussian 0) (R.ofGaussian 0) (R.equivalence.eqv_refl _)

private theorem evalRingCoeffsV_scale {V : Type*} (R : RingEval V)
    {h rank : Nat} {A : FinAlgebra Rational rank}
    (T : PureRadicalTower Rational h rank A) (u : Fin h → V)
    (hValid : (PureRadicalTower.toRadicalTower T).ValidIn R.toEvalStructure Fin.elim0 u)
    (lead : Rational) (cs : List (AlgElem A)) (x : V) :
    R.eqv (evalRingCoeffsV R ((cs.map (AlgElem.scalar lead * ·)).map (PureRadicalTower.evalAlgElem R T u)) x)
      (R.mul (R.ofGaussian (ratToGaussian lead))
        (evalRingCoeffsV R (cs.map (PureRadicalTower.evalAlgElem R T u)) x)) := by
  induction cs with
  | nil => exact R.equivalence.eqv_symm (R.mul_zero _)
  | cons c rest ih =>
      rw [List.map_cons, List.map_cons, List.map_cons]
      have hLen : ((rest.map (AlgElem.scalar lead * ·)).map (PureRadicalTower.evalAlgElem R T u)).length =
          (rest.map (PureRadicalTower.evalAlgElem R T u)).length := by
        rw [Purelib.Data.List.Map.length_map, Purelib.Data.List.Map.length_map, Purelib.Data.List.Map.length_map]
      have hMulC : R.eqv (PureRadicalTower.evalAlgElem R T u (AlgElem.scalar lead * c))
          (R.mul (R.ofGaussian (ratToGaussian lead)) (PureRadicalTower.evalAlgElem R T u c)) :=
        R.equivalence.eqv_trans (PureRadicalTower.evalAlgElem_mul R T u hValid _ _)
          (R.equivalence.mul_congr (PureRadicalTower.evalAlgElem_scalar R T u lead) (R.equivalence.eqv_refl _))
      have hL := evalRingCoeffsV_cons R
        (PureRadicalTower.evalAlgElem R T u (AlgElem.scalar lead * c))
        ((rest.map (AlgElem.scalar lead * ·)).map (PureRadicalTower.evalAlgElem R T u)) x
      rw [hLen] at hL
      have hR := evalRingCoeffsV_cons R (PureRadicalTower.evalAlgElem R T u c)
        (rest.map (PureRadicalTower.evalAlgElem R T u)) x
      refine R.equivalence.eqv_trans hL ?_
      refine R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_trans (R.equivalence.mul_congr hMulC
        (R.equivalence.eqv_refl _)) (R.arithmetic.mul_assoc _ _ _)) ih) ?_
      exact R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.arithmetic.left_distrib _ _ _)) (R.equivalence.mul_congr
        (R.equivalence.eqv_refl _) (R.equivalence.eqv_symm hR))

private theorem evalRingCoeffsV_mulLinearCoeffs_go {V : Type*} (R : RingEval V)
    {h rank : Nat} {A : FinAlgebra Rational rank}
    (T : PureRadicalTower Rational h rank A) (u : Fin h → V)
    (hValid : (PureRadicalTower.toRadicalTower T).ValidIn R.toEvalStructure Fin.elim0 u)
    (r : AlgElem A) (x : V) :
    ∀ (prev : AlgElem A) (cs : List (AlgElem A)),
      R.eqv (evalRingCoeffsV R ((mulLinearCoeffs.go r prev cs).map (PureRadicalTower.evalAlgElem R T u)) x)
        (R.sub
          (R.mul (evalRingCoeffsV R (cs.map (PureRadicalTower.evalAlgElem R T u)) x)
            (R.sub x (PureRadicalTower.evalAlgElem R T u r)))
          (R.mul (R.mul (PureRadicalTower.evalAlgElem R T u r) (PureRadicalTower.evalAlgElem R T u prev))
            (R.pow x cs.length)))
  | prev, [] => by
      let φ := PureRadicalTower.evalAlgElem R T u
      have hHead : R.eqv (φ (-(r * prev))) (R.neg (R.mul (φ r) (φ prev))) :=
        R.equivalence.eqv_trans (PureRadicalTower.evalAlgElem_neg R T u _)
          (R.equivalence.neg_congr (PureRadicalTower.evalAlgElem_mul R T u hValid r prev))
      have hL := evalRingCoeffsV_cons R (φ (-(r * prev))) [] x
      have hL' : R.eqv (evalRingCoeffsV R [φ (-(r * prev))] x) (R.neg (R.mul (φ r) (φ prev))) :=
        R.equivalence.eqv_trans hL (R.equivalence.eqv_trans (R.add_zero _)
          (R.equivalence.eqv_trans (R.equivalence.mul_congr hHead (R.arithmetic.pow_zero x)) (R.mul_one _)))
      have hR : R.eqv (R.sub (R.mul (R.ofGaussian 0) (R.sub x (φ r)))
          (R.mul (R.mul (φ r) (φ prev)) (R.pow x 0))) (R.neg (R.mul (φ r) (φ prev))) :=
        R.equivalence.eqv_trans (R.equivalence.sub_congr (R.zero_mul _)
          (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (R.arithmetic.pow_zero x))
            (R.mul_one _)))
          (R.equivalence.eqv_trans (R.arithmetic.sub_eq_add_neg _ _) (R.arithmetic.zero_add _))
      exact R.equivalence.eqv_trans hL' (R.equivalence.eqv_symm hR)
  | prev, c :: rest => by
      let φ := PureRadicalTower.evalAlgElem R T u
      have hLenGo : ((mulLinearCoeffs.go r c rest).map φ).length = rest.length + 1 := by
        rw [Purelib.Data.List.Map.length_map]
        have hGL : ∀ (p : AlgElem A) (ls : List (AlgElem A)),
            (mulLinearCoeffs.go r p ls).length = ls.length + 1 := by
          intro p ls
          induction ls generalizing p with
          | nil => rfl
          | cons hd tl ih =>
              change (mulLinearCoeffs.go r hd tl).length + 1 = tl.length + 1 + 1
              rw [ih hd]
        exact hGL c rest
      have hCSub : R.eqv (φ (c - r * prev)) (R.sub (φ c) (R.mul (φ r) (φ prev))) :=
        R.equivalence.eqv_trans (PureRadicalTower.evalAlgElem_sub R T u _ _)
          (R.equivalence.sub_congr (R.equivalence.eqv_refl _) (PureRadicalTower.evalAlgElem_mul R T u hValid r prev))
      have hIH := evalRingCoeffsV_mulLinearCoeffs_go R T u hValid r x c rest
      have hL := evalRingCoeffsV_cons R (φ (c - r * prev)) ((mulLinearCoeffs.go r c rest).map φ) x
      rw [hLenGo] at hL
      have hRCons := evalRingCoeffsV_cons R (φ c) (rest.map φ) x
      rw [Purelib.Data.List.Map.length_map] at hRCons
      let env : Fin 6 → V := fun i =>
        match i.val with
        | 0 => φ c
        | 1 => φ r
        | 2 => φ prev
        | 3 => x
        | 4 => evalRingCoeffsV R (rest.map φ) x
        | _ => R.pow x rest.length
      let i0 : Fin 6 := ⟨0, by decide⟩
      let i1 : Fin 6 := ⟨1, by decide⟩
      let i2 : Fin 6 := ⟨2, by decide⟩
      let i3 : Fin 6 := ⟨3, by decide⟩
      let i4 : Fin 6 := ⟨4, by decide⟩
      let i5 : Fin 6 := ⟨5, by decide⟩
      let vc : Sparse Canonical 6 := Sparse.atom i0
      let vr : Sparse Canonical 6 := Sparse.atom i1
      let vp : Sparse Canonical 6 := Sparse.atom i2
      let vx : Sparse Canonical 6 := Sparse.atom i3
      let ve : Sparse Canonical 6 := Sparse.atom i4
      let vxn : Sparse Canonical 6 := Sparse.atom i5
      have hPolyEq : (vc - vr * vp) * (vxn * vx) + (ve * (vx - vr) - vr * vc * vxn) =
          (vc * vxn + ve) * (vx - vr) - vr * vp * (vxn * vx) := by ring1
      have ha0 : R.eqv (evalSparseRing R env vc) (φ c) := evalSparseRing_atom R env i0
      have ha1 : R.eqv (evalSparseRing R env vr) (φ r) := evalSparseRing_atom R env i1
      have ha2 : R.eqv (evalSparseRing R env vp) (φ prev) := evalSparseRing_atom R env i2
      have ha3 : R.eqv (evalSparseRing R env vx) x := evalSparseRing_atom R env i3
      have ha4 : R.eqv (evalSparseRing R env ve) (evalRingCoeffsV R (rest.map φ) x) :=
        evalSparseRing_atom R env i4
      have ha5 : R.eqv (evalSparseRing R env vxn) (R.pow x rest.length) :=
        evalSparseRing_atom R env i5
      have hLHSMap : R.eqv (evalSparseRing R env ((vc - vr * vp) * (vxn * vx) + (ve * (vx - vr) - vr * vc * vxn)))
          (evalRingCoeffsV R ((mulLinearCoeffs.go r prev (c :: rest)).map φ) x) := by
        have h1 := esr_mul R env (esr_sub R env ha0 (esr_mul R env ha1 ha2))
          (R.equivalence.eqv_trans (esr_mul R env ha5 ha3) (R.equivalence.eqv_symm
            (R.arithmetic.pow_succ x rest.length)))
        have h2 := esr_sub R env (esr_mul R env ha4 (esr_sub R env ha3 ha1))
          (esr_mul R env (esr_mul R env ha1 ha0) ha5)
        exact R.equivalence.eqv_trans (esr_add R env h1 h2)
          (R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.mul_congr (R.equivalence.eqv_symm hCSub)
            (R.equivalence.eqv_refl _)) (R.equivalence.eqv_symm hIH))
            (R.equivalence.eqv_symm hL))
      have hRHSMap : R.eqv (evalSparseRing R env ((vc * vxn + ve) * (vx - vr) - vr * vp * (vxn * vx)))
          (R.sub (R.mul (evalRingCoeffsV R ((c :: rest).map φ) x) (R.sub x (φ r)))
            (R.mul (R.mul (φ r) (φ prev)) (R.pow x (rest.length + 1)))) := by
        have h1 := esr_mul R env (R.equivalence.eqv_trans (esr_add R env (esr_mul R env ha0 ha5) ha4)
          (R.equivalence.eqv_symm hRCons))
          (esr_sub R env ha3 ha1)
        have h2 := esr_mul R env (esr_mul R env ha1 ha2)
          (R.equivalence.eqv_trans (esr_mul R env ha5 ha3) (R.equivalence.eqv_symm
            (R.arithmetic.pow_succ x rest.length)))
        exact esr_sub R env h1 h2
      exact R.equivalence.eqv_trans (R.equivalence.eqv_symm hLHSMap) (R.equivalence.eqv_trans
        (evalSparseRing_eq R env hPolyEq) hRHSMap)

private theorem evalRingCoeffsV_prodLinearCoeffs {V : Type*} (R : RingEval V)
    {h rank : Nat} {A : FinAlgebra Rational rank}
    (T : PureRadicalTower Rational h rank A) (u : Fin h → V)
    (hValid : (PureRadicalTower.toRadicalTower T).ValidIn R.toEvalStructure Fin.elim0 u)
    {m : Nat} (rs : Fin m → AlgElem A) (x : V) :
    R.eqv (evalRingCoeffsV R ((prodLinearCoeffs rs).map (PureRadicalTower.evalAlgElem R T u)) x)
      (prodFinRing R fun i => R.sub x (PureRadicalTower.evalAlgElem R T u (rs i))) := by
  induction m with
  | zero =>
      unfold prodLinearCoeffs prodFinRing
      have h1 := evalRingCoeffsV_cons R (PureRadicalTower.evalAlgElem R T u 1) [] x
      exact R.equivalence.eqv_trans h1 (R.equivalence.eqv_trans (R.add_zero _)
        (R.equivalence.eqv_trans (R.equivalence.mul_congr (PureRadicalTower.evalAlgElem_one R T u)
          (R.arithmetic.pow_zero x)) (R.mul_one _)))
  | succ m ih =>
      unfold prodLinearCoeffs prodFinRing mulLinearCoeffs
      have hGo := evalRingCoeffsV_mulLinearCoeffs_go R T u hValid (rs 0) x 0
        (prodLinearCoeffs fun i => rs i.succ)
      have hZeroTerm : R.eqv (R.mul (R.mul (PureRadicalTower.evalAlgElem R T u (rs 0))
          (PureRadicalTower.evalAlgElem R T u 0))
          (R.pow x (prodLinearCoeffs fun i => rs i.succ).length)) (R.ofGaussian 0) :=
        R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_trans (R.equivalence.mul_congr
          (R.equivalence.eqv_refl _)
          (PureRadicalTower.evalAlgElem_zero R T u)) (R.mul_zero _)) (R.equivalence.eqv_refl _)) (R.zero_mul _)
      have hSub0 : ∀ a : V, R.eqv (R.sub a (R.ofGaussian 0)) a := fun a =>
        R.equivalence.eqv_trans (R.arithmetic.sub_eq_add_neg a (R.ofGaussian 0))
          (R.equivalence.eqv_trans (R.equivalence.add_congr (R.equivalence.eqv_refl a)
            (R.equivalence.eqv_trans (R.equivalence.eqv_symm (R.embedding.ofGaussian_neg 0))
              (by rw [show (-0 : Canonical) = 0 by decide +kernel]; exact R.equivalence.eqv_refl _)))
            (R.add_zero a))
      refine R.equivalence.eqv_trans hGo ?_
      refine R.equivalence.eqv_trans (R.equivalence.sub_congr (R.equivalence.mul_congr (ih fun i => rs i.succ)
        (R.equivalence.eqv_refl _)) hZeroTerm) ?_
      exact R.equivalence.eqv_trans (hSub0 _) (R.arithmetic.mul_comm _ _)

/-- **Universal Simultaneous Splitting Soundness for Compiled Pure Radical Towers**:
Given a purely rational `PureRadicalTower` `T`, a rational polynomial `f`, leading scalar `lead`,
and `n` elements `roots : Fin n → AlgElem A` witnessing the normalized splitting identity in `A`,
the shared denominator-free tower `PureRadicalTower.toRadicalTower T` and compiled expressions
`outputs i := PureRadicalTower.toRatExpr T (roots i)` satisfy: in EVERY `RingEval V` and on
EVERY valid radical branch `u : Fin h → V`,
1. all `n` compiled root expressions evaluate (with zero division failures),
2. for EVERY tuple `vals : Fin n → V` of evaluations, `f` factors completely at EVERY `x : V` as
   `evalDensePolyRing R f x ≈ lead · ∏_i (x - vals i)`, and
3. in particular every `vals i` is a root of `f` (`R.isZero (evalDensePolyRing R f (vals i))`). -/
theorem PureRadicalTower.toRadicalFormula_splits_universal {h rank n : Nat}
    {A : FinAlgebra Rational rank} (T : PureRadicalTower Rational h rank A)
    (f : DensePolynomial Rational) (lead : Rational) (roots : Fin n → AlgElem A)
    (hSplit : (f.coeffs.map (AlgElem.scalar (A := A))).dropWhile (fun c => decide (c = 0)) =
      ((prodLinearCoeffs roots).map (AlgElem.scalar lead * ·)).dropWhile (fun c => decide (c = 0))) :
    let tower := PureRadicalTower.toRadicalTower T
    let outputs : Fin n → RatExpr (0 + h) := fun i => PureRadicalTower.toRatExpr T (roots i)
    ∀ {V : Type*} (R : RingEval V) (u : Fin h → V),
      tower.ValidIn R.toEvalStructure Fin.elim0 u →
      (∀ i : Fin n, ∃ val : V, (outputs i).EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val) ∧
      (∀ vals : Fin n → V,
        (∀ i : Fin n, (outputs i).EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) (vals i)) →
        (∀ x : V, R.eqv (evalDensePolyRing R f x)
          (R.mul (R.ofGaussian (ratToGaussian lead)) (prodFinRing R fun i => R.sub x (vals i)))) ∧
        (∀ i : Fin n, R.isZero (evalDensePolyRing R f (vals i)))) := by
  intro tower outputs V R u hValid
  refine ⟨fun i => ⟨PureRadicalTower.evalAlgElem R T u (roots i),
      PureRadicalTower.toRatExpr_evalIn R T u (roots i)⟩, fun vals hVals => ?_⟩
  have hMatch : ∀ i : Fin n, R.eqv (vals i) (PureRadicalTower.evalAlgElem R T u (roots i)) := fun i =>
    evalIn_unique R _ (hVals i) (PureRadicalTower.toRatExpr_evalIn R T u (roots i))
  have hFactor : ∀ x : V, R.eqv (evalDensePolyRing R f x)
      (R.mul (R.ofGaussian (ratToGaussian lead)) (prodFinRing R fun i => R.sub x (vals i))) := fun x => by
    let φ := PureRadicalTower.evalAlgElem R T u
    have h0 := evalRingCoeffsV_map_scalar R T u f.coeffs x
    have h1 := evalRingCoeffsV_dropWhile_zero R φ (PureRadicalTower.evalAlgElem_zero R T u)
      (f.coeffs.map (AlgElem.scalar (A := A))) x
    have h2 : evalRingCoeffsV R (((f.coeffs.map (AlgElem.scalar (A := A))).dropWhile
        (fun c => decide (c = 0))).map φ) x =
      evalRingCoeffsV R ((((prodLinearCoeffs roots).map (AlgElem.scalar lead * ·)).dropWhile
        (fun c => decide (c = 0))).map φ) x := by
      rw [hSplit]
    have h3 := evalRingCoeffsV_dropWhile_zero R φ (PureRadicalTower.evalAlgElem_zero R T u)
      ((prodLinearCoeffs roots).map (AlgElem.scalar lead * ·)) x
    have h4 := evalRingCoeffsV_scale R T u hValid lead (prodLinearCoeffs roots) x
    have h5 := evalRingCoeffsV_prodLinearCoeffs R T u hValid roots x
    have h6 : R.eqv (prodFinRing R fun i => R.sub x (φ (roots i)))
        (prodFinRing R fun i => R.sub x (vals i)) :=
      prodFinRing_congr R fun i => R.equivalence.sub_congr (R.equivalence.eqv_refl x) (R.equivalence.eqv_symm
        (hMatch i))
    exact R.equivalence.eqv_trans (R.equivalence.eqv_symm h0)
      (R.equivalence.eqv_trans (R.equivalence.eqv_symm h1)
        (by
          rw [h2]
          exact R.equivalence.eqv_trans h3 (R.equivalence.eqv_trans h4
            (R.equivalence.mul_congr (R.equivalence.eqv_refl _) (R.equivalence.eqv_trans h5 h6)))))
  refine ⟨hFactor, fun i => ?_⟩
  apply (R.equivalence.isZero_iff _).mpr
  have hSelf0 : R.eqv (R.sub (vals i) (vals i)) (R.ofGaussian 0) :=
    R.equivalence.eqv_trans (R.arithmetic.sub_eq_add_neg (vals i) (vals i)) (R.add_neg_cancel (vals i))
  exact R.equivalence.eqv_trans (hFactor (vals i))
    (R.equivalence.eqv_trans (R.equivalence.mul_congr (R.equivalence.eqv_refl _)
      (prodFinRing_eq_zero_of_factor R _ i hSelf0)) (R.mul_zero _))

/-- **End-to-End Simultaneous Splitting Compiler for Solvable Galois Extensions**:
Given any finite solvable Galois extension `(L, G)` over `ℚ` in which `f ∈ ℚ[X]` splits pointwise
as `evalPolyAlg f x = lead · ∏_i (x - roots i)`, constructs ONE shared denominator-free
`RadicalTower 0 h` and `n` denominator-free `RatExpr (0 + h)` expressions that simultaneously
evaluate and completely factor `f(x) = lead · ∏_i (x - vals i)` at EVERY `x : V` on EVERY valid
branch in EVERY `RingEval V`. -/
def solvable_galois_to_splitting_radicalFormulas {N n : Nat} (L : FinFieldExt Rational N)
    (G : AutoGroup L) (hGal : G.IsGalois)
    {d : Nat} (hSolv : Action.Trivial (derivedAt G.regularAction d))
    (f : DensePolynomial Rational) (lead : Rational) (roots : Fin n → AlgElem L.toFinAlgebra)
    (hSplit : ∀ x : AlgElem L.toFinAlgebra,
      evalPolyAlg f x = AlgElem.scalar lead * prodFin (fun i => x - roots i)) :
    Σ (h : Nat), { pair : RadicalTower 0 h × (Fin n → RatExpr (0 + h)) //
      ∀ {V : Type*} (R : RingEval V) (u : Fin h → V),
        pair.1.ValidIn R.toEvalStructure Fin.elim0 u →
        (∀ i : Fin n, ∃ val : V, (pair.2 i).EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) val) ∧
        (∀ vals : Fin n → V,
          (∀ i : Fin n, (pair.2 i).EvalIn R.toEvalStructure (combineEnv Fin.elim0 u) (vals i)) →
          (∀ x : V, R.eqv (evalDensePolyRing R f x)
            (R.mul (R.ofGaussian (ratToGaussian lead)) (prodFinRing R fun i => R.sub x (vals i)))) ∧
          (∀ i : Fin n, R.isZero (evalDensePolyRing R f (vals i)))) } :=
  let res := solvable_galois_radical_tower charZero_rational L G hGal hSolv
  let T := res.2.2.2.1
  let ι := res.2.2.2.2
  have hNorm := solvable_galois_splits_norm_coeffs charZero_rational L G hGal hSolv f lead roots hSplit
  ⟨res.1, ⟨PureRadicalTower.toRadicalTower T, fun i => PureRadicalTower.toRatExpr T (ι.toFun (roots i))⟩,
    PureRadicalTower.toRadicalFormula_splits_universal T f lead (fun i => ι.toFun (roots i)) hNorm⟩

/-! ## Section 3: Generic low-degree radical formulas (`n = 1, 2, 3, 4`) on `BallValue` -/

private def esrB {k : Nat} (env : Fin k → BallValue) (p : Sparse Canonical k) : BallValue :=
  evalSparseRing ringEval env p

private theorem esrB_eq {k : Nat} (env : Fin k → BallValue) {p q : Sparse Canonical k} (h : p = q) :
    ApproxEq (esrB env p) (esrB env q) :=
  evalSparseRing_eq ringEval env h

private theorem esrB_const {k : Nat} (env : Fin k → BallValue) (c : Canonical) :
    ApproxEq (esrB env (Sparse.constant c)) (ofGaussian c) :=
  evalSparseRing_constant ringEval env c

private theorem esrB_atom {k : Nat} (env : Fin k → BallValue) (i : Fin k) :
    ApproxEq (esrB env (Sparse.atom i)) (env i) :=
  evalSparseRing_atom ringEval env i

private theorem esrB_add {k : Nat} (env : Fin k → BallValue) {p q : Sparse Canonical k} {vp vq : BallValue}
    (hp : ApproxEq (esrB env p) vp) (hq : ApproxEq (esrB env q) vq) :
    ApproxEq (esrB env (p + q)) (add vp vq) :=
  esr_add ringEval env hp hq

private theorem esrB_sub {k : Nat} (env : Fin k → BallValue) {p q : Sparse Canonical k} {vp vq : BallValue}
    (hp : ApproxEq (esrB env p) vp) (hq : ApproxEq (esrB env q) vq) :
    ApproxEq (esrB env (p - q)) (sub vp vq) :=
  esr_sub ringEval env hp hq

private theorem esrB_neg {k : Nat} (env : Fin k → BallValue) {p : Sparse Canonical k} {vp : BallValue}
    (hp : ApproxEq (esrB env p) vp) :
    ApproxEq (esrB env (-p)) (neg vp) :=
  esr_neg ringEval env hp

private theorem esrB_mul {k : Nat} (env : Fin k → BallValue) {p q : Sparse Canonical k} {vp vq : BallValue}
    (hp : ApproxEq (esrB env p) vp) (hq : ApproxEq (esrB env q) vq) :
    ApproxEq (esrB env (p * q)) (mul vp vq) :=
  esr_mul ringEval env hp hq

private theorem esrB_pow {k : Nat} (env : Fin k → BallValue) {p : Sparse Canonical k} {vp : BallValue}
    (hp : ApproxEq (esrB env p) vp) (m : Nat) :
    ApproxEq (esrB env (p ^ m)) (pow vp m) :=
  esr_pow ringEval env hp m

private theorem esrB_mulG {k : Nat} (env : Fin k → BallValue) {p q : Sparse Canonical k} {cp cq : Canonical}
    (hp : ApproxEq (esrB env p) (ofGaussian cp)) (hq : ApproxEq (esrB env q) (ofGaussian cq)) :
    ApproxEq (esrB env (p * q)) (ofGaussian (cp * cq)) :=
  approxEq_trans (esrB_mul env hp hq) (approxEq_symm (ringEval.embedding.ofGaussian_mul cp cq))

private theorem esrB_addG {k : Nat} (env : Fin k → BallValue) {p q : Sparse Canonical k} {cp cq : Canonical}
    (hp : ApproxEq (esrB env p) (ofGaussian cp)) (hq : ApproxEq (esrB env q) (ofGaussian cq)) :
    ApproxEq (esrB env (p + q)) (ofGaussian (cp + cq)) :=
  approxEq_trans (esrB_add env hp hq) (approxEq_symm (ringEval.embedding.ofGaussian_add cp cq))

private theorem esrB_subG {k : Nat} (env : Fin k → BallValue) {p q : Sparse Canonical k} {cp cq : Canonical}
    (hp : ApproxEq (esrB env p) (ofGaussian cp)) (hq : ApproxEq (esrB env q) (ofGaussian cq)) :
    ApproxEq (esrB env (p - q)) (ofGaussian (cp - cq)) :=
  approxEq_trans (esrB_sub env hp hq) (approxEq_symm (ringEval_ofGaussian_sub ringEval cp cq))

private theorem esrB_negG {k : Nat} (env : Fin k → BallValue) {p : Sparse Canonical k} {cp : Canonical}
    (hp : ApproxEq (esrB env p) (ofGaussian cp)) :
    ApproxEq (esrB env (-p)) (ofGaussian (-cp)) :=
  approxEq_trans (esrB_neg env hp) (approxEq_symm (ringEval.embedding.ofGaussian_neg cp))

private theorem esrB_powG {k : Nat} (env : Fin k → BallValue) {p : Sparse Canonical k} {cp : Canonical}
    (hp : ApproxEq (esrB env p) (ofGaussian cp)) (m : Nat) :
    ApproxEq (esrB env (p ^ m)) (ofGaussian (cp ^ m)) :=
  approxEq_trans (esrB_pow env hp m) (approxEq_symm (ringEval.ofGaussian_pow cp m))

private theorem ball_sub_zero (x : BallValue) : ApproxEq (sub x zero) x :=
  approxEq_trans (ringEval.arithmetic.sub_eq_add_neg x zero)
    (approxEq_trans (BallValue.add_congr (approxEq_refl x)
      (approxEq_trans (approxEq_symm (ringEval.embedding.ofGaussian_neg 0))
        (by rw [show (-0 : Canonical) = 0 by decide +kernel]; exact approxEq_refl zero)))
      (ringEval.add_zero x))

private theorem ball_sub_self (x : BallValue) : IsZero (sub x x) :=
  approxEq_trans (ringEval.arithmetic.sub_eq_add_neg x x) (ringEval.add_neg_cancel x)

private theorem esrB_mulZ_left {k : Nat} (env : Fin k → BallValue) {p q : Sparse Canonical k}
    (hp : IsZero (esrB env p)) : IsZero (esrB env (p * q)) :=
  approxEq_trans (esrB_mul env hp (approxEq_refl _)) (ringEval.zero_mul _)

private theorem esrB_mulZ_right {k : Nat} (env : Fin k → BallValue) {p q : Sparse Canonical k}
    (hq : IsZero (esrB env q)) : IsZero (esrB env (p * q)) :=
  approxEq_trans (esrB_mul env (approxEq_refl _) hq) (ringEval.mul_zero _)

private theorem esrB_addZ {k : Nat} (env : Fin k → BallValue) {p q : Sparse Canonical k}
    (hp : IsZero (esrB env p)) (hq : IsZero (esrB env q)) : IsZero (esrB env (p + q)) :=
  approxEq_trans (esrB_add env hp hq) (ringEval.arithmetic.zero_add zero)

private theorem esrB_subZ {k : Nat} (env : Fin k → BallValue) {p q : Sparse Canonical k}
    (hp : IsZero (esrB env p)) (hq : IsZero (esrB env q)) : IsZero (esrB env (p - q)) :=
  approxEq_trans (esrB_sub env hp hq) (ball_sub_zero zero)

private theorem ball_pow_zero_term (c : Canonical) (z : BallValue) :
    ApproxEq (add zero (mul (ofGaussian c) (pow z 0))) (ofGaussian c) :=
  approxEq_trans (ringEval.arithmetic.zero_add _)
    (approxEq_trans (BallValue.mul_congr (approxEq_refl _) (ringEval.arithmetic.pow_zero z)) (ringEval.mul_one _))

private theorem ball_pow_one_term (c : Canonical) (z : BallValue) :
    ApproxEq (mul (ofGaussian c) (pow z 1)) (mul (ofGaussian c) z) :=
  BallValue.mul_congr (approxEq_refl _)
    (approxEq_trans (ringEval.arithmetic.pow_succ z 0)
      (approxEq_trans (BallValue.mul_congr (ringEval.arithmetic.pow_zero z) (approxEq_refl z))
        (ringEval.arithmetic.one_mul z)))

private def envOfList {α : Type*} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => envOfList d xs n

private theorem ball_add4_rearr (x3 x2 x1 x0 : BallValue) :
    ApproxEq (add (add (add x3 x2) x1) x0) (add x3 (add (add x0 x1) x2)) := by
  let e4 : Fin 4 → BallValue := fun i => envOfList x0 [x3, x2, x1] i.val
  let v0 : Sparse Canonical 4 := Sparse.atom ⟨0, by decide⟩
  let v1 : Sparse Canonical 4 := Sparse.atom ⟨1, by decide⟩
  let v2 : Sparse Canonical 4 := Sparse.atom ⟨2, by decide⟩
  let v3 : Sparse Canonical 4 := Sparse.atom ⟨3, by decide⟩
  have hid : ((v0 + v1) + v2) + v3 = v0 + ((v3 + v2) + v1) := by ring1
  have hL := esrB_add e4 (esrB_add e4 (esrB_add e4 (esrB_atom e4 ⟨0, by decide⟩) (esrB_atom e4 ⟨1, by decide⟩))
    (esrB_atom e4 ⟨2, by decide⟩)) (esrB_atom e4 ⟨3, by decide⟩)
  have hR := esrB_add e4 (esrB_atom e4 ⟨0, by decide⟩)
    (esrB_add e4 (esrB_add e4 (esrB_atom e4 ⟨3, by decide⟩) (esrB_atom e4 ⟨2, by decide⟩))
      (esrB_atom e4 ⟨1, by decide⟩))
  exact approxEq_trans (approxEq_symm hL) (approxEq_trans (esrB_eq e4 hid) hR)

private theorem ball_add5_rearr (x4 x3 x2 x1 x0 : BallValue) :
    ApproxEq (add (add (add (add x4 x3) x2) x1) x0) (add x4 (add (add (add x0 x1) x2) x3)) := by
  let e5 : Fin 5 → BallValue := fun i => envOfList x0 [x4, x3, x2, x1] i.val
  let v0 : Sparse Canonical 5 := Sparse.atom ⟨0, by decide⟩
  let v1 : Sparse Canonical 5 := Sparse.atom ⟨1, by decide⟩
  let v2 : Sparse Canonical 5 := Sparse.atom ⟨2, by decide⟩
  let v3 : Sparse Canonical 5 := Sparse.atom ⟨3, by decide⟩
  let v4 : Sparse Canonical 5 := Sparse.atom ⟨4, by decide⟩
  have hid : (((v0 + v1) + v2) + v3) + v4 = v0 + (((v4 + v3) + v2) + v1) := by ring1
  have hL := esrB_add e5 (esrB_add e5 (esrB_add e5 (esrB_add e5 (esrB_atom e5 ⟨0, by decide⟩)
    (esrB_atom e5 ⟨1, by decide⟩)) (esrB_atom e5 ⟨2, by decide⟩)) (esrB_atom e5 ⟨3, by decide⟩))
    (esrB_atom e5 ⟨4, by decide⟩)
  have hR := esrB_add e5 (esrB_atom e5 ⟨0, by decide⟩)
    (esrB_add e5 (esrB_add e5 (esrB_add e5 (esrB_atom e5 ⟨4, by decide⟩) (esrB_atom e5 ⟨3, by decide⟩))
      (esrB_atom e5 ⟨2, by decide⟩)) (esrB_atom e5 ⟨1, by decide⟩))
  exact approxEq_trans (approxEq_symm hL) (approxEq_trans (esrB_eq e5 hid) hR)

private theorem evalGenericMonic_deg2 (a : Fin 2 → Canonical) (z : BallValue) :
    ApproxEq (add (add (pow z 2) (mul (ofGaussian (a ⟨1, by decide⟩)) z)) (ofGaussian (a ⟨0, by decide⟩)))
      (evalGenericMonic ringEval a z) := by
  change ApproxEq _ (add (pow z 2) (add (add zero (mul (ofGaussian (a ⟨0, by decide⟩)) (pow z 0)))
    (mul (ofGaussian (a ⟨1, by decide⟩)) (pow z 1))))
  have hRearr : ApproxEq (add (add (pow z 2) (mul (ofGaussian (a ⟨1, by decide⟩)) z))
      (ofGaussian (a ⟨0, by decide⟩)))
      (add (pow z 2) (add (ofGaussian (a ⟨0, by decide⟩)) (mul (ofGaussian (a ⟨1, by decide⟩)) z))) :=
    approxEq_trans (BallValue.add_assoc _ _ _) (BallValue.add_congr (approxEq_refl _) (BallValue.add_comm _ _))
  exact approxEq_trans hRearr
    (BallValue.add_congr (approxEq_refl _)
      (BallValue.add_congr (approxEq_symm (ball_pow_zero_term _ z)) (approxEq_symm (ball_pow_one_term _ z))))

private theorem evalGenericMonic_deg3 (a : Fin 3 → Canonical) (z : BallValue) :
    ApproxEq (add (add (add (pow z 3) (mul (ofGaussian (a ⟨2, by decide⟩)) (pow z 2)))
      (mul (ofGaussian (a ⟨1, by decide⟩)) z)) (ofGaussian (a ⟨0, by decide⟩)))
      (evalGenericMonic ringEval a z) := by
  change ApproxEq _ (add (pow z 3)
    (add (add (add zero (mul (ofGaussian (a ⟨0, by decide⟩)) (pow z 0)))
      (mul (ofGaussian (a ⟨1, by decide⟩)) (pow z 1)))
      (mul (ofGaussian (a ⟨2, by decide⟩)) (pow z 2))))
  exact approxEq_trans (ball_add4_rearr _ _ _ _)
    (BallValue.add_congr (approxEq_refl _)
      (BallValue.add_congr (BallValue.add_congr (approxEq_symm (ball_pow_zero_term _ z))
        (approxEq_symm (ball_pow_one_term _ z))) (approxEq_refl _)))

private theorem evalGenericMonic_deg4 (a : Fin 4 → Canonical) (z : BallValue) :
    ApproxEq (add (add (add (add (pow z 4) (mul (ofGaussian (a ⟨3, by decide⟩)) (pow z 3)))
      (mul (ofGaussian (a ⟨2, by decide⟩)) (pow z 2)))
      (mul (ofGaussian (a ⟨1, by decide⟩)) z)) (ofGaussian (a ⟨0, by decide⟩)))
      (evalGenericMonic ringEval a z) := by
  change ApproxEq _ (add (pow z 4)
    (add (add (add (add zero (mul (ofGaussian (a ⟨0, by decide⟩)) (pow z 0)))
      (mul (ofGaussian (a ⟨1, by decide⟩)) (pow z 1)))
      (mul (ofGaussian (a ⟨2, by decide⟩)) (pow z 2)))
      (mul (ofGaussian (a ⟨3, by decide⟩)) (pow z 3))))
  exact approxEq_trans (ball_add5_rearr _ _ _ _ _)
    (BallValue.add_congr (approxEq_refl _)
      (BallValue.add_congr (BallValue.add_congr
        (BallValue.add_congr (approxEq_symm (ball_pow_zero_term _ z))
          (approxEq_symm (ball_pow_one_term _ z))) (approxEq_refl _)) (approxEq_refl _)))

attribute [local irreducible] esrB BallValue.ApproxEq BallValue.add BallValue.sub BallValue.neg
  BallValue.mul BallValue.pow BallValue.ofGaussian

private theorem normSqLe_bound (x : BallValue) : NormSqLe x x.bound := by
  intro tol hTol
  refine ⟨1, by decide +kernel, fun e he hle => ?_⟩
  exact (x.normSq_approx_le_bound he hle).trans (by
    calc x.bound = x.bound + 0 := by ring1
    _ ≤ x.bound + tol := add_le_add_direct (le_refl _) hTol.le)

private def existsDthRoot_canonical (d : Nat) (hd : 2 ≤ d) (c : Canonical) :
    { u : BallValue // ApproxEq (pow u d) (ofGaussian c) } :=
  if hc : c = 0 then
    ⟨zero, by
      rw [hc]
      cases d with
      | zero => exact False.elim (Nat.not_succ_le_zero 1 hd)
      | succ k => exact approxEq_trans (ringEval.arithmetic.pow_succ zero k) (ringEval.mul_zero _)⟩
  else
    let tab := allDthRoots d (Nat.le_trans (by decide) hd) (ofGaussian c)
      (normSq_pos hc) (ofGaussian c).one_le_bound
      (BallValue.NormSqGe.ofGaussian c) (normSqLe_bound (ofGaussian c))
    ⟨tab.roots ⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩, tab.pow_eq ⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩⟩

private def existsDthRoot_of_normSqGe (d : Nat) (hd : 2 ≤ d) (v : BallValue)
    {eta : Rational} (hEta : 0 < eta) (hGe : NormSqGe v eta) :
    { u : BallValue // ApproxEq (pow u d) v ∧ NormSqGe u (min 1 eta) } :=
  let tab := allDthRoots d (Nat.le_trans (by decide) hd) v
    hEta v.one_le_bound hGe (normSqLe_bound v)
  let u := tab.roots ⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩
  have hPow : ApproxEq (pow u d) v := tab.pow_eq ⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩
  have hPowGe : NormSqGe (pow u d) eta := BallValue.NormSqGe.congr (approxEq_symm hPow) hGe
  ⟨u, hPow, normSqGe_of_pow_ge (Nat.le_trans (by decide) hd) hEta hPowGe⟩

private theorem ratExpr_const_eval (c : Canonical) {arity : Nat} (env : Fin arity → BallValue) :
    (RatExpr.const c).EvalIn ringEval.toEvalStructure env (ofGaussian c) :=
  .const c _ (approxEq_refl _)

private theorem canonical_mul_ne_zero {a b : Canonical} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  Purelib.Data.Gaussian.Field.mul_ne_zero_direct ha hb

private theorem ofGaussian_inv_cancel {c : Canonical} (hc : c ≠ 0) :
    ApproxEq (mul (ofGaussian c⁻¹) (ofGaussian c)) one := by
  have hEq : c⁻¹ * c = 1 := by
    rw [_root_.mul_comm]; exact Purelib.Data.Gaussian.Basic.Canonical.mul_inv_cancel c hc
  exact approxEq_trans (approxEq_symm (ringEval.embedding.ofGaussian_mul c⁻¹ c)) (by rw [hEq]; exact approxEq_refl one)

/-- Global Zariski-open root representation implies `RepresentsLocalRootBranch` on every ball. -/
theorem representsLocalRootBranch_of_zariski {n h : Nat} (Phi : RadicalFormula n h)
    (E : BasePoly n) (hENz : E ≠ 0)
    (hSolves : ∀ a : Fin n → Canonical, E.eval a ≠ 0 →
      ∃ (u : Fin h → BallValue) (val : BallValue),
        Phi.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u ∧
        Phi.output.EvalIn ringEval.toEvalStructure (combineEnv (fun k => ofGaussian (a k)) u) val ∧
        IsZero (evalGenericMonic ringEval a val))
    (center : Fin n → Canonical) (radius : Rational) :
    RepresentsLocalRootBranch Phi center radius :=
  ⟨E, hENz, fun a _ ha => hSolves a ha⟩

/-! ### Degree 1: Linear formula `z = -a_0` -/

/-- Generic degree-1 radical formula `z = -a_0` (height `0`). -/
@[expose] def linearFormula : RadicalFormula 1 0 where
  tower := .nil
  output := .neg (.var ⟨0, by decide⟩)

/-- `linearFormula` solves `G_1(z, a) = z + a_0 = 0` at every `a : Fin 1 → Canonical`. -/
theorem linearFormula_global_solves (a : Fin 1 → Canonical) :
    ∃ (u : Fin 0 → BallValue) (val : BallValue),
      linearFormula.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u ∧
      linearFormula.output.EvalIn ringEval.toEvalStructure
        (combineEnv (fun k => ofGaussian (a k)) u) val ∧
      IsZero (evalGenericMonic ringEval a val) := by
  let a0 := a ⟨0, by decide⟩
  let val := neg (ofGaussian a0)
  refine ⟨Fin.elim0, val, trivial, ?_, ?_⟩
  · refine .neg ?_ (approxEq_refl _)
    refine .var ⟨0, by decide⟩ _ ?_
    rw [combineEnv_left (fun k => ofGaussian (a k)) Fin.elim0 ⟨0, by decide⟩]
    exact approxEq_refl _
  · change IsZero (add (pow val 1) (add zero (mul (ofGaussian a0) (pow val 0))))
    have hP1 : ApproxEq (pow val 1) val :=
      approxEq_trans (ringEval.arithmetic.pow_succ val 0)
        (approxEq_trans (BallValue.mul_congr (ringEval.arithmetic.pow_zero val) (approxEq_refl val))
          (ringEval.arithmetic.one_mul val))
    exact approxEq_trans (BallValue.add_congr hP1 (ball_pow_zero_term a0 val)) (ringEval.arithmetic.neg_add_cancel _)

/-! ### Degree 2: Quadratic formula `z = (-a_1 + √(a_1^2 - 4 a_0)) / 2` -/

private theorem quadratic_sparse_id :
    let Xa0 : Sparse Canonical 4 := Sparse.atom ⟨0, by decide⟩
    let Xa1 : Sparse Canonical 4 := Sparse.atom ⟨1, by decide⟩
    let Xu0 : Sparse Canonical 4 := Sparse.atom ⟨2, by decide⟩
    let Xz : Sparse Canonical 4 := Sparse.atom ⟨3, by decide⟩
    Sparse.constant (arity := 4) (4 : Canonical) * (Xz ^ 2 + Xa1 * Xz + Xa0) =
      (Sparse.constant 2 * Xz + Xa1 - Xu0) * (Sparse.constant 2 * Xz + Xa1 + Xu0) +
        (Xu0 ^ 2 - (Xa1 ^ 2 - Sparse.constant 4 * Xa0)) := by
  dsimp only
  rw [sparse_const_ofNat 2, sparse_const_ofNat 4]
  ring1

private theorem quadratic_root_zero (a : Fin 2 → Canonical) (u0 val : BallValue)
    (hu0 : ApproxEq (pow u0 2) (ofGaussian (a ⟨1, by decide⟩ * a ⟨1, by decide⟩ - 4 * a ⟨0, by decide⟩)))
    (hTwoVal : ApproxEq (mul (ofGaussian 2) val) (add (neg (ofGaussian (a ⟨1, by decide⟩))) u0)) :
    IsZero (evalGenericMonic ringEval a val) := by
  let a0 := a ⟨0, by decide⟩
  let a1 := a ⟨1, by decide⟩
  let env : Fin 4 → BallValue := fun i => envOfList val [ofGaussian a0, ofGaussian a1, u0] i.val
  let Xa0 : Sparse Canonical 4 := Sparse.atom ⟨0, by decide⟩
  let Xa1 : Sparse Canonical 4 := Sparse.atom ⟨1, by decide⟩
  let Xu0 : Sparse Canonical 4 := Sparse.atom ⟨2, by decide⟩
  let Xz : Sparse Canonical 4 := Sparse.atom ⟨3, by decide⟩
  have hEv := esrB_eq env quadratic_sparse_id
  have hLinZ : IsZero (esrB env (Sparse.constant 2 * Xz + Xa1 - Xu0)) := by
    have s1 := esrB_sub env
      (esrB_add env (esrB_mul env (esrB_const env 2) (esrB_atom env ⟨3, by decide⟩))
        (esrB_atom env ⟨1, by decide⟩))
      (esrB_atom env ⟨2, by decide⟩)
    have s2 : ApproxEq (add (mul (ofGaussian 2) val) (ofGaussian a1)) u0 :=
      approxEq_trans (BallValue.add_congr hTwoVal (approxEq_refl _))
        (approxEq_trans (BallValue.add_comm _ _)
          (approxEq_trans (approxEq_symm (BallValue.add_assoc _ _ _))
            (approxEq_trans (BallValue.add_congr (ringEval.add_neg_cancel _) (approxEq_refl _))
              (ringEval.arithmetic.zero_add _))))
    exact approxEq_trans s1 (approxEq_trans (BallValue.sub_congr s2 (approxEq_refl _)) (ball_sub_self u0))
  have hDiscZ : IsZero (esrB env (Xu0 ^ 2 - (Xa1 ^ 2 - Sparse.constant 4 * Xa0))) := by
    have hD0 := esrB_subG env (esrB_powG env (esrB_atom env ⟨1, by decide⟩) 2)
      (esrB_mulG env (esrB_const env 4) (esrB_atom env ⟨0, by decide⟩))
    have hD : ApproxEq (esrB env (Xa1 ^ 2 - Sparse.constant 4 * Xa0)) (ofGaussian (a1 * a1 - 4 * a0)) := by
      rw [← pow_two a1]; exact hD0
    have hU := approxEq_trans (esrB_pow env (esrB_atom env ⟨2, by decide⟩) 2) hu0
    exact approxEq_trans (esrB_sub env hU hD) (ball_sub_self _)
  have hRHSZ : IsZero (esrB env
      ((Sparse.constant 2 * Xz + Xa1 - Xu0) * (Sparse.constant 2 * Xz + Xa1 + Xu0) +
        (Xu0 ^ 2 - (Xa1 ^ 2 - Sparse.constant 4 * Xa0)))) :=
    esrB_addZ env (esrB_mulZ_left env hLinZ) hDiscZ
  have hPoly := esrB_add env
    (esrB_add env (esrB_pow env (esrB_atom env ⟨3, by decide⟩) 2)
      (esrB_mul env (esrB_atom env ⟨1, by decide⟩) (esrB_atom env ⟨3, by decide⟩)))
    (esrB_atom env ⟨0, by decide⟩)
  have hProd := esrB_mul env (esrB_const env 4) (approxEq_trans hPoly (evalGenericMonic_deg2 a val))
  have hLHSZ : IsZero (mul (ofGaussian 4) (evalGenericMonic ringEval a val)) :=
    approxEq_trans (approxEq_symm hProd) (approxEq_trans hEv hRHSZ)
  exact BallValue.zero_of_mul_zero_of_ne_zero (ringEval.embedding.ofGaussian_ne_zero (by decide :
    (4 : Canonical) ≠ 0)) hLHSZ

/-- Generic degree-2 quadratic formula (height `1`). -/
@[expose] def quadraticFormula : RadicalFormula 2 1 where
  tower := .snoc .nil
    ⟨2, Nat.le_refl 2,
      .sub (.mul (.var ⟨1, by decide⟩) (.var ⟨1, by decide⟩))
        (.mul (.const 4) (.var ⟨0, by decide⟩))⟩
  output := .div (.add (.neg (.var ⟨1, by decide⟩)) (.var ⟨2, by decide⟩)) (.const 2)

/-- `quadraticFormula` solves `G_2(z, a) = z^2 + a_1 z + a_0 = 0` at every `a : Fin 2 → Canonical`. -/
theorem quadraticFormula_global_solves (a : Fin 2 → Canonical) :
    ∃ (u : Fin 1 → BallValue) (val : BallValue),
      quadraticFormula.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u ∧
      quadraticFormula.output.EvalIn ringEval.toEvalStructure
        (combineEnv (fun k => ofGaussian (a k)) u) val ∧
      IsZero (evalGenericMonic ringEval a val) := by
  let a0 := a ⟨0, by decide⟩
  let a1 := a ⟨1, by decide⟩
  let disc : Canonical := a1 * a1 - 4 * a0
  obtain ⟨u0, hu0⟩ := existsDthRoot_canonical 2 (Nat.le_refl 2) disc
  let u : Fin 1 → BallValue := fun _ => u0
  have hTwoNe : (2 : Canonical) ≠ 0 := by decide
  let val : BallValue := mul (add (neg (ofGaussian a1)) u0) (ofGaussian (2 : Canonical)⁻¹)
  have hTwoVal : ApproxEq (mul val (ofGaussian 2)) (add (neg (ofGaussian a1)) u0) :=
    approxEq_trans (BallValue.mul_assoc _ (ofGaussian (2 : Canonical)⁻¹) (ofGaussian 2))
      (approxEq_trans (BallValue.mul_congr (approxEq_refl _) (ofGaussian_inv_cancel hTwoNe)) (ringEval.mul_one _))
  refine ⟨u, val, ?_, ?_, quadratic_root_zero a u0 val hu0 (approxEq_trans (BallValue.mul_comm _ _) hTwoVal)⟩
  · refine ⟨trivial, ofGaussian disc, ?_, hu0⟩
    have hV0 : (RatExpr.var ⟨0, by decide⟩ : RatExpr 2).EvalIn ringEval.toEvalStructure
        (combineEnv (fun k => ofGaussian (a k)) (fun i : Fin 0 => u i.castSucc)) (ofGaussian a0) := by
      refine .var ⟨0, by decide⟩ _ ?_
      rw [combineEnv_left (fun k => ofGaussian (a k)) _ ⟨0, by decide⟩]; exact approxEq_refl _
    have hV1 : (RatExpr.var ⟨1, by decide⟩ : RatExpr 2).EvalIn ringEval.toEvalStructure
        (combineEnv (fun k => ofGaussian (a k)) (fun i : Fin 0 => u i.castSucc)) (ofGaussian a1) := by
      refine .var ⟨1, by decide⟩ _ ?_
      rw [combineEnv_left (fun k => ofGaussian (a k)) _ ⟨1, by decide⟩]; exact approxEq_refl _
    refine .sub (.mul hV1 hV1 (approxEq_refl _)) (.mul (ratExpr_const_eval 4 _) hV0 (approxEq_refl _)) ?_
    exact approxEq_trans (ringEval_ofGaussian_sub ringEval _ _)
      (BallValue.sub_congr (ringEval.embedding.ofGaussian_mul a1 a1) (ringEval.embedding.ofGaussian_mul 4 a0))
  · have hV1 : (RatExpr.var ⟨1, by decide⟩ : RatExpr 3).EvalIn ringEval.toEvalStructure
        (combineEnv (fun k => ofGaussian (a k)) u) (ofGaussian a1) := by
      refine .var ⟨1, by decide⟩ _ ?_
      rw [combineEnv_left (fun k => ofGaussian (a k)) u ⟨1, by decide⟩]; exact approxEq_refl _
    have hU0 : (RatExpr.var ⟨2, by decide⟩ : RatExpr 3).EvalIn ringEval.toEvalStructure
        (combineEnv (fun k => ofGaussian (a k)) u) u0 := by
      refine .var ⟨2, by decide⟩ _ ?_
      have hR := combineEnv_right (fun k => ofGaussian (a k)) u ⟨0, by decide⟩
      exact hR ▸ approxEq_refl u0
    exact .div (.add (.neg hV1 (approxEq_refl _)) hU0 (approxEq_refl _))
      (ratExpr_const_eval 2 _) (ringEval.embedding.ofGaussian_ne_zero hTwoNe) hTwoVal

/-! ### Degree 3: Cardano cubic formula (height `2`) -/

private theorem eq_of_sub_eq_zero_sparse {k : Nat} {a b : Sparse Canonical k} (h : a - b = 0) : a = b := by
  calc a = (a - b) + b := by ring1
  _ = 0 + b := by rw [h]
  _ = b := by ring1

private def cRat (q : Rational) : Canonical := ratToGaussian q

private theorem cardano_w1_sparse_id :
    let Xq : Sparse Canonical 3 := Sparse.atom ⟨0, by decide⟩
    let Xp : Sparse Canonical 3 := Sparse.atom ⟨1, by decide⟩
    let Xu0 : Sparse Canonical 3 := Sparse.atom ⟨2, by decide⟩
    (Sparse.constant (cRat (-(1 / 2))) * Xq + Xu0) *
      (Sparse.constant (cRat (-(1 / 2))) * Xq - Xu0) +
      (Xu0 ^ 2 - (Sparse.constant (cRat (1 / 4)) * Xq ^ 2 + Sparse.constant (cRat (1 / 27)) * Xp ^ 3)) =
      -(Sparse.constant (cRat (1 / 27)) * Xp ^ 3) := by
  dsimp only
  have hSq : Sparse.constant (arity := 3) (cRat (-(1 / 2))) ^ 2 = Sparse.constant (cRat (1 / 4)) := by
    rw [pow_two, ← Sparse.constant_mul]
    exact congrArg Sparse.constant (by decide +kernel : cRat (-(1 / 2)) * cRat (-(1 / 2)) = cRat (1 / 4))
  set Xq : Sparse Canonical 3 := Sparse.atom ⟨0, by decide⟩
  set Xp : Sparse Canonical 3 := Sparse.atom ⟨1, by decide⟩
  set Xu0 : Sparse Canonical 3 := Sparse.atom ⟨2, by decide⟩
  calc (Sparse.constant (cRat (-(1 / 2))) * Xq + Xu0) * (Sparse.constant (cRat (-(1 / 2))) * Xq - Xu0) +
        (Xu0 ^ 2 - (Sparse.constant (cRat (1 / 4)) * Xq ^ 2 + Sparse.constant (cRat (1 / 27)) * Xp ^ 3))
      = (Sparse.constant (cRat (-(1 / 2))) ^ 2 - Sparse.constant (cRat (1 / 4))) * Xq ^ 2 -
          Sparse.constant (cRat (1 / 27)) * Xp ^ 3 := by ring1
  _ = (Sparse.constant (cRat (1 / 4)) - Sparse.constant (cRat (1 / 4))) * Xq ^ 2 -
          Sparse.constant (cRat (1 / 27)) * Xp ^ 3 := by rw [hSq]
  _ = -(Sparse.constant (cRat (1 / 27)) * Xp ^ 3) := by ring1

private theorem cardano_depressed_sparse_id :
    let Xp : Sparse Canonical 5 := Sparse.atom ⟨0, by decide⟩
    let Xq : Sparse Canonical 5 := Sparse.atom ⟨1, by decide⟩
    let Xu0 : Sparse Canonical 5 := Sparse.atom ⟨2, by decide⟩
    let Xu1 : Sparse Canonical 5 := Sparse.atom ⟨3, by decide⟩
    let Xv : Sparse Canonical 5 := Sparse.atom ⟨4, by decide⟩
    let Xy : Sparse Canonical 5 := Xu1 - Xv
    let r1 : Sparse Canonical 5 := Sparse.constant 3 * Xu1 * Xv - Xp
    let r2 : Sparse Canonical 5 := Xu1 ^ 3 - (Sparse.constant (cRat (-(1 / 2))) * Xq + Xu0)
    let r3 : Sparse Canonical 5 := Xu0 ^ 2 -
      (Sparse.constant (cRat (1 / 4)) * Xq ^ 2 + Sparse.constant (cRat (1 / 27)) * Xp ^ 3)
    Sparse.constant (arity := 5) (27 : Canonical) * Xu1 ^ 3 * (Xy ^ 3 + Xp * Xy + Xq) =
      r1 * (Sparse.constant (-27) * Xu1 ^ 4 + Sparse.constant 27 * Xu1 ^ 3 * Xv -
        (Sparse.constant 9 * Xu1 ^ 2 * Xv ^ 2 + Sparse.constant 3 * Xu1 * Xv * Xp + Xp ^ 2)) +
      r2 * (Sparse.constant 27 * (Xu1 ^ 3 + Sparse.constant (cRat (-(1 / 2))) * Xq + Xu0) +
        Sparse.constant 27 * Xq) +
      Sparse.constant 27 * r3 := by
  dsimp only
  have hm27 : Sparse.constant (arity := 5) (-27 : Canonical) = -27 := by
    rw [sparse_const_neg, sparse_const_ofNat 27]
  rw [hm27, sparse_const_ofNat 27, sparse_const_ofNat 9, sparse_const_ofNat 3]
  set Xp : Sparse Canonical 5 := Sparse.atom ⟨0, by decide⟩
  set Xq : Sparse Canonical 5 := Sparse.atom ⟨1, by decide⟩
  set Xu0 : Sparse Canonical 5 := Sparse.atom ⟨2, by decide⟩
  set Xu1 : Sparse Canonical 5 := Sparse.atom ⟨3, by decide⟩
  set Xv : Sparse Canonical 5 := Sparse.atom ⟨4, by decide⟩
  set ch : Sparse Canonical 5 := Sparse.constant (cRat (-(1 / 2)))
  set cq : Sparse Canonical 5 := Sparse.constant (cRat (1 / 4))
  set ct : Sparse Canonical 5 := Sparse.constant (cRat (1 / 27))
  have h27Inv : (27 : Sparse Canonical 5) * ct = 1 := by
    rw [← sparse_const_ofNat 27, ← Sparse.constant_mul]
    exact (congrArg Sparse.constant (by decide +kernel : (27 : Canonical) * cRat (1 / 27) = 1)).trans
      Sparse.constant_one
  have hHalf : (2 : Sparse Canonical 5) * ch = -1 := by
    rw [← sparse_const_ofNat 2, ← Sparse.constant_mul]
    exact (congrArg Sparse.constant (by decide +kernel : (2 : Canonical) * cRat (-(1 / 2)) = -1)).trans
      (by rw [sparse_const_neg, Sparse.constant_one])
  have hQuarter : (4 : Sparse Canonical 5) * cq = 1 := by
    rw [← sparse_const_ofNat 4, ← Sparse.constant_mul]
    exact (congrArg Sparse.constant (by decide +kernel : (4 : Canonical) * cRat (1 / 4) = 1)).trans
      Sparse.constant_one
  have hC1 : 4 * ch ^ 2 = 1 := by
    calc 4 * ch ^ 2 = (2 * ch) ^ 2 := by ring1
    _ = (-1) ^ 2 := by rw [hHalf]
    _ = 1 := by ring1
  have hQ0 : (4 : Sparse Canonical 5) * (ch ^ 2 + ch + cq) = 0 := by
    calc (4 : Sparse Canonical 5) * (ch ^ 2 + ch + cq)
        = 4 * ch ^ 2 + 2 * (2 * ch) + 4 * cq := by ring1
    _ = 1 + 2 * (-1) + 1 := by rw [hC1, hHalf, hQuarter]
    _ = 0 := by ring1
  have hCqEq : ch ^ 2 + ch + cq = 0 := by
    calc ch ^ 2 + ch + cq = (4 * cq) * (ch ^ 2 + ch + cq) := by rw [hQuarter]; ring1
    _ = cq * (4 * (ch ^ 2 + ch + cq)) := by ring1
    _ = cq * 0 := by rw [hQ0]
    _ = 0 := by ring1
  have hDiff : (27 * Xu1 ^ 3 * ((Xu1 - Xv) ^ 3 + Xp * (Xu1 - Xv) + Xq)) -
      ((3 * Xu1 * Xv - Xp) * (-27 * Xu1 ^ 4 + 27 * Xu1 ^ 3 * Xv - (9 * Xu1 ^ 2 * Xv ^ 2 + 3 * Xu1 * Xv * Xp + Xp ^ 2)) +
      (Xu1 ^ 3 - (ch * Xq + Xu0)) * (27 * (Xu1 ^ 3 + ch * Xq + Xu0) + 27 * Xq) +
      27 * (Xu0 ^ 2 - (cq * Xq ^ 2 + ct * Xp ^ 3))) =
      (27 * ct - 1) * Xp ^ 3 + 27 * (2 * ch + 1) * Xq * Xu0 +
      27 * (ch ^ 2 + ch + cq) * Xq ^ 2 := by ring1
  exact eq_of_sub_eq_zero_sparse (by rw [hDiff, h27Inv, hHalf, hCqEq]; ring1)

private theorem cardano_undepress_sparse_id :
    let Xa0 : Sparse Canonical 4 := Sparse.atom ⟨0, by decide⟩
    let Xa1 : Sparse Canonical 4 := Sparse.atom ⟨1, by decide⟩
    let Xa2 : Sparse Canonical 4 := Sparse.atom ⟨2, by decide⟩
    let Xy : Sparse Canonical 4 := Sparse.atom ⟨3, by decide⟩
    let Xz : Sparse Canonical 4 := Xy - Sparse.constant (cRat (1 / 3)) * Xa2
    let Xp : Sparse Canonical 4 := Xa1 - Sparse.constant (cRat (1 / 3)) * Xa2 ^ 2
    let Xq : Sparse Canonical 4 := Sparse.constant (cRat (2 / 27)) * Xa2 ^ 3 -
      Sparse.constant (cRat (1 / 3)) * Xa2 * Xa1 + Xa0
    Xz ^ 3 + Xa2 * Xz ^ 2 + Xa1 * Xz + Xa0 = Xy ^ 3 + Xp * Xy + Xq := by
  dsimp only
  set t : Sparse Canonical 4 := Sparse.constant (cRat (1 / 3))
  have h3t : (3 : Sparse Canonical 4) * t = 1 := by
    rw [← sparse_const_ofNat 3, ← Sparse.constant_mul]
    exact (congrArg Sparse.constant (by decide +kernel : (3 : Canonical) * cRat (1 / 3) = 1)).trans
      Sparse.constant_one
  have h227 : Sparse.constant (arity := 4) (cRat (2 / 27)) = 2 * t ^ 3 := by
    rw [← sparse_const_ofNat 2, pow_succ, pow_two, ← Sparse.constant_mul,
      ← Sparse.constant_mul, ← Sparse.constant_mul]
    exact congrArg Sparse.constant
      (by decide +kernel : cRat (2 / 27) = 2 * (cRat (1 / 3) * cRat (1 / 3) * cRat (1 / 3)))
  rw [h227]
  set Xa0 : Sparse Canonical 4 := Sparse.atom ⟨0, by decide⟩
  set Xa1 : Sparse Canonical 4 := Sparse.atom ⟨1, by decide⟩
  set Xa2 : Sparse Canonical 4 := Sparse.atom ⟨2, by decide⟩
  set Xy : Sparse Canonical 4 := Sparse.atom ⟨3, by decide⟩
  have hDiff : (Xy - t * Xa2) ^ 3 + Xa2 * (Xy - t * Xa2) ^ 2 + Xa1 * (Xy - t * Xa2) + Xa0 -
      (Xy ^ 3 + (Xa1 - t * Xa2 ^ 2) * Xy + (2 * t ^ 3 * Xa2 ^ 3 - t * Xa2 * Xa1 + Xa0)) =
      (1 - 3 * t) * (Xa2 * Xy ^ 2 - t * Xa2 ^ 2 * Xy + t ^ 2 * Xa2 ^ 3) := by ring1
  exact eq_of_sub_eq_zero_sparse (by rw [hDiff, h3t]; ring1)

private theorem cardano_w1_prod (p q : Canonical) (u0 : BallValue)
    (hu0 : ApproxEq (pow u0 2) (ofGaussian (cRat (1 / 4) * q ^ 2 + cRat (1 / 27) * p ^ 3))) :
    ApproxEq (mul (add (mul (ofGaussian (cRat (-(1 / 2)))) (ofGaussian q)) u0)
      (sub (mul (ofGaussian (cRat (-(1 / 2)))) (ofGaussian q)) u0))
      (ofGaussian (-(cRat (1 / 27) * p ^ 3))) := by
  let env2 : Fin 3 → BallValue := fun i => envOfList u0 [ofGaussian q, ofGaussian p] i.val
  let Xq : Sparse Canonical 3 := Sparse.atom ⟨0, by decide⟩
  let Xp : Sparse Canonical 3 := Sparse.atom ⟨1, by decide⟩
  let Xu0 : Sparse Canonical 3 := Sparse.atom ⟨2, by decide⟩
  have hEv := esrB_eq env2 cardano_w1_sparse_id
  have hL1 := esrB_mul env2
    (esrB_add env2 (esrB_mul env2 (esrB_const env2 (cRat (-(1 / 2)))) (esrB_atom env2 ⟨0, by decide⟩))
      (esrB_atom env2 ⟨2, by decide⟩))
    (esrB_sub env2 (esrB_mul env2 (esrB_const env2 (cRat (-(1 / 2)))) (esrB_atom env2 ⟨0, by decide⟩))
      (esrB_atom env2 ⟨2, by decide⟩))
  have hDelta := esrB_addG env2
    (esrB_mulG env2 (esrB_const env2 (cRat (1 / 4))) (esrB_powG env2 (esrB_atom env2 ⟨0, by decide⟩) 2))
    (esrB_mulG env2 (esrB_const env2 (cRat (1 / 27))) (esrB_powG env2 (esrB_atom env2 ⟨1, by decide⟩) 3))
  have hL2 : IsZero (esrB env2
      (Xu0 ^ 2 - (Sparse.constant (cRat (1 / 4)) * Xq ^ 2 + Sparse.constant (cRat (1 / 27)) * Xp ^ 3))) :=
    approxEq_trans (esrB_sub env2 (approxEq_trans (esrB_pow env2 (esrB_atom env2 ⟨2, by decide⟩) 2) hu0) hDelta)
      (ball_sub_self _)
  have hR := esrB_negG env2
    (esrB_mulG env2 (esrB_const env2 (cRat (1 / 27))) (esrB_powG env2 (esrB_atom env2 ⟨1, by decide⟩) 3))
  have hSum := approxEq_trans (esrB_add env2 hL1 hL2) (ringEval.add_zero _)
  exact approxEq_trans (approxEq_symm hSum) (approxEq_trans hEv hR)

private theorem cardano_depressed_zero (p q : Canonical) (u0 u1 vTerm : BallValue)
    (hu0 : ApproxEq (pow u0 2) (ofGaussian (cRat (1 / 4) * q ^ 2 + cRat (1 / 27) * p ^ 3)))
    (hu1 : ApproxEq (pow u1 3) (add (mul (ofGaussian (cRat (-(1 / 2)))) (ofGaussian q)) u0))
    (hu1Nz : ¬ IsZero u1)
    (hV3 : ApproxEq (mul (mul (ofGaussian 3) u1) vTerm) (ofGaussian p)) :
    IsZero (add (add (pow (sub u1 vTerm) 3) (mul (ofGaussian p) (sub u1 vTerm))) (ofGaussian q)) := by
  let env5 : Fin 5 → BallValue := fun i =>
    envOfList vTerm [ofGaussian p, ofGaussian q, u0, u1] i.val
  let Xp : Sparse Canonical 5 := Sparse.atom ⟨0, by decide⟩
  let Xq : Sparse Canonical 5 := Sparse.atom ⟨1, by decide⟩
  let Xu0 : Sparse Canonical 5 := Sparse.atom ⟨2, by decide⟩
  let Xu1 : Sparse Canonical 5 := Sparse.atom ⟨3, by decide⟩
  let Xv : Sparse Canonical 5 := Sparse.atom ⟨4, by decide⟩
  let Xy : Sparse Canonical 5 := Xu1 - Xv
  have hEv := esrB_eq env5 cardano_depressed_sparse_id
  have hr1Z : IsZero (esrB env5 (Sparse.constant 3 * Xu1 * Xv - Xp)) :=
    approxEq_trans (esrB_sub env5
      (approxEq_trans (esrB_mul env5 (esrB_mul env5 (esrB_const env5 3) (esrB_atom env5 ⟨3, by decide⟩))
        (esrB_atom env5 ⟨4, by decide⟩)) hV3)
      (esrB_atom env5 ⟨0, by decide⟩)) (ball_sub_self _)
  have hr2Z : IsZero (esrB env5 (Xu1 ^ 3 - (Sparse.constant (cRat (-(1 / 2))) * Xq + Xu0))) :=
    approxEq_trans (esrB_sub env5
      (approxEq_trans (esrB_pow env5 (esrB_atom env5 ⟨3, by decide⟩) 3) hu1)
      (esrB_add env5 (esrB_mul env5 (esrB_const env5 (cRat (-(1 / 2)))) (esrB_atom env5 ⟨1, by decide⟩))
        (esrB_atom env5 ⟨2, by decide⟩)))
      (ball_sub_self _)
  have hDelta := esrB_addG env5
    (esrB_mulG env5 (esrB_const env5 (cRat (1 / 4))) (esrB_powG env5 (esrB_atom env5 ⟨1, by decide⟩) 2))
    (esrB_mulG env5 (esrB_const env5 (cRat (1 / 27))) (esrB_powG env5 (esrB_atom env5 ⟨0, by decide⟩) 3))
  have hr3Z : IsZero (esrB env5
      (Xu0 ^ 2 - (Sparse.constant (cRat (1 / 4)) * Xq ^ 2 + Sparse.constant (cRat (1 / 27)) * Xp ^ 3))) :=
    approxEq_trans (esrB_sub env5 (approxEq_trans (esrB_pow env5 (esrB_atom env5 ⟨2, by decide⟩) 2) hu0) hDelta)
      (ball_sub_self _)
  have hYEv := esrB_sub env5 (esrB_atom env5 ⟨3, by decide⟩) (esrB_atom env5 ⟨4, by decide⟩)
  have hLHS := esrB_mul env5
    (esrB_mul env5 (esrB_const env5 27) (esrB_pow env5 (esrB_atom env5 ⟨3, by decide⟩) 3))
    (esrB_add env5 (esrB_add env5 (esrB_pow env5 hYEv 3)
      (esrB_mul env5 (esrB_atom env5 ⟨0, by decide⟩) hYEv)) (esrB_atom env5 ⟨1, by decide⟩))
  have hProdZ := approxEq_trans (approxEq_symm hLHS)
    (approxEq_trans hEv (esrB_addZ env5
      (esrB_addZ env5 (esrB_mulZ_left env5 hr1Z) (esrB_mulZ_left env5 hr2Z))
      (esrB_mulZ_right env5 hr3Z)))
  have hFacNz : ¬ IsZero (mul (ofGaussian 27) (pow u1 3)) :=
    ringEval.mul_ne_zero (ringEval.embedding.ofGaussian_ne_zero (by decide : (27 : Canonical) ≠ 0))
      (ringEval.pow_ne_zero hu1Nz 3)
  exact BallValue.zero_of_mul_zero_of_ne_zero hFacNz hProdZ

private theorem cardano_undepress_zero (a : Fin 3 → Canonical) (y : BallValue)
    (hDep : IsZero (add (add (pow y 3) (mul (ofGaussian (a ⟨1, by decide⟩ - cRat (1 / 3) * a ⟨2, by decide⟩ ^ 2)) y))
      (ofGaussian (cRat (2 / 27) * a ⟨2, by decide⟩ ^ 3 - cRat (1 / 3) * a ⟨2, by decide⟩ * a ⟨1, by decide⟩ +
        a ⟨0, by decide⟩)))) :
    IsZero (evalGenericMonic ringEval a (sub y (mul (ofGaussian (cRat (1 / 3))) (ofGaussian (a ⟨2, by decide⟩))))) := by
  let a0 := a ⟨0, by decide⟩
  let a1 := a ⟨1, by decide⟩
  let a2 := a ⟨2, by decide⟩
  let val := sub y (mul (ofGaussian (cRat (1 / 3))) (ofGaussian a2))
  let env4 : Fin 4 → BallValue := fun i =>
    envOfList y [ofGaussian a0, ofGaussian a1, ofGaussian a2] i.val
  have hEv := esrB_eq env4 cardano_undepress_sparse_id
  have hZ := esrB_sub env4 (esrB_atom env4 ⟨3, by decide⟩)
    (esrB_mul env4 (esrB_const env4 (cRat (1 / 3))) (esrB_atom env4 ⟨2, by decide⟩))
  have hP := esrB_subG env4 (esrB_atom env4 ⟨1, by decide⟩)
    (esrB_mulG env4 (esrB_const env4 (cRat (1 / 3))) (esrB_powG env4 (esrB_atom env4 ⟨2, by decide⟩) 2))
  have hQ := esrB_addG env4
    (esrB_subG env4
      (esrB_mulG env4 (esrB_const env4 (cRat (2 / 27))) (esrB_powG env4 (esrB_atom env4 ⟨2, by decide⟩) 3))
      (esrB_mulG env4 (esrB_mulG env4 (esrB_const env4 (cRat (1 / 3))) (esrB_atom env4 ⟨2, by decide⟩))
        (esrB_atom env4 ⟨1, by decide⟩)))
    (esrB_atom env4 ⟨0, by decide⟩)
  have hRHS := esrB_add env4 (esrB_add env4 (esrB_pow env4 (esrB_atom env4 ⟨3, by decide⟩) 3)
    (esrB_mul env4 hP (esrB_atom env4 ⟨3, by decide⟩))) hQ
  have hLHS := esrB_add env4
    (esrB_add env4
      (esrB_add env4 (esrB_pow env4 hZ 3) (esrB_mul env4 (esrB_atom env4 ⟨2, by decide⟩) (esrB_pow env4 hZ 2)))
      (esrB_mul env4 (esrB_atom env4 ⟨1, by decide⟩) hZ))
    (esrB_atom env4 ⟨0, by decide⟩)
  have hG3 := approxEq_trans hLHS (evalGenericMonic_deg3 a val)
  exact approxEq_trans (approxEq_symm hG3) (approxEq_trans hEv (approxEq_trans hRHS hDep))

private def cardanoPExpr : RatExpr 3 :=
  .sub (.var ⟨1, by decide⟩)
    (.mul (.const (cRat (1 / 3))) (.mul (.var ⟨2, by decide⟩) (.var ⟨2, by decide⟩)))

private def cardanoQExpr : RatExpr 3 :=
  .add (.sub
    (.mul (.const (cRat (2 / 27))) (.mul (.var ⟨2, by decide⟩) (.mul (.var ⟨2, by decide⟩) (.var ⟨2, by decide⟩))))
    (.mul (.const (cRat (1 / 3))) (.mul (.var ⟨2, by decide⟩) (.var ⟨1, by decide⟩))))
    (.var ⟨0, by decide⟩)

/-- Generic degree-3 Cardano radical formula (height `2`):
`u_0^2 = q^2 / 4 + p^3 / 27`, `u_1^3 = -q / 2 + u_0`, `z = u_1 - p / (3 u_1) - a_2 / 3`. -/
def cardanoFormula : RadicalFormula 3 2 where
  tower :=
    .snoc
      (.snoc .nil
        ⟨2, Nat.le_refl 2,
          .add (.mul (.const (cRat (1 / 4))) (.mul cardanoQExpr cardanoQExpr))
            (.mul (.const (cRat (1 / 27))) (.mul cardanoPExpr (.mul cardanoPExpr cardanoPExpr)))⟩)
      ⟨3, by decide,
        .add (.mul (.const (cRat (-(1 / 2)))) (RatExpr.liftArity (by decide : 3 ≤ 4) cardanoQExpr))
          (.var ⟨3, by decide⟩)⟩
  output :=
    .sub
      (.sub (.var ⟨4, by decide⟩)
        (.div (RatExpr.liftArity (by decide : 3 ≤ 5) cardanoPExpr)
          (.mul (.const 3) (.var ⟨4, by decide⟩))))
      (.mul (.const (cRat (1 / 3))) (.var ⟨2, by decide⟩))

/-- Nonzero exceptional locus `E_3(a) = 3 a_1 - a_2^2` (equivalent to depressed `p ≠ 0`) for Cardano. -/
@[expose] def cardanoExceptional : BasePoly 3 :=
  Sparse.constant 3 * Sparse.atom ⟨1, by decide⟩ - Sparse.atom ⟨2, by decide⟩ ^ 2

theorem cardanoExceptional_ne_zero : cardanoExceptional ≠ 0 := by
  intro h
  have hEv := congrArg (Sparse.eval (fun i : Fin 3 => if i.val = 1 then (1 : Canonical) else 0)) h
  have hL : cardanoExceptional.eval (fun i : Fin 3 => if i.val = 1 then (1 : Canonical) else 0) = 3 := by
    unfold cardanoExceptional
    rw [basePoly_eval_sub, basePoly_eval_mul, Sparse.eval_constant, Sparse.eval_atom,
      basePoly_eval_pow, Sparse.eval_atom]
    decide +kernel
  rw [hL, basePoly_eval_zero] at hEv
  exact (by decide : (3 : Canonical) ≠ 0) hEv

private theorem eval_cardanoPExpr {m : Nat} (hm : 3 ≤ m) (a : Fin 3 → Canonical) (env : Fin m → BallValue)
    (hAg : ∀ k : Fin 3, ApproxEq (env ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩) (ofGaussian (a k))) :
    (RatExpr.liftArity hm cardanoPExpr).EvalIn ringEval.toEvalStructure env
      (ofGaussian (a ⟨1, by decide⟩ - cRat (1 / 3) * a ⟨2, by decide⟩ ^ 2)) := by
  have hV : ∀ k : Fin 3, (RatExpr.var ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩ : RatExpr m).EvalIn
      ringEval.toEvalStructure env (ofGaussian (a k)) := fun k => .var _ _ (approxEq_symm (hAg k))
  unfold cardanoPExpr RatExpr.liftArity
  refine .sub (hV ⟨1, by decide⟩)
    (.mul (ratExpr_const_eval _ _) (.mul (hV ⟨2, by decide⟩) (hV ⟨2, by decide⟩) (approxEq_refl _))
      (approxEq_refl _)) ?_
  rw [pow_two]
  exact approxEq_trans (ringEval_ofGaussian_sub ringEval _ _)
    (BallValue.sub_congr (approxEq_refl _)
      (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
        (BallValue.mul_congr (approxEq_refl _) (ringEval.embedding.ofGaussian_mul _ _))))

private theorem eval_cardanoQExpr {m : Nat} (hm : 3 ≤ m) (a : Fin 3 → Canonical) (env : Fin m → BallValue)
    (hAg : ∀ k : Fin 3, ApproxEq (env ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩) (ofGaussian (a k))) :
    (RatExpr.liftArity hm cardanoQExpr).EvalIn ringEval.toEvalStructure env
      (ofGaussian (cRat (2 / 27) * a ⟨2, by decide⟩ ^ 3 -
        cRat (1 / 3) * a ⟨2, by decide⟩ * a ⟨1, by decide⟩ + a ⟨0, by decide⟩)) := by
  have hV : ∀ k : Fin 3, (RatExpr.var ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩ : RatExpr m).EvalIn
      ringEval.toEvalStructure env (ofGaussian (a k)) := fun k => .var _ _ (approxEq_symm (hAg k))
  unfold cardanoQExpr RatExpr.liftArity
  refine .add (.sub
    (.mul (ratExpr_const_eval _ _)
      (.mul (hV ⟨2, by decide⟩) (.mul (hV ⟨2, by decide⟩) (hV ⟨2, by decide⟩) (approxEq_refl _))
        (approxEq_refl _)) (approxEq_refl _))
    (.mul (ratExpr_const_eval _ _)
      (.mul (hV ⟨2, by decide⟩) (hV ⟨1, by decide⟩) (approxEq_refl _)) (approxEq_refl _))
    (approxEq_refl _))
    (hV ⟨0, by decide⟩) ?_
  have hCu : a ⟨2, by decide⟩ ^ 3 = a ⟨2, by decide⟩ * (a ⟨2, by decide⟩ * a ⟨2, by decide⟩) := by ring1
  have hAssoc : cRat (1 / 3) * a ⟨2, by decide⟩ * a ⟨1, by decide⟩ =
      cRat (1 / 3) * (a ⟨2, by decide⟩ * a ⟨1, by decide⟩) := by ring1
  rw [hCu, hAssoc]
  exact approxEq_trans (ringEval.embedding.ofGaussian_add _ _)
    (BallValue.add_congr
      (approxEq_trans (ringEval_ofGaussian_sub ringEval _ _)
        (BallValue.sub_congr
          (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
            (BallValue.mul_congr (approxEq_refl _)
              (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
                (BallValue.mul_congr (approxEq_refl _) (ringEval.embedding.ofGaussian_mul _ _)))))
          (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
            (BallValue.mul_congr (approxEq_refl _) (ringEval.embedding.ofGaussian_mul _ _)))))
      (approxEq_refl _))

private theorem ratExpr_liftArity_refl {k : Nat} (e : RatExpr k) :
    RatExpr.liftArity (Nat.le_refl k) e = e := by
  induction e with
  | const _ => rfl
  | var _ => rfl
  | add _ _ ih1 ih2 => unfold RatExpr.liftArity; rw [ih1, ih2]
  | neg _ ih => unfold RatExpr.liftArity; rw [ih]
  | sub _ _ ih1 ih2 => unfold RatExpr.liftArity; rw [ih1, ih2]
  | mul _ _ ih1 ih2 => unfold RatExpr.liftArity; rw [ih1, ih2]
  | div _ _ ih1 ih2 => unfold RatExpr.liftArity; rw [ih1, ih2]

/-- `cardanoFormula` solves `G_3(z, a) = z^3 + a_2 z^2 + a_1 z + a_0 = 0` at every
`a : Fin 3 → Canonical` with `cardanoExceptional.eval a ≠ 0`. -/
theorem cardanoFormula_global_solves (a : Fin 3 → Canonical)
    (ha : cardanoExceptional.eval a ≠ 0) :
    ∃ (u : Fin 2 → BallValue) (val : BallValue),
      cardanoFormula.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u ∧
      cardanoFormula.output.EvalIn ringEval.toEvalStructure
        (combineEnv (fun k => ofGaussian (a k)) u) val ∧
      IsZero (evalGenericMonic ringEval a val) := by
  let a0 := a ⟨0, by decide⟩
  let a1 := a ⟨1, by decide⟩
  let a2 := a ⟨2, by decide⟩
  let p : Canonical := a1 - cRat (1 / 3) * a2 ^ 2
  let q : Canonical := cRat (2 / 27) * a2 ^ 3 - cRat (1 / 3) * a2 * a1 + a0
  have hpNe : p ≠ 0 := by
    intro hp0; apply ha; unfold cardanoExceptional
    rw [basePoly_eval_sub, basePoly_eval_mul, Sparse.eval_constant, Sparse.eval_atom,
      basePoly_eval_pow, Sparse.eval_atom]
    have h3p : (3 : Canonical) * p = 3 * a1 - a2 ^ 2 := by
      dsimp only [p, cRat]
      have h3 : (3 : Canonical) * ratToGaussian (1 / 3) = 1 := by decide +kernel
      calc (3 : Canonical) * (a1 - ratToGaussian (1 / 3) * a2 ^ 2)
          = 3 * a1 - (3 * ratToGaussian (1 / 3)) * a2 ^ 2 := by ring1
      _ = 3 * a1 - 1 * a2 ^ 2 := by rw [h3]
      _ = 3 * a1 - a2 ^ 2 := by ring1
    rw [← h3p, hp0, mul_zero]
  let delta : Canonical := cRat (1 / 4) * q ^ 2 + cRat (1 / 27) * p ^ 3
  obtain ⟨u0, hu0⟩ := existsDthRoot_canonical 2 (Nat.le_refl 2) delta
  let w1 : BallValue := add (mul (ofGaussian (cRat (-(1 / 2)))) (ofGaussian q)) u0
  let w1Conj : BallValue := sub (mul (ofGaussian (cRat (-(1 / 2)))) (ofGaussian q)) u0
  let negP3 : Canonical := -(cRat (1 / 27) * p ^ 3)
  have hNegP3Ne : negP3 ≠ 0 := by
    dsimp only [negP3, cRat]
    intro h0
    have h1 : ratToGaussian (1 / 27) * p ^ 3 = 0 := by
      calc ratToGaussian (1 / 27) * p ^ 3 = -(-(ratToGaussian (1 / 27) * p ^ 3)) := by ring1
      _ = -0 := by rw [h0]
      _ = 0 := by ring1
    have hCu : p ^ 3 = p * (p * p) := by ring1
    rw [hCu] at h1
    exact canonical_mul_ne_zero (by decide : ratToGaussian (1 / 27) ≠ 0)
      (canonical_mul_ne_zero hpNe (canonical_mul_ne_zero hpNe hpNe)) h1
  have hW1Prod : ApproxEq (mul w1 w1Conj) (ofGaussian negP3) := cardano_w1_prod p q u0 hu0
  have hW1Ge : NormSqGe w1 (normSq negP3 / w1Conj.bound) :=
    normSqGe_of_mul_eqv_ofGaussian hW1Prod (normSqLe_bound w1Conj) w1Conj.bound_pos
  have hEta1Pos : 0 < normSq negP3 / w1Conj.bound := div_pos_direct (normSq_pos hNegP3Ne) w1Conj.bound_pos
  obtain ⟨u1, hu1Pow, hu1Ge⟩ := existsDthRoot_of_normSqGe 3 (by decide) w1 hEta1Pos hW1Ge
  have hEtaU1Pos : 0 < min 1 (normSq negP3 / w1Conj.bound) := rat_lt_min (by decide +kernel) hEta1Pos
  have hu1Nz : ¬ IsZero u1 := not_isZero_of_normSqGe hEtaU1Pos hu1Ge
  let u1Inv : BallValue := inv u1 hEtaU1Pos hu1Ge
  have hU1Inv : ApproxEq (mul u1 u1Inv) one := mul_inv_cancel_ball u1 hEtaU1Pos hu1Ge
  let vTerm : BallValue := mul (ofGaussian (p * cRat (1 / 3))) u1Inv
  let y : BallValue := sub u1 vTerm
  let val : BallValue := sub y (mul (ofGaussian (cRat (1 / 3))) (ofGaussian a2))
  let u : Fin 2 → BallValue := fun i => if i.val = 0 then u0 else u1
  have hV3 : ApproxEq (mul (mul (ofGaussian 3) u1) vTerm) (ofGaussian p) := by
    have h3Third : (3 : Canonical) * (p * cRat (1 / 3)) = p := by
      dsimp only [cRat]
      have h3 : (3 : Canonical) * ratToGaussian (1 / 3) = 1 := by decide +kernel
      calc (3 : Canonical) * (p * ratToGaussian (1 / 3)) = (3 * ratToGaussian (1 / 3)) * p := by ring1
      _ = 1 * p := by rw [h3]
      _ = p := by ring1
    have s1 : ApproxEq (mul u1 vTerm) (ofGaussian (p * cRat (1 / 3))) :=
      approxEq_trans (approxEq_symm (BallValue.mul_assoc _ _ _))
        (approxEq_trans (BallValue.mul_congr (BallValue.mul_comm _ _) (approxEq_refl _))
          (approxEq_trans (BallValue.mul_assoc _ _ _)
            (approxEq_trans (BallValue.mul_congr (approxEq_refl _) hU1Inv) (ringEval.mul_one _))))
    exact approxEq_trans (BallValue.mul_assoc _ _ _)
      (approxEq_trans (BallValue.mul_congr (approxEq_refl _) s1)
        (approxEq_trans (approxEq_symm (ringEval.embedding.ofGaussian_mul _ _))
          (by rw [h3Third]; exact approxEq_refl _)))
  refine ⟨u, val, ?_, ?_,
    cardano_undepress_zero a y (cardano_depressed_zero p q u0 u1 vTerm hu0 hu1Pow hu1Nz hV3)⟩
  · refine ⟨⟨trivial, ofGaussian delta, ?_, hu0⟩, w1, ?_, hu1Pow⟩
    · have hAg : ∀ k : Fin 3, ApproxEq (combineEnv (fun j => ofGaussian (a j))
          (fun i : Fin 0 => (fun j : Fin 1 => u j.castSucc) i.castSucc) k) (ofGaussian (a k)) := fun k => by
        rw [combineEnv_left (fun j => ofGaussian (a j)) _ k]; exact approxEq_refl _
      have hP0 := eval_cardanoPExpr (Nat.le_refl 3) a _ hAg; rw [ratExpr_liftArity_refl] at hP0
      have hQ0 := eval_cardanoQExpr (Nat.le_refl 3) a _ hAg; rw [ratExpr_liftArity_refl] at hQ0
      refine .add (.mul (ratExpr_const_eval _ _) (.mul hQ0 hQ0 (approxEq_refl _)) (approxEq_refl _))
        (.mul (ratExpr_const_eval _ _) (.mul hP0 (.mul hP0 hP0 (approxEq_refl _)) (approxEq_refl _))
          (approxEq_refl _)) ?_
      have hQ2 : q ^ 2 = q * q := pow_two q
      have hP3 : p ^ 3 = p * (p * p) := by ring1
      dsimp only [delta]; rw [hQ2, hP3]
      exact approxEq_trans (ringEval.embedding.ofGaussian_add _ _)
        (BallValue.add_congr
          (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
            (BallValue.mul_congr (approxEq_refl _) (ringEval.embedding.ofGaussian_mul _ _)))
          (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
            (BallValue.mul_congr (approxEq_refl _)
              (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
                (BallValue.mul_congr (approxEq_refl _) (ringEval.embedding.ofGaussian_mul _ _))))))
    · have hAg : ∀ k : Fin 3, ApproxEq (combineEnv (fun j => ofGaussian (a j))
          (fun i : Fin 1 => u i.castSucc) ⟨k.val, Nat.lt_of_lt_of_le k.isLt (by decide)⟩)
          (ofGaussian (a k)) := fun k => by
        rw [combineEnv_left (fun j => ofGaussian (a j)) _ k]; exact approxEq_refl _
      have hQ1 := eval_cardanoQExpr (by decide : 3 ≤ 4) a _ hAg
      have hU0 : (RatExpr.var ⟨3, by decide⟩ : RatExpr 4).EvalIn ringEval.toEvalStructure
          (combineEnv (fun j => ofGaussian (a j)) (fun i : Fin 1 => u i.castSucc)) u0 := by
        refine .var ⟨3, by decide⟩ _ ?_
        have hR := combineEnv_right (fun j => ofGaussian (a j)) (fun i : Fin 1 => u i.castSucc) ⟨0, by decide⟩
        exact hR ▸ approxEq_refl u0
      exact .add (.mul (ratExpr_const_eval _ _) hQ1 (approxEq_refl _)) hU0 (approxEq_refl _)
  · have hAg : ∀ k : Fin 3, ApproxEq (combineEnv (fun j => ofGaussian (a j)) u
        ⟨k.val, Nat.lt_of_lt_of_le k.isLt (by decide)⟩) (ofGaussian (a k)) := fun k => by
      rw [combineEnv_left (fun j => ofGaussian (a j)) u k]; exact approxEq_refl _
    have hP2 := eval_cardanoPExpr (by decide : 3 ≤ 5) a _ hAg
    have hU1 : (RatExpr.var ⟨4, by decide⟩ : RatExpr 5).EvalIn ringEval.toEvalStructure
        (combineEnv (fun j => ofGaussian (a j)) u) u1 := by
      refine .var ⟨4, by decide⟩ _ ?_
      have hR := combineEnv_right (fun j => ofGaussian (a j)) u ⟨1, by decide⟩
      exact hR ▸ approxEq_refl u1
    have hA2 : (RatExpr.var ⟨2, by decide⟩ : RatExpr 5).EvalIn ringEval.toEvalStructure
        (combineEnv (fun j => ofGaussian (a j)) u) (ofGaussian a2) :=
      .var ⟨2, by decide⟩ _ (approxEq_symm (hAg ⟨2, by decide⟩))
    have hDenNz : ¬ IsZero (mul (ofGaussian 3) u1) :=
      ringEval.mul_ne_zero (ringEval.embedding.ofGaussian_ne_zero (by decide : (3 : Canonical) ≠ 0)) hu1Nz
    exact .sub (.sub hU1 (.div hP2 (.mul (ratExpr_const_eval 3 _) hU1 (approxEq_refl _)) hDenNz
      (approxEq_trans (BallValue.mul_comm _ _) hV3)) (approxEq_refl _))
      (.mul (ratExpr_const_eval _ _) hA2 (approxEq_refl _)) (approxEq_refl _)

/-! ### Degree 4: Ferrari quartic formula (height `4`) -/

private def ferrariPExpr : RatExpr 4 :=
  .sub (.var ⟨2, by decide⟩)
    (.mul (.const (cRat (3 / 8))) (.mul (.var ⟨3, by decide⟩) (.var ⟨3, by decide⟩)))

private def ferrariQExpr : RatExpr 4 :=
  .add (.sub
    (.mul (.const (cRat (1 / 8))) (.mul (.var ⟨3, by decide⟩) (.mul (.var ⟨3, by decide⟩) (.var ⟨3, by decide⟩))))
    (.mul (.const (cRat (1 / 2))) (.mul (.var ⟨3, by decide⟩) (.var ⟨2, by decide⟩))))
    (.var ⟨1, by decide⟩)

private def ferrariRExpr : RatExpr 4 :=
  .add (.sub (.add
    (.mul (.const (cRat (-(3 / 256))))
      (.mul (.var ⟨3, by decide⟩) (.mul (.var ⟨3, by decide⟩) (.mul (.var ⟨3, by decide⟩) (.var ⟨3, by decide⟩)))))
    (.mul (.const (cRat (1 / 16))) (.mul (.var ⟨3, by decide⟩) (.mul (.var ⟨3, by decide⟩) (.var ⟨2, by decide⟩)))))
    (.mul (.const (cRat (1 / 4))) (.mul (.var ⟨3, by decide⟩) (.var ⟨1, by decide⟩))))
    (.var ⟨0, by decide⟩)

private def ferrariResC0Expr : RatExpr 4 :=
  .sub (.mul (.const (cRat (1 / 2))) (.mul ferrariPExpr ferrariRExpr))
    (.mul (.const (cRat (1 / 8))) (.mul ferrariQExpr ferrariQExpr))

private def ferrariResC1Expr : RatExpr 4 := .neg ferrariRExpr

private def ferrariResC2Expr : RatExpr 4 := .mul (.const (cRat (-(1 / 2)))) ferrariPExpr

private def ferrariResSub (k : Nat) (hk : 4 ≤ k) : Fin 3 → RatExpr k
  | ⟨0, _⟩ => RatExpr.liftArity hk ferrariResC0Expr
  | ⟨1, _⟩ => RatExpr.liftArity hk ferrariResC1Expr
  | ⟨2, _⟩ => RatExpr.liftArity hk ferrariResC2Expr

private def ferrariStage0Radicand : RatExpr 4 :=
  match cardanoFormula.tower with
  | .snoc (.snoc .nil s0) _ => RatExpr.subst (ferrariResSub 4 (Nat.le_refl 4)) s0.radicand

private def ferrariStage1Radicand : RatExpr 5 :=
  match cardanoFormula.tower with
  | .snoc _ s1 =>
      RatExpr.subst (fun i : Fin 4 =>
        if hi : i.val < 3 then ferrariResSub 5 (by decide) ⟨i.val, hi⟩
        else .var ⟨4, by decide⟩) s1.radicand

private def ferrariMExpr (k : Nat) (hk : 6 ≤ k) : RatExpr k :=
  RatExpr.subst (fun i : Fin 5 =>
    if hi : i.val < 3 then ferrariResSub k (Nat.le_trans (by decide) hk) ⟨i.val, hi⟩
    else if i.val = 3 then .var ⟨4, Nat.lt_of_lt_of_le (by decide) hk⟩
    else .var ⟨5, Nat.lt_of_lt_of_le (by decide) hk⟩) cardanoFormula.output

/-- Generic degree-4 Ferrari radical formula (height `4`):
stages 0–1 compute a Cardano root `m` of the resolvent cubic `m^3 - (p/2) m^2 - r m + (p r / 2 - q^2 / 8) = 0`,
stage 2 extracts `u_2^2 = 2 m - p`, stage 3 extracts `u_3^2 = -2 m - p - 2 q / u_2`, and
output is `(u_2 + u_3) / 2 - a_3 / 4`. -/
def ferrariFormula : RadicalFormula 4 4 where
  tower :=
    .snoc
      (.snoc
        (.snoc
          (.snoc .nil ⟨2, Nat.le_refl 2, ferrariStage0Radicand⟩)
          ⟨3, by decide, ferrariStage1Radicand⟩)
        ⟨2, Nat.le_refl 2,
          .sub (.mul (.const 2) (ferrariMExpr 6 (Nat.le_refl 6)))
            (RatExpr.liftArity (by decide : 4 ≤ 6) ferrariPExpr)⟩)
      ⟨2, Nat.le_refl 2,
        .sub (.sub (.mul (.const (-2)) (ferrariMExpr 7 (by decide : 6 ≤ 7)))
            (RatExpr.liftArity (by decide : 4 ≤ 7) ferrariPExpr))
          (.div (.mul (.const 2) (RatExpr.liftArity (by decide : 4 ≤ 7) ferrariQExpr))
            (.var ⟨6, by decide⟩))⟩
  output :=
    .sub
      (.mul (.const (cRat (1 / 2))) (.add (.var ⟨6, by decide⟩) (.var ⟨7, by decide⟩)))
      (.mul (.const (cRat (1 / 4))) (.var ⟨3, by decide⟩))

private def ferrariPPoly : BasePoly 4 :=
  Sparse.atom ⟨2, by decide⟩ - Sparse.constant (cRat (3 / 8)) * Sparse.atom ⟨3, by decide⟩ ^ 2

private def ferrariQPoly : BasePoly 4 :=
  Sparse.constant (cRat (1 / 8)) * Sparse.atom ⟨3, by decide⟩ ^ 3 -
    Sparse.constant (cRat (1 / 2)) * Sparse.atom ⟨3, by decide⟩ * Sparse.atom ⟨2, by decide⟩ +
    Sparse.atom ⟨1, by decide⟩

private def ferrariRPoly : BasePoly 4 :=
  Sparse.constant (cRat (-(3 / 256))) * Sparse.atom ⟨3, by decide⟩ ^ 4 +
    Sparse.constant (cRat (1 / 16)) * Sparse.atom ⟨3, by decide⟩ ^ 2 * Sparse.atom ⟨2, by decide⟩ -
    Sparse.constant (cRat (1 / 4)) * Sparse.atom ⟨3, by decide⟩ * Sparse.atom ⟨1, by decide⟩ +
    Sparse.atom ⟨0, by decide⟩

private def ferrariDisc4Poly : BasePoly 4 :=
  Sparse.constant 256 * ferrariRPoly ^ 3 -
    Sparse.constant 128 * ferrariPPoly ^ 2 * ferrariRPoly ^ 2 +
    Sparse.constant 144 * ferrariPPoly * ferrariQPoly ^ 2 * ferrariRPoly -
    Sparse.constant 27 * ferrariQPoly ^ 4 +
    Sparse.constant 16 * ferrariPPoly ^ 4 * ferrariRPoly -
    Sparse.constant 4 * ferrariPPoly ^ 3 * ferrariQPoly ^ 2

/-- Nonzero exceptional locus `E_4(a) = (12 r + p^2) * q * Disc_4(p, q, r)` for Ferrari's quartic formula. -/
def ferrariExceptional : BasePoly 4 :=
  (Sparse.constant 12 * ferrariRPoly + ferrariPPoly ^ 2) * ferrariQPoly * ferrariDisc4Poly

theorem ferrariExceptional_ne_zero : ferrariExceptional ≠ 0 := by
  intro h
  let pt : Fin 4 → Canonical := fun i => if i.val < 2 then 1 else 0
  have hP : ferrariPPoly.eval pt = 0 := by
    unfold ferrariPPoly
    rw [basePoly_eval_sub, basePoly_eval_mul, Sparse.eval_constant, basePoly_eval_pow,
      Sparse.eval_atom, Sparse.eval_atom]; decide +kernel
  have hQ : ferrariQPoly.eval pt = 1 := by
    unfold ferrariQPoly
    rw [basePoly_eval_add, basePoly_eval_sub, basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul,
      Sparse.eval_constant, Sparse.eval_constant, basePoly_eval_pow,
      Sparse.eval_atom, Sparse.eval_atom, Sparse.eval_atom]; decide +kernel
  have hR : ferrariRPoly.eval pt = 1 := by
    unfold ferrariRPoly
    rw [basePoly_eval_add, basePoly_eval_sub, basePoly_eval_add, basePoly_eval_mul, basePoly_eval_mul,
      basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul,
      Sparse.eval_constant, Sparse.eval_constant, Sparse.eval_constant,
      basePoly_eval_pow, basePoly_eval_pow,
      Sparse.eval_atom, Sparse.eval_atom, Sparse.eval_atom, Sparse.eval_atom]; decide +kernel
  have hD : ferrariDisc4Poly.eval pt = 229 := by
    unfold ferrariDisc4Poly
    rw [basePoly_eval_sub, basePoly_eval_add, basePoly_eval_sub, basePoly_eval_add, basePoly_eval_sub,
      basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul,
      basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul,
      basePoly_eval_mul,
      Sparse.eval_constant, Sparse.eval_constant, Sparse.eval_constant,
      Sparse.eval_constant, Sparse.eval_constant, Sparse.eval_constant,
      basePoly_eval_pow, basePoly_eval_pow, basePoly_eval_pow, basePoly_eval_pow,
      basePoly_eval_pow, basePoly_eval_pow, basePoly_eval_pow, hP, hQ, hR]; decide +kernel
  have hEv := congrArg (Sparse.eval pt) h
  unfold ferrariExceptional at hEv
  rw [basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_add, basePoly_eval_mul,
    Sparse.eval_constant, basePoly_eval_pow, hP, hQ, hR, hD, basePoly_eval_zero] at hEv
  exact (by decide +kernel : (12 * (1 : Canonical) + 0 ^ 2) * 1 * 229 ≠ 0) hEv

private def ferrariF3Poly : Sparse Canonical 4 :=
  Sparse.constant 8 * Sparse.atom ⟨3, by decide⟩ ^ 3 -
    Sparse.constant 4 * Sparse.atom ⟨0, by decide⟩ * Sparse.atom ⟨3, by decide⟩ ^ 2 -
    Sparse.constant 8 * Sparse.atom ⟨2, by decide⟩ * Sparse.atom ⟨3, by decide⟩ +
    Sparse.constant 4 * Sparse.atom ⟨0, by decide⟩ * Sparse.atom ⟨2, by decide⟩ -
    Sparse.atom ⟨1, by decide⟩ ^ 2

private def ferrariGPoly : Sparse Canonical 4 :=
  Sparse.constant (-12) * Sparse.atom ⟨3, by decide⟩ ^ 2 +
    Sparse.constant 4 * Sparse.atom ⟨0, by decide⟩ * Sparse.atom ⟨3, by decide⟩ +
    Sparse.atom ⟨0, by decide⟩ ^ 2 + Sparse.constant 16 * Sparse.atom ⟨2, by decide⟩

private def ferrariABezPoly : Sparse Canonical 4 :=
  (Sparse.constant 48 * Sparse.atom ⟨2, by decide⟩ + Sparse.constant 4 * Sparse.atom ⟨0, by decide⟩ ^ 2) *
      Sparse.atom ⟨3, by decide⟩ ^ 2 +
    (Sparse.constant 18 * Sparse.atom ⟨1, by decide⟩ ^ 2 -
      Sparse.constant 64 * Sparse.atom ⟨0, by decide⟩ * Sparse.atom ⟨2, by decide⟩) * Sparse.atom ⟨3, by decide⟩ +
    (Sparse.constant 16 * Sparse.atom ⟨2, by decide⟩ ^ 2 -
      Sparse.constant 3 * Sparse.atom ⟨0, by decide⟩ * Sparse.atom ⟨1, by decide⟩ ^ 2 +
      Sparse.constant 12 * Sparse.atom ⟨0, by decide⟩ ^ 2 * Sparse.atom ⟨2, by decide⟩)

private def ferrariBBezPoly : Sparse Canonical 4 :=
  (Sparse.constant 72 * Sparse.atom ⟨2, by decide⟩ + Sparse.constant 6 * Sparse.atom ⟨0, by decide⟩ ^ 2) *
      Sparse.atom ⟨3, by decide⟩ +
    (Sparse.constant 27 * Sparse.atom ⟨1, by decide⟩ ^ 2 -
      Sparse.constant 84 * Sparse.atom ⟨0, by decide⟩ * Sparse.atom ⟨2, by decide⟩ +
      Sparse.atom ⟨0, by decide⟩ ^ 3)

private def ferrariDisc4Sparse : Sparse Canonical 4 :=
  Sparse.constant 256 * Sparse.atom ⟨2, by decide⟩ ^ 3 -
    Sparse.constant 128 * Sparse.atom ⟨0, by decide⟩ ^ 2 * Sparse.atom ⟨2, by decide⟩ ^ 2 +
    Sparse.constant 144 * Sparse.atom ⟨0, by decide⟩ * Sparse.atom ⟨1, by decide⟩ ^ 2 * Sparse.atom ⟨2, by decide⟩ -
    Sparse.constant 27 * Sparse.atom ⟨1, by decide⟩ ^ 4 +
    Sparse.constant 16 * Sparse.atom ⟨0, by decide⟩ ^ 4 * Sparse.atom ⟨2, by decide⟩ -
    Sparse.constant 4 * Sparse.atom ⟨0, by decide⟩ ^ 3 * Sparse.atom ⟨1, by decide⟩ ^ 2

private theorem ferrari_f3_8_id :
    let Xp : Sparse Canonical 4 := Sparse.atom ⟨0, by decide⟩
    let Xq : Sparse Canonical 4 := Sparse.atom ⟨1, by decide⟩
    let Xr : Sparse Canonical 4 := Sparse.atom ⟨2, by decide⟩
    let Xm : Sparse Canonical 4 := Sparse.atom ⟨3, by decide⟩
    ferrariF3Poly =
    Sparse.constant 8 * (Xm ^ 3 +
      Sparse.constant (cRat (-(1 / 2))) * Xp * Xm ^ 2 + (-Xr) * Xm +
      (Sparse.constant (cRat (1 / 2)) * Xp * Xr - Sparse.constant (cRat (1 / 8)) * Xq ^ 2)) := by
  dsimp only [ferrariF3Poly]
  have h4 : Sparse.constant (arity := 4) (4 : Canonical) = 4 := sparse_const_ofNat 4
  have h8 : Sparse.constant (arity := 4) (8 : Canonical) = 8 := sparse_const_ofNat 8
  have h8m : (8 : Sparse Canonical 4) * Sparse.constant (cRat (-(1 / 2))) = -4 := by
    rw [← h8, ← Sparse.constant_mul]
    exact (congrArg Sparse.constant (by decide +kernel : (8 : Canonical) * cRat (-(1 / 2)) = -4)).trans
      (by rw [sparse_const_neg, h4])
  have h8p : (8 : Sparse Canonical 4) * Sparse.constant (cRat (1 / 2)) = 4 := by
    rw [← h8, ← Sparse.constant_mul]
    exact (congrArg Sparse.constant (by decide +kernel : (8 : Canonical) * cRat (1 / 2) = 4)).trans h4
  have h8e : (8 : Sparse Canonical 4) * Sparse.constant (cRat (1 / 8)) = 1 := by
    rw [← h8, ← Sparse.constant_mul]
    exact (congrArg Sparse.constant (by decide +kernel : (8 : Canonical) * cRat (1 / 8) = 1)).trans
      Sparse.constant_one
  rw [h8, h4]
  set Xp : Sparse Canonical 4 := Sparse.atom ⟨0, by decide⟩
  set Xq : Sparse Canonical 4 := Sparse.atom ⟨1, by decide⟩
  set Xr : Sparse Canonical 4 := Sparse.atom ⟨2, by decide⟩
  set Xm : Sparse Canonical 4 := Sparse.atom ⟨3, by decide⟩
  calc 8 * Xm ^ 3 - 4 * Xp * Xm ^ 2 - 8 * Xr * Xm + 4 * Xp * Xr - Xq ^ 2
      = 8 * Xm ^ 3 + (-4) * Xp * Xm ^ 2 - 8 * Xr * Xm + 4 * Xp * Xr - 1 * Xq ^ 2 := by ring1
  _ = 8 * Xm ^ 3 + (8 * Sparse.constant (cRat (-(1 / 2)))) * Xp * Xm ^ 2 - 8 * Xr * Xm +
        (8 * Sparse.constant (cRat (1 / 2))) * Xp * Xr -
        (8 * Sparse.constant (cRat (1 / 8))) * Xq ^ 2 := by rw [h8m, h8p, h8e]
  _ = 8 * (Xm ^ 3 + Sparse.constant (cRat (-(1 / 2))) * Xp * Xm ^ 2 + (-Xr) * Xm +
        (Sparse.constant (cRat (1 / 2)) * Xp * Xr - Sparse.constant (cRat (1 / 8)) * Xq ^ 2)) := by ring1

private theorem ferrari_w2_id :
    (Sparse.constant 2 * Sparse.atom ⟨3, by decide⟩ - Sparse.atom ⟨0, by decide⟩) *
      (Sparse.constant 4 * (Sparse.atom ⟨3, by decide⟩ ^ 2 - Sparse.atom ⟨2, by decide⟩)) -
      ferrariF3Poly = Sparse.atom ⟨1, by decide⟩ ^ 2 := by
  dsimp only [ferrariF3Poly]
  rw [sparse_const_ofNat 2, sparse_const_ofNat 4, sparse_const_ofNat 8]
  ring1

private theorem ferrari_bezout_id :
    ferrariABezPoly * ferrariGPoly + ferrariBBezPoly * ferrariF3Poly = ferrariDisc4Sparse := by
  dsimp only [ferrariABezPoly, ferrariBBezPoly, ferrariGPoly, ferrariF3Poly, ferrariDisc4Sparse]
  have hm12 : Sparse.constant (arity := 4) (-12 : Canonical) = -12 := by
    rw [sparse_const_neg, sparse_const_ofNat 12]
  rw [hm12, sparse_const_ofNat 3, sparse_const_ofNat 4, sparse_const_ofNat 6,
    sparse_const_ofNat 8, sparse_const_ofNat 12, sparse_const_ofNat 16,
    sparse_const_ofNat 18, sparse_const_ofNat 27, sparse_const_ofNat 48,
    sparse_const_ofNat 64, sparse_const_ofNat 72, sparse_const_ofNat 84,
    sparse_const_ofNat 128, sparse_const_ofNat 144, sparse_const_ofNat 256]
  ring1

private theorem ferrari_w3_prod_id :
    let Xp : Sparse Canonical 6 := Sparse.atom ⟨0, by decide⟩
    let Xq : Sparse Canonical 6 := Sparse.atom ⟨1, by decide⟩
    let Xr : Sparse Canonical 6 := Sparse.atom ⟨2, by decide⟩
    let Xm : Sparse Canonical 6 := Sparse.atom ⟨3, by decide⟩
    let Xu2 : Sparse Canonical 6 := Sparse.atom ⟨4, by decide⟩
    let Xu2Inv : Sparse Canonical 6 := Sparse.atom ⟨5, by decide⟩
    let f3 : Sparse Canonical 6 :=
      Sparse.constant 8 * Xm ^ 3 - Sparse.constant 4 * Xp * Xm ^ 2 -
        Sparse.constant 8 * Xr * Xm + Sparse.constant 4 * Xp * Xr - Xq ^ 2
    let g : Sparse Canonical 6 :=
      Sparse.constant (-12) * Xm ^ 2 + Sparse.constant 4 * Xp * Xm + Xp ^ 2 + Sparse.constant 16 * Xr
    let w3 : Sparse Canonical 6 := Sparse.constant (-2) * Xm - Xp - Sparse.constant 2 * Xq * Xu2Inv
    let w3Conj : Sparse Canonical 6 := Sparse.constant (-2) * Xm - Xp + Sparse.constant 2 * Xq * Xu2Inv
    let rU2 : Sparse Canonical 6 := Xu2 ^ 2 - (Sparse.constant 2 * Xm - Xp)
    let rInv : Sparse Canonical 6 := Xu2 * Xu2Inv - 1
    Xu2 ^ 2 * (w3 * w3Conj - g) =
      Sparse.constant 4 * f3 + Sparse.constant 16 * rU2 * (Xm ^ 2 - Xr) -
        Sparse.constant 4 * Xq ^ 2 * rInv * (Sparse.constant 2 + rInv) := by
  dsimp only
  have hm2 : Sparse.constant (arity := 6) (-2 : Canonical) = -2 := by
    rw [sparse_const_neg, sparse_const_ofNat 2]
  have hm12 : Sparse.constant (arity := 6) (-12 : Canonical) = -12 := by
    rw [sparse_const_neg, sparse_const_ofNat 12]
  rw [hm2, hm12, sparse_const_ofNat 2, sparse_const_ofNat 4,
    sparse_const_ofNat 8, sparse_const_ofNat 16]
  ring1

private theorem ferrari_quartic_root_id :
    let Xp : Sparse Canonical 7 := Sparse.atom ⟨0, by decide⟩
    let Xq : Sparse Canonical 7 := Sparse.atom ⟨1, by decide⟩
    let Xr : Sparse Canonical 7 := Sparse.atom ⟨2, by decide⟩
    let Xm : Sparse Canonical 7 := Sparse.atom ⟨3, by decide⟩
    let Xu2 : Sparse Canonical 7 := Sparse.atom ⟨4, by decide⟩
    let Xu2Inv : Sparse Canonical 7 := Sparse.atom ⟨5, by decide⟩
    let Xu3 : Sparse Canonical 7 := Sparse.atom ⟨6, by decide⟩
    let Xy : Sparse Canonical 7 := Sparse.constant (cRat (1 / 2)) * (Xu2 + Xu3)
    let rU2 : Sparse Canonical 7 := Xu2 ^ 2 - (Sparse.constant 2 * Xm - Xp)
    let rInv : Sparse Canonical 7 := Xu2 * Xu2Inv - 1
    let rU3 : Sparse Canonical 7 := Xu3 ^ 2 - (Sparse.constant (-2) * Xm - Xp - Sparse.constant 2 * Xq * Xu2Inv)
    let f3 : Sparse Canonical 7 :=
      Sparse.constant 8 * Xm ^ 3 - Sparse.constant 4 * Xp * Xm ^ 2 -
        Sparse.constant 8 * Xr * Xm + Sparse.constant 4 * Xp * Xr - Xq ^ 2
    let c2 : Sparse Canonical 7 := Xm - Sparse.constant (cRat (1 / 2)) * Xq * Xu2Inv
    Sparse.constant 4 * Xu2 ^ 2 * (Xy ^ 4 + Xp * Xy ^ 2 + Xq * Xy + Xr) =
      Xu2 ^ 2 * (rU3 - rU2) * (Xy ^ 2 + Xu2 * Xy + c2) +
        Sparse.constant 4 * Xu2 ^ 2 * rU2 * Xy ^ 2 -
        Sparse.constant 4 * Xu2 ^ 2 * Xq * rInv * Xy -
        f3 +
        Sparse.constant 4 * rU2 * (Xr - Xm ^ 2) +
        Xq ^ 2 * rInv * (Sparse.constant 2 + rInv) := by
  dsimp only
  have hm2 : Sparse.constant (arity := 7) (-2 : Canonical) = -2 := by
    rw [sparse_const_neg, sparse_const_ofNat 2]
  rw [hm2, sparse_const_ofNat 2, sparse_const_ofNat 4, sparse_const_ofNat 8]
  set Xp : Sparse Canonical 7 := Sparse.atom ⟨0, by decide⟩
  set Xq : Sparse Canonical 7 := Sparse.atom ⟨1, by decide⟩
  set Xr : Sparse Canonical 7 := Sparse.atom ⟨2, by decide⟩
  set Xm : Sparse Canonical 7 := Sparse.atom ⟨3, by decide⟩
  set Xu2 : Sparse Canonical 7 := Sparse.atom ⟨4, by decide⟩
  set Xu2Inv : Sparse Canonical 7 := Sparse.atom ⟨5, by decide⟩
  set Xu3 : Sparse Canonical 7 := Sparse.atom ⟨6, by decide⟩
  set h : Sparse Canonical 7 := Sparse.constant (cRat (1 / 2))
  have h2h : (2 : Sparse Canonical 7) * h = 1 := by
    rw [← sparse_const_ofNat 2, ← Sparse.constant_mul]
    exact (congrArg Sparse.constant (by decide +kernel : (2 : Canonical) * cRat (1 / 2) = 1)).trans
      Sparse.constant_one
  have h4h2 : (4 : Sparse Canonical 7) * h ^ 2 = 1 := by
    calc (4 : Sparse Canonical 7) * h ^ 2 = (2 * h) ^ 2 := by ring1
    _ = 1 ^ 2 := by rw [h2h]
    _ = 1 := by ring1
  have h16h4 : (16 : Sparse Canonical 7) * h ^ 4 = 1 := by
    calc (16 : Sparse Canonical 7) * h ^ 4 = (2 * h) ^ 4 := by ring1
    _ = 1 ^ 4 := by rw [h2h]
    _ = 1 := by ring1
  set lhs : Sparse Canonical 7 :=
    4 * Xu2 ^ 2 * ((h * (Xu2 + Xu3)) ^ 4 + Xp * (h * (Xu2 + Xu3)) ^ 2 + Xq * (h * (Xu2 + Xu3)) + Xr)
  set rhs : Sparse Canonical 7 :=
    Xu2 ^ 2 * ((Xu3 ^ 2 - (-2 * Xm - Xp - 2 * Xq * Xu2Inv)) - (Xu2 ^ 2 - (2 * Xm - Xp))) *
      ((h * (Xu2 + Xu3)) ^ 2 + Xu2 * (h * (Xu2 + Xu3)) + (Xm - h * Xq * Xu2Inv)) +
      4 * Xu2 ^ 2 * (Xu2 ^ 2 - (2 * Xm - Xp)) * (h * (Xu2 + Xu3)) ^ 2 -
      4 * Xu2 ^ 2 * Xq * (Xu2 * Xu2Inv - 1) * (h * (Xu2 + Xu3)) -
      (8 * Xm ^ 3 - 4 * Xp * Xm ^ 2 - 8 * Xr * Xm + 4 * Xp * Xr - Xq ^ 2) +
      4 * (Xu2 ^ 2 - (2 * Xm - Xp)) * (Xr - Xm ^ 2) +
      Xq ^ 2 * (Xu2 * Xu2Inv - 1) * (2 + (Xu2 * Xu2Inv - 1))
  have hScaled : 4 * (lhs - rhs) =
      Xu2 ^ 2 * (Xu2 + Xu3) ^ 4 * (16 * h ^ 4 - 1) +
      Xu2 ^ 2 * (4 * h ^ 2 - 1) * (4 * Xp * (Xu2 + Xu3) ^ 2 -
        (Xu3 ^ 2 + 2 * Xm + Xp + 2 * Xq * Xu2Inv - Xu2 ^ 2 + 2 * Xm - Xp) * (Xu2 + Xu3) ^ 2 -
        4 * (Xu2 ^ 2 - 2 * Xm + Xp) * (Xu2 + Xu3) ^ 2) +
      Xu2 ^ 2 * (2 * h - 1) * (8 * Xq * (Xu2 + Xu3) -
        2 * (Xu3 ^ 2 + 2 * Xm + Xp + 2 * Xq * Xu2Inv - Xu2 ^ 2 + 2 * Xm - Xp) *
          (Xu2 * (Xu2 + Xu3) - Xq * Xu2Inv) +
        8 * Xq * (Xu2 * Xu2Inv - 1) * (Xu2 + Xu3)) := by
    dsimp only [lhs, rhs]; ring1
  have h4Zero : 4 * (lhs - rhs) = 0 := by rw [hScaled, h16h4, h4h2, h2h]; ring1
  have hZero : lhs - rhs = 0 := by
    calc lhs - rhs = (4 * h ^ 2) * (lhs - rhs) := by rw [h4h2]; ring1
    _ = h ^ 2 * (4 * (lhs - rhs)) := by ring1
    _ = h ^ 2 * 0 := by rw [h4Zero]
    _ = 0 := by ring1
  exact eq_of_sub_eq_zero_sparse hZero

private theorem ferrari_undepress_id :
    let Xa0 : Sparse Canonical 5 := Sparse.atom ⟨0, by decide⟩
    let Xa1 : Sparse Canonical 5 := Sparse.atom ⟨1, by decide⟩
    let Xa2 : Sparse Canonical 5 := Sparse.atom ⟨2, by decide⟩
    let Xa3 : Sparse Canonical 5 := Sparse.atom ⟨3, by decide⟩
    let Xy : Sparse Canonical 5 := Sparse.atom ⟨4, by decide⟩
    let Xz : Sparse Canonical 5 := Xy - Sparse.constant (cRat (1 / 4)) * Xa3
    let Xp : Sparse Canonical 5 := Xa2 - Sparse.constant (cRat (3 / 8)) * Xa3 ^ 2
    let Xq : Sparse Canonical 5 := Sparse.constant (cRat (1 / 8)) * Xa3 ^ 3 -
      Sparse.constant (cRat (1 / 2)) * Xa3 * Xa2 + Xa1
    let Xr : Sparse Canonical 5 := Sparse.constant (cRat (-(3 / 256))) * Xa3 ^ 4 +
      Sparse.constant (cRat (1 / 16)) * Xa3 ^ 2 * Xa2 -
      Sparse.constant (cRat (1 / 4)) * Xa3 * Xa1 + Xa0
    Xz ^ 4 + Xa3 * Xz ^ 3 + Xa2 * Xz ^ 2 + Xa1 * Xz + Xa0 =
      Xy ^ 4 + Xp * Xy ^ 2 + Xq * Xy + Xr := by
  dsimp only
  set q : Sparse Canonical 5 := Sparse.constant (cRat (1 / 4))
  have h4q : (4 : Sparse Canonical 5) * q = 1 := by
    rw [← sparse_const_ofNat 4, ← Sparse.constant_mul]
    exact (congrArg Sparse.constant (by decide +kernel : (4 : Canonical) * cRat (1 / 4) = 1)).trans
      Sparse.constant_one
  have hc38 : Sparse.constant (arity := 5) (cRat (3 / 8)) = 6 * q ^ 2 := by
    rw [← sparse_const_ofNat 6, pow_two, ← Sparse.constant_mul, ← Sparse.constant_mul]
    exact congrArg Sparse.constant (by decide +kernel : cRat (3 / 8) = 6 * (cRat (1 / 4) * cRat (1 / 4)))
  have hc18 : Sparse.constant (arity := 5) (cRat (1 / 8)) = 8 * q ^ 3 := by
    rw [← sparse_const_ofNat 8, pow_succ, pow_two, ← Sparse.constant_mul, ← Sparse.constant_mul, ← Sparse.constant_mul]
    exact congrArg Sparse.constant
      (by decide +kernel : cRat (1 / 8) = 8 * (cRat (1 / 4) * cRat (1 / 4) * cRat (1 / 4)))
  have hc12 : Sparse.constant (arity := 5) (cRat (1 / 2)) = 2 * q := by
    rw [← sparse_const_ofNat 2, ← Sparse.constant_mul]
    exact congrArg Sparse.constant (by decide +kernel : cRat (1 / 2) = 2 * cRat (1 / 4))
  have hcm3256 : Sparse.constant (arity := 5) (cRat (-(3 / 256))) = -3 * q ^ 4 := by
    have hm3 : Sparse.constant (arity := 5) (-3 : Canonical) = -3 := by
      rw [sparse_const_neg, sparse_const_ofNat 3]
    rw [← hm3, pow_succ, pow_succ, pow_two, ← Sparse.constant_mul, ← Sparse.constant_mul,
      ← Sparse.constant_mul, ← Sparse.constant_mul]
    exact congrArg Sparse.constant
      (by decide +kernel :
        cRat (-(3 / 256)) = (-3 : Canonical) * (cRat (1 / 4) * cRat (1 / 4) * cRat (1 / 4) * cRat (1 / 4)))
  have hc116 : Sparse.constant (arity := 5) (cRat (1 / 16)) = q ^ 2 := by
    rw [pow_two, ← Sparse.constant_mul]
    exact congrArg Sparse.constant (by decide +kernel : cRat (1 / 16) = cRat (1 / 4) * cRat (1 / 4))
  rw [hc38, hc18, hc12, hcm3256, hc116]
  set Xa0 : Sparse Canonical 5 := Sparse.atom ⟨0, by decide⟩
  set Xa1 : Sparse Canonical 5 := Sparse.atom ⟨1, by decide⟩
  set Xa2 : Sparse Canonical 5 := Sparse.atom ⟨2, by decide⟩
  set Xa3 : Sparse Canonical 5 := Sparse.atom ⟨3, by decide⟩
  set Xy : Sparse Canonical 5 := Sparse.atom ⟨4, by decide⟩
  have hDiff : (Xy - q * Xa3) ^ 4 + Xa3 * (Xy - q * Xa3) ^ 3 + Xa2 * (Xy - q * Xa3) ^ 2 +
      Xa1 * (Xy - q * Xa3) + Xa0 -
      (Xy ^ 4 + (Xa2 - 6 * q ^ 2 * Xa3 ^ 2) * Xy ^ 2 +
        (8 * q ^ 3 * Xa3 ^ 3 - 2 * q * Xa3 * Xa2 + Xa1) * Xy +
        (-3 * q ^ 4 * Xa3 ^ 4 + q ^ 2 * Xa3 ^ 2 * Xa2 - q * Xa3 * Xa1 + Xa0)) =
      (4 * q - 1) * (-Xa3 * Xy ^ 3 + 3 * q * Xa3 ^ 2 * Xy ^ 2 - 3 * q ^ 2 * Xa3 ^ 3 * Xy + q ^ 3 * Xa3 ^ 4) := by
    ring1
  exact eq_of_sub_eq_zero_sparse (by rw [hDiff, h4q]; ring1)

private def ferrariEnvM (p q r : Canonical) (mVal : BallValue) : Fin 4 → BallValue :=
  fun i => envOfList mVal [ofGaussian p, ofGaussian q, ofGaussian r] i.val

private theorem ferrari_f3_zero (p q r : Canonical) (mVal : BallValue)
    (hRoot : IsZero (evalGenericMonic ringEval
      (fun i : Fin 3 => envOfList (cRat (-(1 / 2)) * p)
        [cRat (1 / 2) * p * r - cRat (1 / 8) * q ^ 2, -r] i.val) mVal)) :
    IsZero (esrB (ferrariEnvM p q r mVal) ferrariF3Poly) := by
  let envM := ferrariEnvM p q r mVal
  have hEv8 := esrB_eq envM ferrari_f3_8_id
  have hC0 := esrB_subG envM
    (esrB_mulG envM (esrB_mulG envM (esrB_const envM (cRat (1 / 2))) (esrB_atom envM ⟨0, by decide⟩))
      (esrB_atom envM ⟨2, by decide⟩))
    (esrB_mulG envM (esrB_const envM (cRat (1 / 8))) (esrB_powG envM (esrB_atom envM ⟨1, by decide⟩) 2))
  have hC1 := esrB_negG envM (esrB_atom envM ⟨2, by decide⟩)
  have hC2 := esrB_mulG envM (esrB_const envM (cRat (-(1 / 2)))) (esrB_atom envM ⟨0, by decide⟩)
  have hInner := esrB_add envM
    (esrB_add envM
      (esrB_add envM (esrB_pow envM (esrB_atom envM ⟨3, by decide⟩) 3)
        (esrB_mul envM hC2 (esrB_pow envM (esrB_atom envM ⟨3, by decide⟩) 2)))
      (esrB_mul envM hC1 (esrB_atom envM ⟨3, by decide⟩)))
    hC0
  let cVec : Fin 3 → Canonical := fun i =>
    envOfList (cRat (-(1 / 2)) * p) [cRat (1 / 2) * p * r - cRat (1 / 8) * q ^ 2, -r] i.val
  have hG3 := approxEq_trans hInner (evalGenericMonic_deg3 cVec mVal)
  have hProd := esrB_mul envM (esrB_const envM 8) (approxEq_trans hG3 hRoot)
  exact approxEq_trans hEv8 (approxEq_trans hProd (ringEval.mul_zero _))

private theorem ferrari_w2_prod (p q r : Canonical) (mVal : BallValue)
    (hF3 : IsZero (esrB (ferrariEnvM p q r mVal) ferrariF3Poly)) :
    ApproxEq (mul (sub (mul (ofGaussian 2) mVal) (ofGaussian p))
        (mul (ofGaussian 4) (sub (pow mVal 2) (ofGaussian r))))
      (ofGaussian (q ^ 2)) := by
  let envM := ferrariEnvM p q r mVal
  have hEv := esrB_eq envM ferrari_w2_id
  have hProd := esrB_mul envM
    (esrB_sub envM (esrB_mul envM (esrB_const envM 2) (esrB_atom envM ⟨3, by decide⟩))
      (esrB_atom envM ⟨0, by decide⟩))
    (esrB_mul envM (esrB_const envM 4)
      (esrB_sub envM (esrB_pow envM (esrB_atom envM ⟨3, by decide⟩) 2) (esrB_atom envM ⟨2, by decide⟩)))
  have hQ2 := esrB_powG envM (esrB_atom envM ⟨1, by decide⟩) 2
  have hSub := approxEq_trans (esrB_sub envM hProd hF3) (ball_sub_zero _)
  exact approxEq_trans (approxEq_symm hSub) (approxEq_trans hEv hQ2)

private theorem ferrari_bez_prod (p q r : Canonical) (mVal : BallValue)
    (hF3 : IsZero (esrB (ferrariEnvM p q r mVal) ferrariF3Poly)) :
    ApproxEq (mul (esrB (ferrariEnvM p q r mVal) ferrariABezPoly)
        (esrB (ferrariEnvM p q r mVal) ferrariGPoly))
      (ofGaussian (256 * r ^ 3 - 128 * p ^ 2 * r ^ 2 + 144 * p * q ^ 2 * r -
        27 * q ^ 4 + 16 * p ^ 4 * r - 4 * p ^ 3 * q ^ 2)) := by
  let envM := ferrariEnvM p q r mVal
  have hEv := esrB_eq envM ferrari_bezout_id
  have hP := esrB_atom envM ⟨0, by decide⟩
  have hQ := esrB_atom envM ⟨1, by decide⟩
  have hR := esrB_atom envM ⟨2, by decide⟩
  have hT1 := esrB_mulG envM (esrB_const envM 256) (esrB_powG envM hR 3)
  have hT2 := esrB_mulG envM (esrB_mulG envM (esrB_const envM 128) (esrB_powG envM hP 2)) (esrB_powG envM hR 2)
  have hT3 := esrB_mulG envM (esrB_mulG envM (esrB_mulG envM (esrB_const envM 144) hP) (esrB_powG envM hQ 2)) hR
  have hT4 := esrB_mulG envM (esrB_const envM 27) (esrB_powG envM hQ 4)
  have hT5 := esrB_mulG envM (esrB_mulG envM (esrB_const envM 16) (esrB_powG envM hP 4)) hR
  have hT6 := esrB_mulG envM (esrB_mulG envM (esrB_const envM 4) (esrB_powG envM hP 3)) (esrB_powG envM hQ 2)
  have hDisc := esrB_subG envM
    (esrB_addG envM (esrB_subG envM (esrB_addG envM (esrB_subG envM hT1 hT2) hT3) hT4) hT5) hT6
  have hSum := approxEq_trans
    (esrB_add envM
      (esrB_mul envM (approxEq_refl (esrB envM ferrariABezPoly)) (approxEq_refl (esrB envM ferrariGPoly)))
      (esrB_mulZ_right envM (p := ferrariBBezPoly) hF3))
    (ringEval.add_zero _)
  exact approxEq_trans (approxEq_symm hSum) (approxEq_trans hEv hDisc)

private theorem ferrari_f3_eval_lift {k : Nat} (hk : 4 ≤ k) (p q r : Canonical) (mVal : BallValue)
    (env : Fin k → BallValue)
    (h0 : ApproxEq (env ⟨0, Nat.lt_of_lt_of_le (by decide) hk⟩) (ofGaussian p))
    (h1 : ApproxEq (env ⟨1, Nat.lt_of_lt_of_le (by decide) hk⟩) (ofGaussian q))
    (h2 : ApproxEq (env ⟨2, Nat.lt_of_lt_of_le (by decide) hk⟩) (ofGaussian r))
    (h3 : ApproxEq (env ⟨3, Nat.lt_of_lt_of_le (by decide) hk⟩) mVal) :
    let Xp : Sparse Canonical k := Sparse.atom ⟨0, Nat.lt_of_lt_of_le (by decide) hk⟩
    let Xq : Sparse Canonical k := Sparse.atom ⟨1, Nat.lt_of_lt_of_le (by decide) hk⟩
    let Xr : Sparse Canonical k := Sparse.atom ⟨2, Nat.lt_of_lt_of_le (by decide) hk⟩
    let Xm : Sparse Canonical k := Sparse.atom ⟨3, Nat.lt_of_lt_of_le (by decide) hk⟩
    ApproxEq (esrB env (Sparse.constant 8 * Xm ^ 3 - Sparse.constant 4 * Xp * Xm ^ 2 -
        Sparse.constant 8 * Xr * Xm + Sparse.constant 4 * Xp * Xr - Xq ^ 2))
      (esrB (ferrariEnvM p q r mVal) ferrariF3Poly) := by
  let envM := ferrariEnvM p q r mVal
  have hp := approxEq_trans (esrB_atom env ⟨0, Nat.lt_of_lt_of_le (by decide) hk⟩) h0
  have hq := approxEq_trans (esrB_atom env ⟨1, Nat.lt_of_lt_of_le (by decide) hk⟩) h1
  have hr := approxEq_trans (esrB_atom env ⟨2, Nat.lt_of_lt_of_le (by decide) hk⟩) h2
  have hm := approxEq_trans (esrB_atom env ⟨3, Nat.lt_of_lt_of_le (by decide) hk⟩) h3
  have hL := esrB_sub env
    (esrB_add env
      (esrB_sub env
        (esrB_sub env (esrB_mul env (esrB_const env 8) (esrB_pow env hm 3))
          (esrB_mul env (esrB_mul env (esrB_const env 4) hp) (esrB_pow env hm 2)))
        (esrB_mul env (esrB_mul env (esrB_const env 8) hr) hm))
      (esrB_mul env (esrB_mul env (esrB_const env 4) hp) hr))
    (esrB_pow env hq 2)
  have hR := esrB_sub envM
    (esrB_add envM
      (esrB_sub envM
        (esrB_sub envM (esrB_mul envM (esrB_const envM 8) (esrB_pow envM (esrB_atom envM ⟨3, by decide⟩) 3))
          (esrB_mul envM (esrB_mul envM (esrB_const envM 4) (esrB_atom envM ⟨0, by decide⟩))
            (esrB_pow envM (esrB_atom envM ⟨3, by decide⟩) 2)))
        (esrB_mul envM (esrB_mul envM (esrB_const envM 8) (esrB_atom envM ⟨2, by decide⟩))
          (esrB_atom envM ⟨3, by decide⟩)))
      (esrB_mul envM (esrB_mul envM (esrB_const envM 4) (esrB_atom envM ⟨0, by decide⟩))
        (esrB_atom envM ⟨2, by decide⟩)))
    (esrB_pow envM (esrB_atom envM ⟨1, by decide⟩) 2)
  exact approxEq_trans hL (approxEq_symm hR)

private theorem ferrari_w3_eq_g (p q r : Canonical) (mVal u2 u2Inv : BallValue)
    (hF3 : IsZero (esrB (ferrariEnvM p q r mVal) ferrariF3Poly))
    (hu2Pow : ApproxEq (pow u2 2) (sub (mul (ofGaussian 2) mVal) (ofGaussian p)))
    (hu2Nz : ¬ IsZero u2)
    (hU2Inv : ApproxEq (mul u2 u2Inv) one) :
    let div2q := mul (mul (ofGaussian 2) (ofGaussian q)) u2Inv
    let w3 := sub (sub (mul (ofGaussian (-2)) mVal) (ofGaussian p)) div2q
    let w3Conj := add (sub (mul (ofGaussian (-2)) mVal) (ofGaussian p)) div2q
    ApproxEq (mul w3 w3Conj) (esrB (ferrariEnvM p q r mVal) ferrariGPoly) := by
  let envM := ferrariEnvM p q r mVal
  let env6 : Fin 6 → BallValue := fun i =>
    envOfList u2Inv [ofGaussian p, ofGaussian q, ofGaussian r, mVal, u2] i.val
  have hEv := esrB_eq env6 ferrari_w3_prod_id
  have hF3_6 :=
    approxEq_trans (ferrari_f3_eval_lift (by decide : 4 ≤ 6) p q r mVal env6
      (approxEq_refl _) (approxEq_refl _) (approxEq_refl _) (approxEq_refl _)) hF3
  have hG6L := esrB_add env6
    (esrB_add env6
      (esrB_add env6 (esrB_mul env6 (esrB_const env6 (-12)) (esrB_pow env6 (esrB_atom env6 ⟨3, by decide⟩) 2))
        (esrB_mul env6 (esrB_mul env6 (esrB_const env6 4) (esrB_atom env6 ⟨0, by decide⟩))
          (esrB_atom env6 ⟨3, by decide⟩)))
      (esrB_pow env6 (esrB_atom env6 ⟨0, by decide⟩) 2))
    (esrB_mul env6 (esrB_const env6 16) (esrB_atom env6 ⟨2, by decide⟩))
  have hG6R := esrB_add envM
    (esrB_add envM
      (esrB_add envM (esrB_mul envM (esrB_const envM (-12)) (esrB_pow envM (esrB_atom envM ⟨3, by decide⟩) 2))
        (esrB_mul envM (esrB_mul envM (esrB_const envM 4) (esrB_atom envM ⟨0, by decide⟩))
          (esrB_atom envM ⟨3, by decide⟩)))
      (esrB_pow envM (esrB_atom envM ⟨0, by decide⟩) 2))
    (esrB_mul envM (esrB_const envM 16) (esrB_atom envM ⟨2, by decide⟩))
  have hG6 := approxEq_trans hG6L (approxEq_symm hG6R)
  have hRU2 :=
    approxEq_trans (esrB_sub env6
      (approxEq_trans (esrB_pow env6 (esrB_atom env6 ⟨4, by decide⟩) 2) hu2Pow)
      (esrB_sub env6 (esrB_mul env6 (esrB_const env6 2) (esrB_atom env6 ⟨3, by decide⟩))
        (esrB_atom env6 ⟨0, by decide⟩))) (ball_sub_self _)
  have hOne6 : ApproxEq (esrB env6 1) one := by
    rw [← Sparse.constant_one]; exact esrB_const env6 1
  have hRInv :=
    approxEq_trans (esrB_sub env6
      (approxEq_trans (esrB_mul env6 (esrB_atom env6 ⟨4, by decide⟩) (esrB_atom env6 ⟨5, by decide⟩)) hU2Inv)
      hOne6) (ball_sub_self one)
  have hBase := esrB_sub env6 (esrB_mul env6 (esrB_const env6 (-2)) (esrB_atom env6 ⟨3, by decide⟩))
    (esrB_atom env6 ⟨0, by decide⟩)
  have hDiv := esrB_mul env6 (esrB_mul env6 (esrB_const env6 2) (esrB_atom env6 ⟨1, by decide⟩))
    (esrB_atom env6 ⟨5, by decide⟩)
  have hLHS := esrB_mul env6 (esrB_pow env6 (esrB_atom env6 ⟨4, by decide⟩) 2)
    (esrB_sub env6 (esrB_mul env6 (esrB_sub env6 hBase hDiv) (esrB_add env6 hBase hDiv)) hG6)
  have hProdZ := approxEq_trans (approxEq_symm hLHS)
    (approxEq_trans hEv (esrB_subZ env6
      (esrB_addZ env6 (esrB_mulZ_right env6 hF3_6) (esrB_mulZ_left env6 (esrB_mulZ_right env6 hRU2)))
      (esrB_mulZ_left env6 (esrB_mulZ_right env6 hRInv))))
  exact ringEval.eqv_of_sub_zero (BallValue.zero_of_mul_zero_of_ne_zero (ringEval.pow_ne_zero hu2Nz 2) hProdZ)

private theorem ferrari_depressed_zero (p q r : Canonical) (mVal u2 u2Inv u3 : BallValue)
    (hF3 : IsZero (esrB (ferrariEnvM p q r mVal) ferrariF3Poly))
    (hu2Pow : ApproxEq (pow u2 2) (sub (mul (ofGaussian 2) mVal) (ofGaussian p)))
    (hu2Nz : ¬ IsZero u2)
    (hU2Inv : ApproxEq (mul u2 u2Inv) one)
    (hu3Pow : ApproxEq (pow u3 2)
      (sub (sub (mul (ofGaussian (-2)) mVal) (ofGaussian p))
        (mul (mul (ofGaussian 2) (ofGaussian q)) u2Inv))) :
    let y := mul (ofGaussian (cRat (1 / 2))) (add u2 u3)
    IsZero (add (add (add (pow y 4) (mul (ofGaussian p) (pow y 2))) (mul (ofGaussian q) y)) (ofGaussian r)) := by
  let env7 : Fin 7 → BallValue := fun i =>
    envOfList u3 [ofGaussian p, ofGaussian q, ofGaussian r, mVal, u2, u2Inv] i.val
  have hEv := esrB_eq env7 ferrari_quartic_root_id
  have hF3_7 :=
    approxEq_trans (ferrari_f3_eval_lift (by decide : 4 ≤ 7) p q r mVal env7
      (approxEq_refl _) (approxEq_refl _) (approxEq_refl _) (approxEq_refl _)) hF3
  have hRU2 :=
    approxEq_trans (esrB_sub env7
      (approxEq_trans (esrB_pow env7 (esrB_atom env7 ⟨4, by decide⟩) 2) hu2Pow)
      (esrB_sub env7 (esrB_mul env7 (esrB_const env7 2) (esrB_atom env7 ⟨3, by decide⟩))
        (esrB_atom env7 ⟨0, by decide⟩))) (ball_sub_self _)
  have hOne7 : ApproxEq (esrB env7 1) one := by
    rw [← Sparse.constant_one]; exact esrB_const env7 1
  have hRInv :=
    approxEq_trans (esrB_sub env7
      (approxEq_trans (esrB_mul env7 (esrB_atom env7 ⟨4, by decide⟩) (esrB_atom env7 ⟨5, by decide⟩)) hU2Inv)
      hOne7) (ball_sub_self one)
  have hRU3 :=
    approxEq_trans (esrB_sub env7
      (approxEq_trans (esrB_pow env7 (esrB_atom env7 ⟨6, by decide⟩) 2) hu3Pow)
      (esrB_sub env7
        (esrB_sub env7 (esrB_mul env7 (esrB_const env7 (-2)) (esrB_atom env7 ⟨3, by decide⟩))
          (esrB_atom env7 ⟨0, by decide⟩))
        (esrB_mul env7 (esrB_mul env7 (esrB_const env7 2) (esrB_atom env7 ⟨1, by decide⟩))
          (esrB_atom env7 ⟨5, by decide⟩)))) (ball_sub_self _)
  have hY := esrB_mul env7 (esrB_const env7 (cRat (1 / 2)))
    (esrB_add env7 (esrB_atom env7 ⟨4, by decide⟩) (esrB_atom env7 ⟨6, by decide⟩))
  have hLHS := esrB_mul env7
    (esrB_mul env7 (esrB_const env7 4) (esrB_pow env7 (esrB_atom env7 ⟨4, by decide⟩) 2))
    (esrB_add env7
      (esrB_add env7
        (esrB_add env7 (esrB_pow env7 hY 4) (esrB_mul env7 (esrB_atom env7 ⟨0, by decide⟩) (esrB_pow env7 hY 2)))
        (esrB_mul env7 (esrB_atom env7 ⟨1, by decide⟩) hY))
      (esrB_atom env7 ⟨2, by decide⟩))
  have hProdZ := approxEq_trans (approxEq_symm hLHS)
    (approxEq_trans hEv (esrB_addZ env7
      (esrB_addZ env7
        (esrB_subZ env7
          (esrB_subZ env7
            (esrB_addZ env7 (esrB_mulZ_left env7 (esrB_mulZ_right env7 (esrB_subZ env7 hRU3 hRU2)))
              (esrB_mulZ_left env7 (esrB_mulZ_right env7 hRU2)))
            (esrB_mulZ_left env7 (esrB_mulZ_right env7 hRInv)))
          hF3_7)
        (esrB_mulZ_left env7 (esrB_mulZ_right env7 hRU2)))
      (esrB_mulZ_left env7 (esrB_mulZ_right env7 hRInv))))
  have hFacNz : ¬ IsZero (mul (ofGaussian 4) (pow u2 2)) :=
    ringEval.mul_ne_zero (ringEval.embedding.ofGaussian_ne_zero (by decide : (4 : Canonical) ≠ 0))
      (ringEval.pow_ne_zero hu2Nz 2)
  exact BallValue.zero_of_mul_zero_of_ne_zero hFacNz hProdZ

private theorem ferrari_undepress_zero (a : Fin 4 → Canonical) (p q r : Canonical) (y : BallValue)
    (hP : p = a ⟨2, by decide⟩ - cRat (3 / 8) * a ⟨3, by decide⟩ ^ 2)
    (hQ : q = cRat (1 / 8) * a ⟨3, by decide⟩ ^ 3 - cRat (1 / 2) * a ⟨3, by decide⟩ * a ⟨2, by decide⟩ +
      a ⟨1, by decide⟩)
    (hR : r = cRat (-(3 / 256)) * a ⟨3, by decide⟩ ^ 4 + cRat (1 / 16) * a ⟨3, by decide⟩ ^ 2 * a ⟨2, by decide⟩ -
      cRat (1 / 4) * a ⟨3, by decide⟩ * a ⟨1, by decide⟩ + a ⟨0, by decide⟩)
    (hDep : IsZero (add (add (add (pow y 4) (mul (ofGaussian p) (pow y 2))) (mul (ofGaussian q) y))
      (ofGaussian r))) :
    IsZero (evalGenericMonic ringEval a (sub y (mul (ofGaussian (cRat (1 / 4))) (ofGaussian (a ⟨3, by decide⟩))))) := by
  let a0 := a ⟨0, by decide⟩
  let a1 := a ⟨1, by decide⟩
  let a2 := a ⟨2, by decide⟩
  let a3 := a ⟨3, by decide⟩
  let val := sub y (mul (ofGaussian (cRat (1 / 4))) (ofGaussian a3))
  let env5 : Fin 5 → BallValue := fun i =>
    envOfList y [ofGaussian a0, ofGaussian a1, ofGaussian a2, ofGaussian a3] i.val
  have hEv := esrB_eq env5 ferrari_undepress_id
  have hZ := esrB_sub env5 (esrB_atom env5 ⟨4, by decide⟩)
    (esrB_mul env5 (esrB_const env5 (cRat (1 / 4))) (esrB_atom env5 ⟨3, by decide⟩))
  have hPEv := esrB_subG env5 (esrB_atom env5 ⟨2, by decide⟩)
    (esrB_mulG env5 (esrB_const env5 (cRat (3 / 8))) (esrB_powG env5 (esrB_atom env5 ⟨3, by decide⟩) 2))
  rw [← hP] at hPEv
  have hQEv := esrB_addG env5
    (esrB_subG env5
      (esrB_mulG env5 (esrB_const env5 (cRat (1 / 8))) (esrB_powG env5 (esrB_atom env5 ⟨3, by decide⟩) 3))
      (esrB_mulG env5 (esrB_mulG env5 (esrB_const env5 (cRat (1 / 2))) (esrB_atom env5 ⟨3, by decide⟩))
        (esrB_atom env5 ⟨2, by decide⟩)))
    (esrB_atom env5 ⟨1, by decide⟩)
  rw [← hQ] at hQEv
  have hREv := esrB_addG env5
    (esrB_subG env5
      (esrB_addG env5
        (esrB_mulG env5 (esrB_const env5 (cRat (-(3 / 256)))) (esrB_powG env5 (esrB_atom env5 ⟨3, by decide⟩) 4))
        (esrB_mulG env5 (esrB_mulG env5 (esrB_const env5 (cRat (1 / 16)))
          (esrB_powG env5 (esrB_atom env5 ⟨3, by decide⟩) 2)) (esrB_atom env5 ⟨2, by decide⟩)))
      (esrB_mulG env5 (esrB_mulG env5 (esrB_const env5 (cRat (1 / 4))) (esrB_atom env5 ⟨3, by decide⟩))
        (esrB_atom env5 ⟨1, by decide⟩)))
    (esrB_atom env5 ⟨0, by decide⟩)
  rw [← hR] at hREv
  have hRHS := esrB_add env5
    (esrB_add env5
      (esrB_add env5 (esrB_pow env5 (esrB_atom env5 ⟨4, by decide⟩) 4)
        (esrB_mul env5 hPEv (esrB_pow env5 (esrB_atom env5 ⟨4, by decide⟩) 2)))
      (esrB_mul env5 hQEv (esrB_atom env5 ⟨4, by decide⟩)))
    hREv
  have hLHS := esrB_add env5
    (esrB_add env5
      (esrB_add env5
        (esrB_add env5 (esrB_pow env5 hZ 4) (esrB_mul env5 (esrB_atom env5 ⟨3, by decide⟩) (esrB_pow env5 hZ 3)))
        (esrB_mul env5 (esrB_atom env5 ⟨2, by decide⟩) (esrB_pow env5 hZ 2)))
      (esrB_mul env5 (esrB_atom env5 ⟨1, by decide⟩) hZ))
    (esrB_atom env5 ⟨0, by decide⟩)
  have hG4 := approxEq_trans hLHS (evalGenericMonic_deg4 a val)
  exact approxEq_trans (approxEq_symm hG4) (approxEq_trans hEv (approxEq_trans hRHS hDep))

private theorem eval_ferrariPQR {k : Nat} (hk : 4 ≤ k) (a : Fin 4 → Canonical) (env : Fin k → BallValue)
    (hAg : ∀ i : Fin 4, ApproxEq (env ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) (ofGaussian (a i))) :
    (RatExpr.liftArity hk ferrariPExpr).EvalIn ringEval.toEvalStructure env (ofGaussian (ferrariPPoly.eval a)) ∧
    (RatExpr.liftArity hk ferrariQExpr).EvalIn ringEval.toEvalStructure env (ofGaussian (ferrariQPoly.eval a)) ∧
    (RatExpr.liftArity hk ferrariRExpr).EvalIn ringEval.toEvalStructure env (ofGaussian (ferrariRPoly.eval a)) := by
  have hV : ∀ i : Fin 4, (RatExpr.var ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : RatExpr k).EvalIn
      ringEval.toEvalStructure env (ofGaussian (a i)) := fun i => .var _ _ (approxEq_symm (hAg i))
  have hPVal : ferrariPPoly.eval a = a ⟨2, by decide⟩ - cRat (3 / 8) * (a ⟨3, by decide⟩ * a ⟨3, by decide⟩) := by
    unfold ferrariPPoly
    rw [basePoly_eval_sub, basePoly_eval_mul, Sparse.eval_constant, basePoly_eval_pow,
      Sparse.eval_atom, Sparse.eval_atom, pow_two]
  have hQVal : ferrariQPoly.eval a = cRat (1 / 8) * (a ⟨3, by decide⟩ * (a ⟨3, by decide⟩ * a ⟨3, by decide⟩)) -
      cRat (1 / 2) * (a ⟨3, by decide⟩ * a ⟨2, by decide⟩) + a ⟨1, by decide⟩ := by
    unfold ferrariQPoly
    rw [basePoly_eval_add, basePoly_eval_sub, basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul,
      Sparse.eval_constant, Sparse.eval_constant, basePoly_eval_pow,
      Sparse.eval_atom, Sparse.eval_atom, Sparse.eval_atom]; ring1
  have hRVal : ferrariRPoly.eval a =
      cRat (-(3 / 256)) * (a ⟨3, by decide⟩ * (a ⟨3, by decide⟩ * (a ⟨3, by decide⟩ * a ⟨3, by decide⟩))) +
      cRat (1 / 16) * (a ⟨3, by decide⟩ * (a ⟨3, by decide⟩ * a ⟨2, by decide⟩)) -
      cRat (1 / 4) * (a ⟨3, by decide⟩ * a ⟨1, by decide⟩) + a ⟨0, by decide⟩ := by
    unfold ferrariRPoly
    rw [basePoly_eval_add, basePoly_eval_sub, basePoly_eval_add, basePoly_eval_mul, basePoly_eval_mul,
      basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul,
      Sparse.eval_constant, Sparse.eval_constant, Sparse.eval_constant,
      basePoly_eval_pow, basePoly_eval_pow,
      Sparse.eval_atom, Sparse.eval_atom, Sparse.eval_atom, Sparse.eval_atom]; ring1
  refine ⟨?_, ?_, ?_⟩
  · unfold ferrariPExpr RatExpr.liftArity
    refine .sub (hV ⟨2, by decide⟩)
      (.mul (ratExpr_const_eval _ _) (.mul (hV ⟨3, by decide⟩) (hV ⟨3, by decide⟩) (approxEq_refl _))
        (approxEq_refl _)) ?_
    rw [hPVal]
    exact approxEq_trans (ringEval_ofGaussian_sub ringEval _ _)
      (BallValue.sub_congr (approxEq_refl _)
        (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
          (BallValue.mul_congr (approxEq_refl _) (ringEval.embedding.ofGaussian_mul _ _))))
  · unfold ferrariQExpr RatExpr.liftArity
    refine .add (.sub
      (.mul (ratExpr_const_eval _ _)
        (.mul (hV ⟨3, by decide⟩) (.mul (hV ⟨3, by decide⟩) (hV ⟨3, by decide⟩) (approxEq_refl _))
          (approxEq_refl _)) (approxEq_refl _))
      (.mul (ratExpr_const_eval _ _)
        (.mul (hV ⟨3, by decide⟩) (hV ⟨2, by decide⟩) (approxEq_refl _)) (approxEq_refl _))
      (approxEq_refl _)) (hV ⟨1, by decide⟩) ?_
    rw [hQVal]
    exact approxEq_trans (ringEval.embedding.ofGaussian_add _ _)
      (BallValue.add_congr
        (approxEq_trans (ringEval_ofGaussian_sub ringEval _ _)
          (BallValue.sub_congr
            (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
              (BallValue.mul_congr (approxEq_refl _)
                (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
                  (BallValue.mul_congr (approxEq_refl _) (ringEval.embedding.ofGaussian_mul _ _)))))
            (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
              (BallValue.mul_congr (approxEq_refl _) (ringEval.embedding.ofGaussian_mul _ _)))))
        (approxEq_refl _))
  · unfold ferrariRExpr RatExpr.liftArity
    refine .add (.sub (.add
      (.mul (ratExpr_const_eval _ _)
        (.mul (hV ⟨3, by decide⟩) (.mul (hV ⟨3, by decide⟩)
          (.mul (hV ⟨3, by decide⟩) (hV ⟨3, by decide⟩) (approxEq_refl _)) (approxEq_refl _))
          (approxEq_refl _)) (approxEq_refl _))
      (.mul (ratExpr_const_eval _ _)
        (.mul (hV ⟨3, by decide⟩) (.mul (hV ⟨3, by decide⟩) (hV ⟨2, by decide⟩) (approxEq_refl _))
          (approxEq_refl _)) (approxEq_refl _)) (approxEq_refl _))
      (.mul (ratExpr_const_eval _ _)
        (.mul (hV ⟨3, by decide⟩) (hV ⟨1, by decide⟩) (approxEq_refl _)) (approxEq_refl _))
      (approxEq_refl _)) (hV ⟨0, by decide⟩) ?_
    rw [hRVal]
    exact approxEq_trans (ringEval.embedding.ofGaussian_add _ _)
      (BallValue.add_congr
        (approxEq_trans (ringEval_ofGaussian_sub ringEval _ _)
          (BallValue.sub_congr
            (approxEq_trans (ringEval.embedding.ofGaussian_add _ _)
              (BallValue.add_congr
                (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
                  (BallValue.mul_congr (approxEq_refl _)
                    (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
                      (BallValue.mul_congr (approxEq_refl _)
                        (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
                          (BallValue.mul_congr (approxEq_refl _) (ringEval.embedding.ofGaussian_mul _ _)))))))
                (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
                  (BallValue.mul_congr (approxEq_refl _)
                    (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
                      (BallValue.mul_congr (approxEq_refl _) (ringEval.embedding.ofGaussian_mul _ _)))))))
            (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
              (BallValue.mul_congr (approxEq_refl _) (ringEval.embedding.ofGaussian_mul _ _)))))
        (approxEq_refl _))

/-- `ferrariFormula` solves `G_4(z, a) = z^4 + a_3 z^3 + a_2 z^2 + a_1 z + a_0 = 0` at every
`a : Fin 4 → Canonical` with `ferrariExceptional.eval a ≠ 0`. -/
theorem ferrariFormula_global_solves (a : Fin 4 → Canonical)
    (ha : ferrariExceptional.eval a ≠ 0) :
    ∃ (u : Fin 4 → BallValue) (val : BallValue),
      ferrariFormula.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u ∧
      ferrariFormula.output.EvalIn ringEval.toEvalStructure
        (combineEnv (fun k => ofGaussian (a k)) u) val ∧
      IsZero (evalGenericMonic ringEval a val) := by
  let p : Canonical := ferrariPPoly.eval a
  let q : Canonical := ferrariQPoly.eval a
  let r : Canonical := ferrariRPoly.eval a
  let disc4 : Canonical := ferrariDisc4Poly.eval a
  have hPVal : p = a ⟨2, by decide⟩ - cRat (3 / 8) * a ⟨3, by decide⟩ ^ 2 := by
    dsimp only [p, ferrariPPoly]
    rw [basePoly_eval_sub, basePoly_eval_mul, Sparse.eval_constant, basePoly_eval_pow,
      Sparse.eval_atom, Sparse.eval_atom]
  have hQVal : q = cRat (1 / 8) * a ⟨3, by decide⟩ ^ 3 -
      cRat (1 / 2) * a ⟨3, by decide⟩ * a ⟨2, by decide⟩ + a ⟨1, by decide⟩ := by
    dsimp only [q, ferrariQPoly]
    rw [basePoly_eval_add, basePoly_eval_sub, basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul,
      Sparse.eval_constant, Sparse.eval_constant, basePoly_eval_pow,
      Sparse.eval_atom, Sparse.eval_atom, Sparse.eval_atom]
  have hRVal : r = cRat (-(3 / 256)) * a ⟨3, by decide⟩ ^ 4 +
      cRat (1 / 16) * a ⟨3, by decide⟩ ^ 2 * a ⟨2, by decide⟩ -
      cRat (1 / 4) * a ⟨3, by decide⟩ * a ⟨1, by decide⟩ + a ⟨0, by decide⟩ := by
    dsimp only [r, ferrariRPoly]
    rw [basePoly_eval_add, basePoly_eval_sub, basePoly_eval_add, basePoly_eval_mul, basePoly_eval_mul,
      basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul,
      Sparse.eval_constant, Sparse.eval_constant, Sparse.eval_constant,
      basePoly_eval_pow, basePoly_eval_pow,
      Sparse.eval_atom, Sparse.eval_atom, Sparse.eval_atom, Sparse.eval_atom]
  have hDisc4Val : disc4 = 256 * r ^ 3 - 128 * p ^ 2 * r ^ 2 + 144 * p * q ^ 2 * r -
      27 * q ^ 4 + 16 * p ^ 4 * r - 4 * p ^ 3 * q ^ 2 := by
    dsimp only [disc4, ferrariDisc4Poly, p, q, r]
    rw [basePoly_eval_sub, basePoly_eval_add, basePoly_eval_sub, basePoly_eval_add, basePoly_eval_sub,
      basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul,
      basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul, basePoly_eval_mul,
      basePoly_eval_mul,
      Sparse.eval_constant, Sparse.eval_constant, Sparse.eval_constant,
      Sparse.eval_constant, Sparse.eval_constant, Sparse.eval_constant,
      basePoly_eval_pow, basePoly_eval_pow, basePoly_eval_pow, basePoly_eval_pow,
      basePoly_eval_pow, basePoly_eval_pow, basePoly_eval_pow]
  have hF1Ne : 12 * r + p ^ 2 ≠ 0 := by
    have hL := eval_ne_zero_left_of_mul (eval_ne_zero_left_of_mul ha)
    rw [basePoly_eval_add, basePoly_eval_mul, Sparse.eval_constant, basePoly_eval_pow] at hL; exact hL
  have hQNe : q ≠ 0 := eval_ne_zero_right_of_mul (eval_ne_zero_left_of_mul ha)
  have hDisc4Ne : disc4 ≠ 0 := eval_ne_zero_right_of_mul ha
  let cVec : Fin 3 → Canonical := fun i =>
    envOfList (cRat (-(1 / 2)) * p) [cRat (1 / 2) * p * r - cRat (1 / 8) * q ^ 2, -r] i.val
  have hCardExc : cardanoExceptional.eval cVec ≠ 0 := by
    dsimp only [cardanoExceptional]
    rw [basePoly_eval_sub, basePoly_eval_mul, Sparse.eval_constant, basePoly_eval_pow,
      Sparse.eval_atom, Sparse.eval_atom]
    change 3 * (-r) - (cRat (-(1 / 2)) * p) ^ 2 ≠ 0
    intro h0; apply hF1Ne
    have hSq : (4 : Canonical) * (cRat (-(1 / 2)) * cRat (-(1 / 2))) = 1 := by decide +kernel
    have h4 : (4 : Canonical) * (3 * (-r) - (cRat (-(1 / 2)) * p) ^ 2) = -(12 * r + p ^ 2) := by
      calc (4 : Canonical) * (3 * (-r) - (cRat (-(1 / 2)) * p) ^ 2)
          = -12 * r - (4 * (cRat (-(1 / 2)) * cRat (-(1 / 2)))) * p ^ 2 := by ring1
      _ = -12 * r - 1 * p ^ 2 := by rw [hSq]
      _ = -(12 * r + p ^ 2) := by ring1
    have hNeg0 : -(12 * r + p ^ 2) = 0 := by rw [← h4, h0, mul_zero]
    calc 12 * r + p ^ 2 = -(-(12 * r + p ^ 2)) := by ring1
    _ = -0 := by rw [hNeg0]
    _ = 0 := by ring1
  obtain ⟨uCard, mVal, hCardValid, hCardOut, hCardRoot⟩ := cardanoFormula_global_solves cVec hCardExc
  let u0 := uCard ⟨0, by decide⟩
  let u1 := uCard ⟨1, by decide⟩
  have hF3 : IsZero (esrB (ferrariEnvM p q r mVal) ferrariF3Poly) := ferrari_f3_zero p q r mVal hCardRoot
  let w2 : BallValue := sub (mul (ofGaussian 2) mVal) (ofGaussian p)
  let w2Cof : BallValue := mul (ofGaussian 4) (sub (pow mVal 2) (ofGaussian r))
  have hW2Prod : ApproxEq (mul w2 w2Cof) (ofGaussian (q ^ 2)) := ferrari_w2_prod p q r mVal hF3
  have hQ2Ne : q ^ 2 ≠ 0 := by rw [pow_two]; exact canonical_mul_ne_zero hQNe hQNe
  have hW2Ge : NormSqGe w2 (normSq (q ^ 2) / w2Cof.bound) :=
    normSqGe_of_mul_eqv_ofGaussian hW2Prod (normSqLe_bound w2Cof) w2Cof.bound_pos
  have hEta2Pos : 0 < normSq (q ^ 2) / w2Cof.bound := div_pos_direct (normSq_pos hQ2Ne) w2Cof.bound_pos
  obtain ⟨u2, hu2Pow, hu2Ge⟩ := existsDthRoot_of_normSqGe 2 (Nat.le_refl 2) w2 hEta2Pos hW2Ge
  have hEtaU2Pos : 0 < min 1 (normSq (q ^ 2) / w2Cof.bound) := rat_lt_min (by decide +kernel) hEta2Pos
  have hU2Nz : ¬ IsZero u2 := not_isZero_of_normSqGe hEtaU2Pos hu2Ge
  let u2Inv : BallValue := inv u2 hEtaU2Pos hu2Ge
  have hU2Inv : ApproxEq (mul u2 u2Inv) one := mul_inv_cancel_ball u2 hEtaU2Pos hu2Ge
  let div2q : BallValue := mul (mul (ofGaussian 2) (ofGaussian q)) u2Inv
  let w3 : BallValue := sub (sub (mul (ofGaussian (-2)) mVal) (ofGaussian p)) div2q
  let w3Conj : BallValue := add (sub (mul (ofGaussian (-2)) mVal) (ofGaussian p)) div2q
  let w3Cof : BallValue := mul w3Conj (esrB (ferrariEnvM p q r mVal) ferrariABezPoly)
  have hW3Prod : ApproxEq (mul w3 w3Cof) (ofGaussian disc4) := by
    have hBez := ferrari_bez_prod p q r mVal hF3
    rw [← hDisc4Val] at hBez
    have hEqG := ferrari_w3_eq_g p q r mVal u2 u2Inv hF3 hu2Pow hU2Nz hU2Inv
    have s1 : ApproxEq (mul w3 w3Cof) (mul (esrB (ferrariEnvM p q r mVal) ferrariABezPoly) (mul w3 w3Conj)) :=
      approxEq_trans (approxEq_symm (BallValue.mul_assoc _ _ _)) (BallValue.mul_comm _ _)
    exact approxEq_trans s1 (approxEq_trans (BallValue.mul_congr (approxEq_refl _) hEqG) hBez)
  have hW3Ge : NormSqGe w3 (normSq disc4 / w3Cof.bound) :=
    normSqGe_of_mul_eqv_ofGaussian hW3Prod (normSqLe_bound w3Cof) w3Cof.bound_pos
  have hEta3Pos : 0 < normSq disc4 / w3Cof.bound := div_pos_direct (normSq_pos hDisc4Ne) w3Cof.bound_pos
  obtain ⟨u3, hu3Pow, _⟩ := existsDthRoot_of_normSqGe 2 (Nat.le_refl 2) w3 hEta3Pos hW3Ge
  let y : BallValue := mul (ofGaussian (cRat (1 / 2))) (add u2 u3)
  let val : BallValue := sub y (mul (ofGaussian (cRat (1 / 4))) (ofGaussian (a ⟨3, by decide⟩)))
  let u : Fin 4 → BallValue := fun i => envOfList u3 [u0, u1, u2] i.val
  have hEvalResSub : ∀ {k : Nat} (hk : 4 ≤ k) (env : Fin k → BallValue),
      (∀ i : Fin 4, ApproxEq (env ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) (ofGaussian (a i))) →
      ∀ j : Fin 3, (ferrariResSub k hk j).EvalIn ringEval.toEvalStructure env (ofGaussian (cVec j)) := by
    intro k hk env hAg j
    obtain ⟨hEP, hEQ, hER⟩ := eval_ferrariPQR hk a env hAg
    match j with
    | ⟨0, _⟩ =>
        change (RatExpr.sub (.mul (.const (cRat (1 / 2)))
            (.mul (RatExpr.liftArity hk ferrariPExpr) (RatExpr.liftArity hk ferrariRExpr)))
          (.mul (.const (cRat (1 / 8)))
            (.mul (RatExpr.liftArity hk ferrariQExpr) (RatExpr.liftArity hk ferrariQExpr)))).EvalIn
          ringEval.toEvalStructure env (ofGaussian (cVec ⟨0, by decide⟩))
        refine .sub (.mul (ratExpr_const_eval _ _) (.mul hEP hER (approxEq_refl _)) (approxEq_refl _))
          (.mul (ratExpr_const_eval _ _) (.mul hEQ hEQ (approxEq_refl _)) (approxEq_refl _)) ?_
        change ApproxEq (ofGaussian (cRat (1 / 2) * p * r - cRat (1 / 8) * q ^ 2)) _
        have hEq : cRat (1 / 2) * p * r - cRat (1 / 8) * q ^ 2 =
            cRat (1 / 2) * (p * r) - cRat (1 / 8) * (q * q) := by ring1
        rw [hEq]
        exact approxEq_trans (ringEval_ofGaussian_sub ringEval _ _)
          (BallValue.sub_congr
            (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
              (BallValue.mul_congr (approxEq_refl _) (ringEval.embedding.ofGaussian_mul _ _)))
            (approxEq_trans (ringEval.embedding.ofGaussian_mul _ _)
              (BallValue.mul_congr (approxEq_refl _) (ringEval.embedding.ofGaussian_mul _ _))))
    | ⟨1, _⟩ =>
        change (RatExpr.neg (RatExpr.liftArity hk ferrariRExpr)).EvalIn
          ringEval.toEvalStructure env (ofGaussian (-r))
        exact .neg hER (ringEval.embedding.ofGaussian_neg r)
    | ⟨2, _⟩ =>
        change (RatExpr.mul (.const (cRat (-(1 / 2)))) (RatExpr.liftArity hk ferrariPExpr)).EvalIn
          ringEval.toEvalStructure env (ofGaussian (cRat (-(1 / 2)) * p))
        exact .mul (ratExpr_const_eval _ _) hEP (ringEval.embedding.ofGaussian_mul _ _)
  have hEvalM : ∀ {k : Nat} (hk : 6 ≤ k) (env : Fin k → BallValue),
      (∀ i : Fin 4, ApproxEq (env ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans (by decide) hk)⟩)
        (ofGaussian (a i))) →
      ApproxEq (env ⟨4, Nat.lt_of_lt_of_le (by decide) hk⟩) u0 →
      ApproxEq (env ⟨5, Nat.lt_of_lt_of_le (by decide) hk⟩) u1 →
      (ferrariMExpr k hk).EvalIn ringEval.toEvalStructure env mVal := by
    intro k hk env hAg hE4 hE5
    dsimp only [ferrariMExpr]
    apply RatExpr.evalIn_subst ringEval _ (combineEnv (fun j => ofGaussian (cVec j)) uCard) env _ hCardOut
    intro i
    by_cases hi : i.val < 3
    · rw [dite_eq_left hi]
      have hL : combineEnv (fun j => ofGaussian (cVec j)) uCard i = ofGaussian (cVec ⟨i.val, hi⟩) :=
        combineEnv_left (fun j => ofGaussian (cVec j)) uCard ⟨i.val, hi⟩
      rw [hL]
      exact hEvalResSub (Nat.le_trans (by decide) hk) env hAg ⟨i.val, hi⟩
    · rw [dite_eq_right hi]
      by_cases hi3 : i.val = 3
      · rw [ite_eq_left hi3]
        have hR := combineEnv_right (fun j => ofGaussian (cVec j)) uCard ⟨0, by decide⟩
        have hIdx : i = ⟨3 + 0, by decide⟩ := Fin.ext hi3
        rw [hIdx, hR]; exact .var _ _ (approxEq_symm hE4)
      · rw [ite_eq_right hi3]
        have hi4 : i.val = 4 := by omega0
        have hR := combineEnv_right (fun j => ofGaussian (cVec j)) uCard ⟨1, by decide⟩
        have hIdx : i = ⟨3 + 1, by decide⟩ := Fin.ext hi4
        rw [hIdx, hR]; exact .var _ _ (approxEq_symm hE5)
  refine ⟨u, val, ?_, ?_,
    ferrari_undepress_zero a p q r y hPVal hQVal hRVal
      (ferrari_depressed_zero p q r mVal u2 u2Inv u3 hF3 hu2Pow hU2Nz hU2Inv hu3Pow)⟩
  · obtain ⟨⟨_, r0, hr0Eval, hu0Pow⟩, r1, hr1Eval, hu1Pow⟩ := hCardValid
    refine ⟨⟨⟨⟨trivial, r0, ?_, hu0Pow⟩, r1, ?_, hu1Pow⟩, w2, ?_, hu2Pow⟩, w3, ?_, hu3Pow⟩
    · dsimp only [ferrariStage0Radicand]
      apply RatExpr.evalIn_subst ringEval _
        (combineEnv (fun j => ofGaussian (cVec j)) (fun i : Fin 0 => (fun m : Fin 1 => uCard m.castSucc) i.castSucc))
        _ _ hr0Eval
      intro i
      rw [combineEnv_left (fun j => ofGaussian (cVec j)) _ i]
      exact hEvalResSub (Nat.le_refl 4) _ (fun k => by
        rw [combineEnv_left (fun j => ofGaussian (a j)) _ k]; exact approxEq_refl _) i
    · dsimp only [ferrariStage1Radicand]
      apply RatExpr.evalIn_subst ringEval _
        (combineEnv (fun j => ofGaussian (cVec j)) (fun i : Fin 1 => uCard i.castSucc)) _ _ hr1Eval
      intro i
      by_cases hi : i.val < 3
      · rw [dite_eq_left hi]
        have hL : combineEnv (fun j => ofGaussian (cVec j)) (fun m : Fin 1 => uCard m.castSucc) i =
            ofGaussian (cVec ⟨i.val, hi⟩) :=
          combineEnv_left (fun j => ofGaussian (cVec j)) (fun m : Fin 1 => uCard m.castSucc) ⟨i.val, hi⟩
        rw [hL]
        exact hEvalResSub (by decide : 4 ≤ 5) _ (fun k => by
          rw [combineEnv_left (fun j => ofGaussian (a j)) _ k]; exact approxEq_refl _) ⟨i.val, hi⟩
      · rw [dite_eq_right hi]
        have hi3 : i.val = 3 := by omega0
        have hR := combineEnv_right (fun j => ofGaussian (cVec j)) (fun m : Fin 1 => uCard m.castSucc) ⟨0, by decide⟩
        have hIdx : i = ⟨3 + 0, by decide⟩ := Fin.ext hi3
        rw [hIdx, hR]
        refine .var ⟨4, by decide⟩ _ ?_
        have hR2 := combineEnv_right (fun j => ofGaussian (a j))
          (fun m : Fin 1 => (fun k : Fin 2 => (fun l : Fin 3 => u l.castSucc) k.castSucc) m.castSucc) ⟨0, by decide⟩
        exact hR2 ▸ approxEq_refl u0
    · have hAg : ∀ i : Fin 4, ApproxEq (combineEnv (fun j => ofGaussian (a j))
          (fun m : Fin 2 => (fun k : Fin 3 => u k.castSucc) m.castSucc)
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by decide)⟩) (ofGaussian (a i)) := fun i => by
        rw [combineEnv_left (fun j => ofGaussian (a j)) _ i]; exact approxEq_refl _
      have hE4 : ApproxEq (combineEnv (fun j => ofGaussian (a j))
          (fun m : Fin 2 => (fun k : Fin 3 => u k.castSucc) m.castSucc) ⟨4, by decide⟩) u0 := by
        have hR := combineEnv_right (fun j => ofGaussian (a j))
          (fun m : Fin 2 => (fun k : Fin 3 => u k.castSucc) m.castSucc) ⟨0, by decide⟩
        exact hR ▸ approxEq_refl u0
      have hE5 : ApproxEq (combineEnv (fun j => ofGaussian (a j))
          (fun m : Fin 2 => (fun k : Fin 3 => u k.castSucc) m.castSucc) ⟨5, by decide⟩) u1 := by
        have hR := combineEnv_right (fun j => ofGaussian (a j))
          (fun m : Fin 2 => (fun k : Fin 3 => u k.castSucc) m.castSucc) ⟨1, by decide⟩
        exact hR ▸ approxEq_refl u1
      exact .sub (.mul (ratExpr_const_eval 2 _) (hEvalM (Nat.le_refl 6) _ hAg hE4 hE5) (approxEq_refl _))
        (eval_ferrariPQR (by decide : 4 ≤ 6) a _ hAg).1 (approxEq_refl _)
    · have hAg : ∀ i : Fin 4, ApproxEq (combineEnv (fun j => ofGaussian (a j))
          (fun m : Fin 3 => u m.castSucc) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by decide)⟩)
          (ofGaussian (a i)) := fun i => by
        rw [combineEnv_left (fun j => ofGaussian (a j)) _ i]; exact approxEq_refl _
      have hE4 : ApproxEq (combineEnv (fun j => ofGaussian (a j)) (fun m : Fin 3 => u m.castSucc)
          ⟨4, by decide⟩) u0 := by
        have hR := combineEnv_right (fun j => ofGaussian (a j)) (fun m : Fin 3 => u m.castSucc) ⟨0, by decide⟩
        exact hR ▸ approxEq_refl u0
      have hE5 : ApproxEq (combineEnv (fun j => ofGaussian (a j)) (fun m : Fin 3 => u m.castSucc)
          ⟨5, by decide⟩) u1 := by
        have hR := combineEnv_right (fun j => ofGaussian (a j)) (fun m : Fin 3 => u m.castSucc) ⟨1, by decide⟩
        exact hR ▸ approxEq_refl u1
      have hU2V : (RatExpr.var ⟨6, by decide⟩ : RatExpr 7).EvalIn ringEval.toEvalStructure
          (combineEnv (fun j => ofGaussian (a j)) (fun m : Fin 3 => u m.castSucc)) u2 := by
        refine .var ⟨6, by decide⟩ _ ?_
        have hR := combineEnv_right (fun j => ofGaussian (a j)) (fun m : Fin 3 => u m.castSucc) ⟨2, by decide⟩
        exact hR ▸ approxEq_refl u2
      have hDivEq : ApproxEq (mul div2q u2) (mul (ofGaussian 2) (ofGaussian q)) :=
        approxEq_trans (BallValue.mul_assoc _ u2Inv u2)
          (approxEq_trans (BallValue.mul_congr (approxEq_refl _)
            (approxEq_trans (BallValue.mul_comm u2Inv u2) hU2Inv)) (ringEval.mul_one _))
      obtain ⟨hEP, hEQ, _⟩ := eval_ferrariPQR (by decide : 4 ≤ 7) a _ hAg
      exact .sub (.sub (.mul (ratExpr_const_eval (-2) _) (hEvalM (by decide : 6 ≤ 7) _ hAg hE4 hE5)
          (approxEq_refl _)) hEP (approxEq_refl _))
        (.div (.mul (ratExpr_const_eval 2 _) hEQ (approxEq_refl _)) hU2V hU2Nz hDivEq)
        (approxEq_refl _)
  · have hU2 : (RatExpr.var ⟨6, by decide⟩ : RatExpr 8).EvalIn ringEval.toEvalStructure
        (combineEnv (fun j => ofGaussian (a j)) u) u2 := by
      refine .var ⟨6, by decide⟩ _ ?_
      have hR := combineEnv_right (fun j => ofGaussian (a j)) u ⟨2, by decide⟩
      exact hR ▸ approxEq_refl u2
    have hU3 : (RatExpr.var ⟨7, by decide⟩ : RatExpr 8).EvalIn ringEval.toEvalStructure
        (combineEnv (fun j => ofGaussian (a j)) u) u3 := by
      refine .var ⟨7, by decide⟩ _ ?_
      have hR := combineEnv_right (fun j => ofGaussian (a j)) u ⟨3, by decide⟩
      exact hR ▸ approxEq_refl u3
    have hA3 : (RatExpr.var ⟨3, by decide⟩ : RatExpr 8).EvalIn ringEval.toEvalStructure
        (combineEnv (fun j => ofGaussian (a j)) u) (ofGaussian (a ⟨3, by decide⟩)) := by
      refine .var ⟨3, by decide⟩ _ ?_
      rw [combineEnv_left (fun j => ofGaussian (a j)) u ⟨3, by decide⟩]; exact approxEq_refl _
    exact .sub (.mul (ratExpr_const_eval _ _) (.add hU2 hU3 (approxEq_refl _)) (approxEq_refl _))
      (.mul (ratExpr_const_eval _ _) hA3 (approxEq_refl _)) (approxEq_refl _)

/-- A finite radical formula `Phi : RadicalFormula n h` represents a global Zariski-open root
branch of the generic degree-`n` monic polynomial `G_n(z, a)` if there exists a nonzero exceptional
locus `E : BasePoly n` such that `Phi` solves `G_n(z, a) = 0` at every `a` with `E.eval a ≠ 0`. -/
@[expose] def RepresentsZariskiRootBranch {n h : Nat} (Phi : RadicalFormula n h) : Prop :=
  ∃ E : BasePoly n, E ≠ 0 ∧
    ∀ a : Fin n → Canonical, E.eval a ≠ 0 →
      ∃ (u : Fin h → BallValue) (val : BallValue),
        Phi.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u ∧
        Phi.output.EvalIn ringEval.toEvalStructure (combineEnv (fun k => ofGaussian (a k)) u) val ∧
        IsZero (evalGenericMonic ringEval a val)

/-- Every degree `1 ≤ n ≤ 4` admits an explicit finite `RadicalFormula n h` solving `G_n(z, a) = 0`
globally on a nonempty Zariski-open subset `{a | E(a) ≠ 0}`. -/
theorem low_degree_global_zariski_solves {n : Nat} (h1 : 1 ≤ n) (h4 : n ≤ 4) :
    ∃ (h : Nat) (Phi : RadicalFormula n h), RepresentsZariskiRootBranch Phi := by
  match n with
  | 0 => exact False.elim (Nat.not_succ_le_zero 0 h1)
  | 1 => exact ⟨0, linearFormula, 1, basePoly_one_ne_zero, fun a _ => linearFormula_global_solves a⟩
  | 2 => exact ⟨1, quadraticFormula, 1, basePoly_one_ne_zero, fun a _ => quadraticFormula_global_solves a⟩
  | 3 => exact ⟨2, cardanoFormula, cardanoExceptional, cardanoExceptional_ne_zero, cardanoFormula_global_solves⟩
  | 4 => exact ⟨4, ferrariFormula, ferrariExceptional, ferrariExceptional_ne_zero, ferrariFormula_global_solves⟩
  | k + 5 => exact False.elim (by omega0)

/-- Every degree `1 ≤ n ≤ 4` admits an explicit finite `RadicalFormula n h` that represents a
local root branch of `G_n(z, a)` on EVERY open ball `B(center, radius)`. -/
theorem low_degree_represents_local_root_branch {n : Nat} (h1 : 1 ≤ n) (h4 : n ≤ 4) :
    ∃ (h : Nat) (Phi : RadicalFormula n h),
      ∀ (center : Fin n → Canonical) (radius : Rational),
        RepresentsLocalRootBranch Phi center radius := by
  obtain ⟨h, Phi, E, hENz, hSolves⟩ := low_degree_global_zariski_solves h1 h4
  exact ⟨h, Phi, fun c r => representsLocalRootBranch_of_zariski Phi E hENz hSolves c r⟩

/-! ## Section 4: Full symmetric action solvability and the generic biconditional -/

/-- The full symmetric group `S_n` as an `Action n` containing every bijection on `Fin n`. -/
@[expose] def fullSymmetricAction (n : Nat) : Action n where
  contains _ := True
  identity := trivial
  comp _ _ := trivial
  reverse _ := trivial
  same _ _ := trivial

set_option genInjectivity false in
/-- A pair of indices in `Fin 4`, representing half of a `Fin 4 → Fin 4` map. -/
private structure Pair4 where
  /-- First entry of the pair. -/ first : Fin 4
  /-- Second entry of the pair. -/ second : Fin 4

set_option genInjectivity false in
/-- A 4-tuple of indices in `Fin 4`, representing a map `Fin 4 → Fin 4`. -/
private structure Vec4 where
  /-- Images of `0` and `1`. -/ lo : Pair4
  /-- Images of `2` and `3`. -/ hi : Pair4

private def vec4Apply (v : Vec4) (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => v.lo.first
  | 1 => v.lo.second
  | 2 => v.hi.first
  | _ => v.hi.second

private def vec4OfBij (p : Bijection 4 4) : Vec4 :=
  ⟨⟨p.forward ⟨0, by decide⟩, p.forward ⟨1, by decide⟩⟩,
   ⟨p.forward ⟨2, by decide⟩, p.forward ⟨3, by decide⟩⟩⟩

private def vec4Comp (q p : Vec4) : Vec4 :=
  ⟨⟨vec4Apply q p.lo.first, vec4Apply q p.lo.second⟩,
   ⟨vec4Apply q p.hi.first, vec4Apply q p.hi.second⟩⟩

private def fin4Eq (a b : Fin 4) : Bool := Nat.beq a.val b.val

private theorem fin4Eq_refl (a : Fin 4) : fin4Eq a a = true := by
  rcases a with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 => exact False.elim (by omega0)

private theorem eq_of_fin4Eq {a b : Fin 4} (h : fin4Eq a b = true) : a = b :=
  Fin.ext (Nat.eq_of_beq_eq_true h)

private def vec4Eq (a b : Vec4) : Bool :=
  fin4Eq a.lo.first b.lo.first && fin4Eq a.lo.second b.lo.second &&
    fin4Eq a.hi.first b.hi.first && fin4Eq a.hi.second b.hi.second

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with | false => exact Bool.noConfusion h | true => rfl

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with | false => exact Bool.noConfusion h | true => exact h

private theorem eq_of_vec4Eq {a b : Vec4} (h : vec4Eq a b = true) : a = b := by
  rcases a with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases b with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  have h012 := bool_and_left h
  have h3 := eq_of_fin4Eq (bool_and_right h)
  have h01 := bool_and_left h012
  have h2 := eq_of_fin4Eq (bool_and_right h012)
  have h0 := eq_of_fin4Eq (bool_and_left h01)
  have h1 := eq_of_fin4Eq (bool_and_right h01)
  dsimp only at h0 h1 h2 h3
  rw [h0, h1, h2, h3]

private def memVec4 (v : Vec4) : List Vec4 → Bool
  | [] => false
  | x :: xs => vec4Eq v x || memVec4 v xs

private theorem mem_of_memVec4 {v : Vec4} : ∀ {xs : List Vec4}, memVec4 v xs = true → v ∈ xs
  | [], h => Bool.noConfusion h
  | x :: xs, h => by
      cases hx : vec4Eq v x with
      | true => rw [eq_of_vec4Eq hx]; exact List.Mem.head xs
      | false =>
          have hOr : (vec4Eq v x || memVec4 v xs) = true := h
          rw [hx] at hOr
          exact List.Mem.tail x (mem_of_memVec4 hOr)

private def vec4Inv (v : Vec4) : Vec4 :=
  let find (k : Fin 4) : Fin 4 :=
    if fin4Eq v.lo.first k then ⟨0, by decide⟩
    else if fin4Eq v.lo.second k then ⟨1, by decide⟩
    else if fin4Eq v.hi.first k then ⟨2, by decide⟩
    else ⟨3, by decide⟩
  ⟨⟨find ⟨0, by decide⟩, find ⟨1, by decide⟩⟩, ⟨find ⟨2, by decide⟩, find ⟨3, by decide⟩⟩⟩

private def vec4Comm (a b : Vec4) : Vec4 :=
  vec4Comp (vec4Inv b) (vec4Comp (vec4Inv a) (vec4Comp b a))

private def isPerm4 (v : Vec4) : Bool :=
  !(fin4Eq v.lo.first v.lo.second) && !(fin4Eq v.lo.first v.hi.first) && !(fin4Eq v.lo.first v.hi.second) &&
  !(fin4Eq v.lo.second v.hi.first) && !(fin4Eq v.lo.second v.hi.second) && !(fin4Eq v.hi.first v.hi.second)

private def isEven4 (v : Vec4) : Bool :=
  let b01 := Nat.blt v.lo.second.val v.lo.first.val
  let b02 := Nat.blt v.hi.first.val v.lo.first.val
  let b03 := Nat.blt v.hi.second.val v.lo.first.val
  let b12 := Nat.blt v.hi.first.val v.lo.second.val
  let b13 := Nat.blt v.hi.second.val v.lo.second.val
  let b23 := Nat.blt v.hi.second.val v.hi.first.val
  !(xor b01 (xor b02 (xor b03 (xor b12 (xor b13 b23)))))

private def isV4 (v : Vec4) : Bool :=
  vec4Eq v ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨2, by decide⟩, ⟨3, by decide⟩⟩⟩ ||
  vec4Eq v ⟨⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨3, by decide⟩, ⟨2, by decide⟩⟩⟩ ||
  vec4Eq v ⟨⟨⟨2, by decide⟩, ⟨3, by decide⟩⟩, ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩⟩ ||
  vec4Eq v ⟨⟨⟨3, by decide⟩, ⟨2, by decide⟩⟩, ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩⟩

private def isId4 (v : Vec4) : Bool :=
  vec4Eq v ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨2, by decide⟩, ⟨3, by decide⟩⟩⟩

private def allFin4 : List (Fin 4) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

private def allPerms4 : List Vec4 :=
  allFin4.flatMap fun a =>
    allFin4.flatMap fun b =>
      allFin4.flatMap fun c =>
        allFin4.filterMap fun d =>
          let v : Vec4 := ⟨⟨a, b⟩, ⟨c, d⟩⟩
          if isPerm4 v then some v else none

private def allEven4 : List Vec4 := allPerms4.filter isEven4

private def allV4 : List Vec4 := allPerms4.filter isV4

private theorem list_all_elim {α : Type*} {p : α → Bool} :
    ∀ {xs : List α}, xs.all p = true → ∀ x, x ∈ xs → p x = true
  | [], _, _, hMem => nomatch hMem
  | a :: rest, hAll, x, hMem => by
      have hAnd : (p a && rest.all p) = true := hAll
      have hPa : p a = true := by
        cases hp : p a
        · rw [hp] at hAnd; exact Bool.noConfusion hAnd
        · rfl
      have hRest : rest.all p = true := by
        rw [hPa] at hAnd; exact hAnd
      cases hMem with
      | head => exact hPa
      | tail _ hIn => exact list_all_elim hRest x hIn

private theorem mem_allPerms4_of_isPerm4 (v : Vec4) (hv : isPerm4 v = true) : v ∈ allPerms4 := by
  have hCheck : allFin4.all (fun a => allFin4.all fun b => allFin4.all fun c => allFin4.all fun d =>
      !(isPerm4 ⟨⟨a, b⟩, ⟨c, d⟩⟩) || memVec4 ⟨⟨a, b⟩, ⟨c, d⟩⟩ allPerms4) = true := by
    decide +kernel
  have hIn : ∀ x : Fin 4, x ∈ allFin4 := fun x => by
    rcases x with ⟨k, hk⟩
    match k with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.head _)
    | 2 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | 3 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    | m + 4 => exact False.elim (by omega0)
  rcases v with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hOr := list_all_elim
    (list_all_elim (list_all_elim (list_all_elim hCheck a (hIn a)) b (hIn b)) c (hIn c)) d (hIn d)
  rw [hv] at hOr
  exact mem_of_memVec4 hOr

private theorem mem_allEven4 (v : Vec4) (hp : isPerm4 v = true) (he : isEven4 v = true) : v ∈ allEven4 := by
  have hCheck : allPerms4.all (fun u => !(isEven4 u) || memVec4 u allEven4) = true := by decide +kernel
  have hOr := list_all_elim hCheck v (mem_allPerms4_of_isPerm4 v hp)
  rw [he] at hOr
  exact mem_of_memVec4 hOr

private theorem mem_allV4 (v : Vec4) (hp : isPerm4 v = true) (hv4 : isV4 v = true) : v ∈ allV4 := by
  have hCheck : allPerms4.all (fun u => !(isV4 u) || memVec4 u allV4) = true := by decide +kernel
  have hOr := list_all_elim hCheck v (mem_allPerms4_of_isPerm4 v hp)
  rw [hv4] at hOr
  exact mem_of_memVec4 hOr

private theorem s4_even_comm_all :
    allPerms4.all (fun a => allPerms4.all fun b => isEven4 (vec4Comm a b)) = true := by
  decide +kernel

private theorem s4_even_comp_all :
    allEven4.all (fun a => allEven4.all fun b => isEven4 (vec4Comp b a)) = true := by
  decide +kernel

private theorem s4_even_inv_all :
    allEven4.all (fun a => isEven4 (vec4Inv a)) = true := by
  decide +kernel

private theorem s4_v4_comm_even_all :
    allEven4.all (fun a => allEven4.all fun b => isV4 (vec4Comm a b)) = true := by
  decide +kernel

private theorem s4_v4_comp_all :
    allV4.all (fun a => allV4.all fun b => isV4 (vec4Comp b a)) = true := by
  decide +kernel

private theorem s4_v4_inv_all :
    allV4.all (fun a => isV4 (vec4Inv a)) = true := by
  decide +kernel

private theorem s4_id_comm_v4_all :
    allV4.all (fun a => allV4.all fun b => isId4 (vec4Comm a b)) = true := by
  decide +kernel

private theorem vec4Apply_ofBij (p : Bijection 4 4) (i : Fin 4) :
    vec4Apply (vec4OfBij p) i = p.forward i := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 => exact False.elim (by omega0)

private theorem vec4OfBij_isPerm4 (p : Bijection 4 4) : isPerm4 (vec4OfBij p) = true := by
  have hNe : ∀ i j : Fin 4, i ≠ j → (!fin4Eq (p.forward i) (p.forward j)) = true := fun i j hij => by
    cases hEq : fin4Eq (p.forward i) (p.forward j)
    · rfl
    · exact False.elim (hij (p.forward_injective (eq_of_fin4Eq hEq)))
  unfold isPerm4 vec4OfBij
  dsimp only
  rw [hNe ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide),
      hNe ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide),
      hNe ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide),
      hNe ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide),
      hNe ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide),
      hNe ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)]
  rfl

private theorem vec4OfBij_comp (q p : Bijection 4 4) :
    vec4OfBij (Bijection.comp q p) = vec4Comp (vec4OfBij q) (vec4OfBij p) := by
  unfold vec4Comp
  change (⟨⟨q.forward (p.forward ⟨0, by decide⟩), q.forward (p.forward ⟨1, by decide⟩)⟩,
    ⟨q.forward (p.forward ⟨2, by decide⟩), q.forward (p.forward ⟨3, by decide⟩)⟩⟩ : Vec4) =
    ⟨⟨vec4Apply (vec4OfBij q) (p.forward ⟨0, by decide⟩),
      vec4Apply (vec4OfBij q) (p.forward ⟨1, by decide⟩)⟩,
     ⟨vec4Apply (vec4OfBij q) (p.forward ⟨2, by decide⟩),
      vec4Apply (vec4OfBij q) (p.forward ⟨3, by decide⟩)⟩⟩
  rw [vec4Apply_ofBij, vec4Apply_ofBij, vec4Apply_ofBij, vec4Apply_ofBij]

private theorem vec4OfBij_reverse (p : Bijection 4 4) :
    vec4OfBij p.reverse = vec4Inv (vec4OfBij p) := by
  have hFind : ∀ k : Fin 4,
      p.backward k =
        (if fin4Eq (p.forward ⟨0, by decide⟩) k then ⟨0, by decide⟩
         else if fin4Eq (p.forward ⟨1, by decide⟩) k then ⟨1, by decide⟩
         else if fin4Eq (p.forward ⟨2, by decide⟩) k then ⟨2, by decide⟩
         else ⟨3, by decide⟩) := fun k => by
    have h0 := p.forward_backward k
    rcases hp : p.backward k with ⟨v, hv⟩
    match v with
    | 0 =>
        have hEq : p.forward ⟨0, by decide⟩ = k := by rw [← hp]; exact h0
        have hBeq : fin4Eq (p.forward ⟨0, by decide⟩) k = true := by rw [hEq]; exact fin4Eq_refl k
        rw [hBeq]; rfl
    | 1 =>
        have hEq : p.forward ⟨1, by decide⟩ = k := by rw [← hp]; exact h0
        have hNe0 : fin4Eq (p.forward ⟨0, by decide⟩) k = false := by
          cases hB : fin4Eq (p.forward ⟨0, by decide⟩) k
          · rfl
          · have h1 := p.forward_injective ((eq_of_fin4Eq hB).trans hEq.symm)
            exact False.elim ((by decide : (⟨0, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩) h1)
        have hBeq1 : fin4Eq (p.forward ⟨1, by decide⟩) k = true := by rw [hEq]; exact fin4Eq_refl k
        rw [hNe0, hBeq1]; rfl
    | 2 =>
        have hEq : p.forward ⟨2, by decide⟩ = k := by rw [← hp]; exact h0
        have hNe0 : fin4Eq (p.forward ⟨0, by decide⟩) k = false := by
          cases hB : fin4Eq (p.forward ⟨0, by decide⟩) k
          · rfl
          · exact False.elim ((by decide : (⟨0, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩)
              (p.forward_injective ((eq_of_fin4Eq hB).trans hEq.symm)))
        have hNe1 : fin4Eq (p.forward ⟨1, by decide⟩) k = false := by
          cases hB : fin4Eq (p.forward ⟨1, by decide⟩) k
          · rfl
          · exact False.elim ((by decide : (⟨1, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩)
              (p.forward_injective ((eq_of_fin4Eq hB).trans hEq.symm)))
        have hBeq2 : fin4Eq (p.forward ⟨2, by decide⟩) k = true := by rw [hEq]; exact fin4Eq_refl k
        rw [hNe0, hNe1, hBeq2]; rfl
    | 3 =>
        have hEq : p.forward ⟨3, by decide⟩ = k := by rw [← hp]; exact h0
        have hNe0 : fin4Eq (p.forward ⟨0, by decide⟩) k = false := by
          cases hB : fin4Eq (p.forward ⟨0, by decide⟩) k
          · rfl
          · exact False.elim ((by decide : (⟨0, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩)
              (p.forward_injective ((eq_of_fin4Eq hB).trans hEq.symm)))
        have hNe1 : fin4Eq (p.forward ⟨1, by decide⟩) k = false := by
          cases hB : fin4Eq (p.forward ⟨1, by decide⟩) k
          · rfl
          · exact False.elim ((by decide : (⟨1, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩)
              (p.forward_injective ((eq_of_fin4Eq hB).trans hEq.symm)))
        have hNe2 : fin4Eq (p.forward ⟨2, by decide⟩) k = false := by
          cases hB : fin4Eq (p.forward ⟨2, by decide⟩) k
          · rfl
          · exact False.elim ((by decide : (⟨2, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩)
              (p.forward_injective ((eq_of_fin4Eq hB).trans hEq.symm)))
        rw [hNe0, hNe1, hNe2]; rfl
    | m + 4 => exact False.elim (by omega0)
  unfold vec4OfBij vec4Inv Bijection.reverse
  dsimp only
  rw [hFind ⟨0, by decide⟩, hFind ⟨1, by decide⟩, hFind ⟨2, by decide⟩, hFind ⟨3, by decide⟩]

private theorem vec4OfBij_comm (a b : Bijection 4 4) :
    vec4OfBij (Bijection.commutator a b) = vec4Comm (vec4OfBij a) (vec4OfBij b) := by
  unfold Bijection.commutator vec4Comm
  rw [vec4OfBij_comp, vec4OfBij_comp, vec4OfBij_comp, vec4OfBij_reverse, vec4OfBij_reverse]

private theorem vec4OfBij_same {a b : Bijection 4 4} (h : Bijection.Same a b) :
    vec4OfBij a = vec4OfBij b := by
  unfold vec4OfBij
  rw [h ⟨0, by decide⟩, h ⟨1, by decide⟩, h ⟨2, by decide⟩, h ⟨3, by decide⟩]

/-- `S_4` is solvable with derived length `3`: `derivedAt (fullSymmetricAction 4) 3` is trivial. -/
theorem fullSymmetricAction_four_solvable :
    Action.Trivial (derivedAt (fullSymmetricAction 4) 3) := by
  have hStage1 : ∀ {p : Bijection 4 4},
      (derivedAt (fullSymmetricAction 4) 1).contains p → isEven4 (vec4OfBij p) = true := by
    intro p hp
    induction hp with
    | identity => decide +kernel
    | commutator _ _ =>
        rw [vec4OfBij_comm]
        exact list_all_elim (list_all_elim s4_even_comm_all _ (mem_allPerms4_of_isPerm4 _ (vec4OfBij_isPerm4 _)))
          _ (mem_allPerms4_of_isPerm4 _ (vec4OfBij_isPerm4 _))
    | reverse _ ih =>
        rw [vec4OfBij_reverse]
        exact list_all_elim s4_even_inv_all _ (mem_allEven4 _ (vec4OfBij_isPerm4 _) ih)
    | comp _ _ ihL ihR =>
        rw [vec4OfBij_comp]
        exact list_all_elim (list_all_elim s4_even_comp_all _ (mem_allEven4 _ (vec4OfBij_isPerm4 _) ihL))
          _ (mem_allEven4 _ (vec4OfBij_isPerm4 _) ihR)
    | same _ hSame ih => rw [← vec4OfBij_same hSame]; exact ih
  have hStage2 : ∀ {p : Bijection 4 4},
      (derivedAt (fullSymmetricAction 4) 2).contains p → isV4 (vec4OfBij p) = true := by
    intro p hp
    induction hp with
    | identity => decide +kernel
    | commutator hL hR =>
        rw [vec4OfBij_comm]
        exact list_all_elim
          (list_all_elim s4_v4_comm_even_all _ (mem_allEven4 _ (vec4OfBij_isPerm4 _) (hStage1 hL)))
          _ (mem_allEven4 _ (vec4OfBij_isPerm4 _) (hStage1 hR))
    | reverse _ ih =>
        rw [vec4OfBij_reverse]
        exact list_all_elim s4_v4_inv_all _ (mem_allV4 _ (vec4OfBij_isPerm4 _) ih)
    | comp _ _ ihL ihR =>
        rw [vec4OfBij_comp]
        exact list_all_elim (list_all_elim s4_v4_comp_all _ (mem_allV4 _ (vec4OfBij_isPerm4 _) ihL))
          _ (mem_allV4 _ (vec4OfBij_isPerm4 _) ihR)
    | same _ hSame ih => rw [← vec4OfBij_same hSame]; exact ih
  have hStage3 : ∀ {p : Bijection 4 4},
      (derivedAt (fullSymmetricAction 4) 3).contains p → isId4 (vec4OfBij p) = true := by
    intro p hp
    induction hp with
    | identity => decide +kernel
    | commutator hL hR =>
        rw [vec4OfBij_comm]
        exact list_all_elim
          (list_all_elim s4_id_comm_v4_all _ (mem_allV4 _ (vec4OfBij_isPerm4 _) (hStage2 hL)))
          _ (mem_allV4 _ (vec4OfBij_isPerm4 _) (hStage2 hR))
    | reverse _ ih =>
        have hEq : vec4OfBij _ = ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨2, by decide⟩, ⟨3, by decide⟩⟩⟩ :=
          eq_of_vec4Eq ih
        rw [vec4OfBij_reverse, hEq]; decide +kernel
    | comp _ _ ihL ihR =>
        have hEqL : vec4OfBij _ = ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨2, by decide⟩, ⟨3, by decide⟩⟩⟩ :=
          eq_of_vec4Eq ihL
        have hEqR : vec4OfBij _ = ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨2, by decide⟩, ⟨3, by decide⟩⟩⟩ :=
          eq_of_vec4Eq ihR
        rw [vec4OfBij_comp, hEqL, hEqR]; decide +kernel
    | same _ hSame ih => rw [← vec4OfBij_same hSame]; exact ih
  intro p hp i
  have hEq : vec4OfBij p = ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨2, by decide⟩, ⟨3, by decide⟩⟩⟩ :=
    eq_of_vec4Eq (hStage3 hp)
  have hApp := congrArg (fun v => vec4Apply v i) hEq
  rw [vec4Apply_ofBij] at hApp
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact hApp
  | 1 => exact hApp
  | 2 => exact hApp
  | 3 => exact hApp
  | k + 4 => exact False.elim (by omega0)

private def extendBijTo4 {n : Nat} (hn : n ≤ 4) (p : Bijection n n) : Bijection 4 4 where
  forward i :=
    if h : i.val < n then ⟨(p.forward ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (p.forward ⟨i.val, h⟩).isLt hn⟩
    else i
  backward i :=
    if h : i.val < n then ⟨(p.backward ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (p.backward ⟨i.val, h⟩).isLt hn⟩
    else i
  backward_forward i := by
    by_cases h : i.val < n
    · rw [dite_eq_left h]
      have hLt : (p.forward ⟨i.val, h⟩).val < n := (p.forward ⟨i.val, h⟩).isLt
      rw [dite_eq_left hLt]
      apply Fin.ext; dsimp only
      exact congrArg Fin.val (p.backward_forward ⟨i.val, h⟩)
    · rw [dite_eq_right h, dite_eq_right h]
  forward_backward i := by
    by_cases h : i.val < n
    · rw [dite_eq_left h]
      have hLt : (p.backward ⟨i.val, h⟩).val < n := (p.backward ⟨i.val, h⟩).isLt
      rw [dite_eq_left hLt]
      apply Fin.ext; dsimp only
      exact congrArg Fin.val (p.forward_backward ⟨i.val, h⟩)
    · rw [dite_eq_right h, dite_eq_right h]

private theorem extendBijTo4_derivedAt {n : Nat} (hn : n ≤ 4) :
    ∀ (d : Nat) {p : Bijection n n},
      (derivedAt (fullSymmetricAction n) d).contains p →
      (derivedAt (fullSymmetricAction 4) d).contains (extendBijTo4 hn p)
  | 0, _, _ => trivial
  | d + 1, p, hp => by
      induction hp with
      | identity =>
          refine (derivedAt (fullSymmetricAction 4) (d + 1)).same ?_
            (derivedAt (fullSymmetricAction 4) (d + 1)).identity
          intro i; unfold extendBijTo4 Bijection.identity; dsimp only
          by_cases h : i.val < n
          · rw [dite_eq_left h]
          · rw [dite_eq_right h]
      | commutator hL hR =>
          have hCL := extendBijTo4_derivedAt hn d hL
          have hCR := extendBijTo4_derivedAt hn d hR
          refine (derivedAt (fullSymmetricAction 4) (d + 1)).same ?_
            (Bijection.DerivedMember.commutator hCL hCR)
          intro i
          unfold Bijection.commutator Bijection.comp Bijection.reverse extendBijTo4
          dsimp only
          by_cases h : i.val < n
          · rw [dite_eq_left h, dite_eq_left h]
            have hb1 : ∀ (q : Bijection n n) (j : Fin n),
                (if h' : j.val < n then
                  (⟨(q.forward ⟨j.val, h'⟩).val, Nat.lt_of_lt_of_le (q.forward ⟨j.val, h'⟩).isLt hn⟩ : Fin 4)
                 else ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩) =
                ⟨(q.forward j).val, Nat.lt_of_lt_of_le (q.forward j).isLt hn⟩ := fun q j => by
              rw [dite_eq_left j.isLt]
            have hb2 : ∀ (q : Bijection n n) (j : Fin n),
                (if h' : j.val < n then
                  (⟨(q.backward ⟨j.val, h'⟩).val, Nat.lt_of_lt_of_le (q.backward ⟨j.val, h'⟩).isLt hn⟩ : Fin 4)
                 else ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩) =
                ⟨(q.backward j).val, Nat.lt_of_lt_of_le (q.backward j).isLt hn⟩ := fun q j => by
              rw [dite_eq_left j.isLt]
            rw [hb1, hb2, hb2]
          · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, dite_eq_right h, dite_eq_right h]
      | reverse _ ih =>
          refine (derivedAt (fullSymmetricAction 4) (d + 1)).same ?_
            ((derivedAt (fullSymmetricAction 4) (d + 1)).reverse ih)
          intro i; rfl
      | @comp left right _ _ ihL ihR =>
          refine (derivedAt (fullSymmetricAction 4) (d + 1)).same ?_
            ((derivedAt (fullSymmetricAction 4) (d + 1)).comp ihL ihR)
          intro i; unfold Bijection.comp extendBijTo4; dsimp only
          by_cases h : i.val < n
          · rw [dite_eq_left h, dite_eq_left h]
            have hLt : (left.forward ⟨i.val, h⟩).val < n := (left.forward ⟨i.val, h⟩).isLt
            rw [dite_eq_left hLt]
          · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]
      | same _ hSame ih =>
          refine (derivedAt (fullSymmetricAction 4) (d + 1)).same ?_ ih
          intro i; unfold extendBijTo4; dsimp only
          by_cases h : i.val < n
          · rw [dite_eq_left h, dite_eq_left h, hSame ⟨i.val, h⟩]
          · rw [dite_eq_right h, dite_eq_right h]

/-- For every `n ≤ 4`, `S_n` is solvable with derived length at most `3`. -/
theorem fullSymmetricAction_le_four_solvable {n : Nat} (hn : n ≤ 4) :
    Action.Trivial (derivedAt (fullSymmetricAction n) 3) := by
  intro p hp i
  have h4 := fullSymmetricAction_four_solvable (extendBijTo4_derivedAt hn 3 hp)
    ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩
  unfold extendBijTo4 at h4
  dsimp only at h4
  rw [dite_eq_left i.isLt] at h4
  exact Fin.ext (congrArg (fun x : Fin 4 => x.val) h4)

/-- The full symmetric group `S_n` is solvable if and only if `n ≤ 4`. -/
theorem fullSymmetricAction_solvable_iff (n : Nat) :
    (∃ d : Nat, Action.Trivial (derivedAt (fullSymmetricAction n) d)) ↔ n ≤ 4 := by
  constructor
  · rintro ⟨d, hTriv⟩
    by_cases hLe : n ≤ 4
    · exact hLe
    · have h5 : 5 ≤ n := by omega0
      obtain ⟨perm, permMem, idx, hMoved⟩ :=
        Purelib.Data.Fin.Bijection.Perfect.Five.full_derived_moves h5 (fullSymmetricAction n)
          (fun _ => trivial) d
      exact False.elim (hMoved (hTriv permMem idx))
  · intro hLe
    exact ⟨3, fullSymmetricAction_le_four_solvable hLe⟩

/-- Degree `0` admits no radical root branch on any ball because `G_0(z) = 1` never vanishes. -/
theorem degree_zero_no_local_root_branch {h : Nat} (Phi : RadicalFormula 0 h)
    (center : Fin 0 → Canonical) (radius : Rational) :
    ¬ RepresentsLocalRootBranch Phi center radius := by
  rintro ⟨E, hENz, hRep⟩
  let pt := Purelib.Polynomial.Multivariate.Gaussian.Avoidance.avoidBoxes E
    (Purelib.Polynomial.Multivariate.Gaussian.Avoidance.terms_ne_nil_of_ne_zero hENz)
    Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨_, val, _, _, hZero⟩ := hRep pt.val (fun j => Fin.elim0 j) pt.property.2
  have hEq1 : ApproxEq (evalGenericMonic ringEval pt.val val) (ofGaussian 1) := by
    unfold evalGenericMonic evalGenericMonicAux
    exact approxEq_trans (ringEval.equivalence.add_congr (ringEval.arithmetic.pow_zero val) (approxEq_refl _))
      (ringEval.add_zero _)
  have h1Zero : IsZero (ofGaussian 1) := (ringEval.equivalence.isZero_iff _).mpr
    (approxEq_trans (approxEq_symm hEq1) ((ringEval.equivalence.isZero_iff _).mp hZero))
  exact ringEval.embedding.ofGaussian_ne_zero (by decide +kernel : (1 : Canonical) ≠ 0) h1Zero

/-- **Complete Generic Radical-Solvability Biconditional (Local Ball, All Degrees `n : Nat`)**:
For every degree `n : Nat` (with no `1 ≤ n` guard), there exists a finite radical formula
`Phi : RadicalFormula n h` representing a local root branch of `G_n(z, a)` on some nonempty
open ball `B(center, radius)` if and only if `1 ≤ n ∧ n ≤ 4`. -/
theorem generic_radical_solvability_iff (n : Nat) :
    (∃ (h : Nat) (Phi : RadicalFormula n h) (center : Fin n → Canonical)
        (radius : Rational), 0 < radius ∧ RepresentsLocalRootBranch Phi center radius) ↔
      1 ≤ n ∧ n ≤ 4 := by
  constructor
  · rintro ⟨h, Phi, center, radius, hRad, hRep⟩
    cases n with
    | zero => exact False.elim (degree_zero_no_local_root_branch Phi center radius hRep)
    | succ k =>
        by_cases hLe : k + 1 ≤ 4
        · exact ⟨Nat.succ_le_succ (Nat.zero_le k), hLe⟩
        · exact False.elim (topological_abel_ruffini (by omega0 : 5 ≤ k + 1) Phi center hRad hRep)
  · rintro ⟨h1, h4⟩
    obtain ⟨h, Phi, hRep⟩ := low_degree_represents_local_root_branch h1 h4
    exact ⟨h, Phi, fun _ => 0, 1, by decide +kernel, hRep (fun _ => 0) 1⟩

/-- **Generic Radical-Solvability Biconditional (Universal Open Ball, All Degrees `n : Nat`)**:
There exists a single finite radical formula `Phi : RadicalFormula n h` representing a local root
branch of `G_n(z, a)` on EVERY open ball `B(center, radius)` if and only if `1 ≤ n ∧ n ≤ 4`. -/
theorem generic_universal_ball_solvability_iff (n : Nat) :
    (∃ (h : Nat) (Phi : RadicalFormula n h),
        ∀ (center : Fin n → Canonical) (radius : Rational),
          RepresentsLocalRootBranch Phi center radius) ↔
      1 ≤ n ∧ n ≤ 4 := by
  constructor
  · rintro ⟨h, Phi, hAll⟩
    exact (generic_radical_solvability_iff n).mp
      ⟨h, Phi, fun _ => 0, 1, by decide +kernel, hAll (fun _ => 0) 1⟩
  · rintro ⟨h1, h4⟩
    exact low_degree_represents_local_root_branch h1 h4

/-- **Generic Radical-Solvability Biconditional (Global Zariski-Open, All Degrees `n : Nat`)**:
There exists a finite radical formula `Phi : RadicalFormula n h` solving `G_n(z, a) = 0` globally
on a nonempty Zariski-open subset `{a | E(a) ≠ 0}` if and only if `1 ≤ n ∧ n ≤ 4`. -/
theorem generic_zariski_radical_solvability_iff (n : Nat) :
    (∃ (h : Nat) (Phi : RadicalFormula n h), RepresentsZariskiRootBranch Phi) ↔
      1 ≤ n ∧ n ≤ 4 := by
  constructor
  · rintro ⟨h, Phi, E, hENz, hSolves⟩
    exact (generic_universal_ball_solvability_iff n).mp
      ⟨h, Phi, fun c r => representsLocalRootBranch_of_zariski Phi E hENz hSolves c r⟩
  · rintro ⟨h1, h4⟩
    exact low_degree_global_zariski_solves h1 h4

/-- **Complete Generic Radical-Solvability Biconditional (Local Ball ↔ Solvable `S_n`)**:
For every degree `n ≥ 1`, the generic degree-`n` monic polynomial `G_n(z, a)` admits a
local radical formula on some nonempty open ball `B(center, radius)` if and only if the
symmetric group `S_n` is solvable (`∃ d, Action.Trivial (derivedAt (fullSymmetricAction n) d)`). -/
theorem generic_radical_solvability_iff_solvable {n : Nat} (hn : 1 ≤ n) :
    (∃ (h : Nat) (Phi : RadicalFormula n h) (center : Fin n → Canonical)
        (radius : Rational), 0 < radius ∧ RepresentsLocalRootBranch Phi center radius) ↔
      (∃ d : Nat, Action.Trivial (derivedAt (fullSymmetricAction n) d)) :=
  (generic_radical_solvability_iff n).trans
    ⟨fun ⟨_, h4⟩ => (fullSymmetricAction_solvable_iff n).mpr h4,
     fun hSolv => ⟨hn, (fullSymmetricAction_solvable_iff n).mp hSolv⟩⟩

/-- **Generic Radical-Solvability Biconditional (Universal Ball ↔ Solvable `S_n`)**:
For every degree `n ≥ 1`, `G_n(z, a)` admits a radical formula representing a local root branch
on EVERY open ball if and only if `S_n` is solvable. -/
theorem generic_universal_ball_solvability_iff_solvable {n : Nat} (hn : 1 ≤ n) :
    (∃ (h : Nat) (Phi : RadicalFormula n h),
        ∀ (center : Fin n → Canonical) (radius : Rational),
          RepresentsLocalRootBranch Phi center radius) ↔
      (∃ d : Nat, Action.Trivial (derivedAt (fullSymmetricAction n) d)) :=
  (generic_universal_ball_solvability_iff n).trans
    ⟨fun ⟨_, h4⟩ => (fullSymmetricAction_solvable_iff n).mpr h4,
     fun hSolv => ⟨hn, (fullSymmetricAction_solvable_iff n).mp hSolv⟩⟩

/-- **Generic Radical-Solvability Biconditional (Global Zariski-Open ↔ Solvable `S_n`)**:
For every degree `n ≥ 1`, `G_n(z, a)` admits a global Zariski-open radical formula if and only
if `S_n` is solvable. -/
theorem generic_zariski_radical_solvability_iff_solvable {n : Nat} (hn : 1 ≤ n) :
    (∃ (h : Nat) (Phi : RadicalFormula n h), RepresentsZariskiRootBranch Phi) ↔
      (∃ d : Nat, Action.Trivial (derivedAt (fullSymmetricAction n) d)) :=
  (generic_zariski_radical_solvability_iff n).trans
    ⟨fun ⟨_, h4⟩ => (fullSymmetricAction_solvable_iff n).mpr h4,
     fun hSolv => ⟨hn, (fullSymmetricAction_solvable_iff n).mp hSolv⟩⟩

end Purelib.Algebra.Radical.Sufficiency

end
