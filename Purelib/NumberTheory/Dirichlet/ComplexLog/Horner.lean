module

public import Purelib.NumberTheory.Dirichlet.ComplexLog.Series
public import Purelib.Calculus.Analytic.ComplexVal.Channel
public import Purelib.Calculus.Analytic.ComplexVal.Cursor
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Logarithm.Local.Primitive
public import Purelib.Approximation.Rat.Logarithm.Reduction
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Calculus.Analytic.ComplexVal.CCL
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Logarithm.Local.Horner.Polynomial
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Algebra.NatCast
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Nat.Order
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Exact odd Taylor terms and analytic agreement of the local CCL logarithm on its certified disk. -/

public section
namespace Purelib.NumberTheory.Dirichlet

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Rational.Geometric.Search
open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.RationalEmbedding (realPoint normSq_realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

private theorem partialSum_pairs (R : Rational) (pos : 0 < R) (small : R < 1) (z : Basic.Canonical) (n : Nat) :
    (twoAtanhRat R pos small).partialSumG z (2 * n) = Prefix.sum (Horner.Polynomial.localLogTerm z) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let E := twoAtanhRat R pos small
    have even : (2 * n) % 2 ≠ 1 := by omega0
    have odd : (2 * n + 1) % 2 = 1 := by omega0
    rw [Nat.mul_succ]
    change (E.partialSumG z (2 * n) + E.coeff (2 * n) * (z - E.center) ^ (2 * n)) +
      E.coeff (2 * n + 1) * (z - E.center) ^ (2 * n + 1) = _
    dsimp only [E]
    rw [ih, twoAtanhRat_center, Basic.sub_zero, twoAtanhRat_coeff, twoAtanhRat_coeff,
      ite_eq_right even, ite_eq_left odd, Basic.zero_mul, Basic.add_zero, Prefix.sum_succ]
    apply congrArg (_ + ·)
    rw [NatCast.add, NatCast.mul]
    exact Scale.scalar_mul_eq_scale _ _

/-- At depth `j` the complex logarithm Horner program reads the first `2 * (j + 1)` Dirichlet coefficients.

Each even term vanishes, and the remaining Gaussian monomials retain their exact rational odd denominators. -/
theorem twoAtanhRat_horner_sample (R : Rational) (pos : 0 < R) (small : R < 1) (z : Basic.Canonical) (j : Nat) :
    Horner.Sample.sample z j = (twoAtanhRat R pos small).partialSumG z (2 * (j + 1)) :=
  (Horner.Polynomial.complexLog_sample_eq_sum z j).trans (partialSum_pairs R pos small z (j + 1)).symm

/-- Every local Horner logarithm agrees with analytic evaluation of its odd Dirichlet series on any admissible disk. -/
def twoAtanhRat_toLocalHorner (R : Rational) (pos : 0 < R) (small : R < 1) (z : Basic.Canonical)
    (safe : Norm.Basic.normSq z ≤ 1 / 9) (ρ : Rational) (nonneg : 0 ≤ ρ)
    (within : ρ < (twoAtanhRat R pos small).toAnalytic.radius)
    (bound : Norm.Basic.normSq (z - (twoAtanhRat R pos small).toAnalytic.center) ≤ ρ ^ 2) :
    Equivalence.NamedEquivalent ((twoAtanhRat R pos small).toAnalytic.evalG z ρ nonneg within bound).toChannel.name
      (Primitive.source z safe).toApproximation.toNamed := by
  let E := twoAtanhRat R pos small
  let value := E.toAnalytic.evalG z ρ nonneg within bound
  have inner : ρ < E.radius := within.trans_eq (RatAnalyticElement.toAnalytic_radius E)
  apply value.sampledChannel_equivalent.symm.trans
  apply Equivalence.Equivalent.toNamed (left := value.geometric.toApproximation)
    (right := (Primitive.source z safe).toApproximation)
  constructor
  intro a b target positive
  let k := firstQuarterBelow 4 a target
  let e := sampleTolerance k
  let m := E.evalCutoff ρ e
  refine ⟨k, max b m, firstQuarterBelow_ge .., Purelib.Data.Nat.Order.le_max_left _ _, ?_⟩
  intro i j hi hj
  have after := (Purelib.Data.Nat.Order.le_max_right b m).trans hj
  have depth : m ≤ 2 * (j + 1) := by omega0
  have tail := E.evalG_toAnalytic_tail_bound z ρ nonneg within bound (2 * (j + 1))
  have near := normLe_sub_trans (normLe_approx_sub value _ (sampleTolerance_pos i))
    (normLe_mono tail (E.tailBound_le_eps nonneg inner (sampleTolerance_pos k) depth))
  have close := (normLe_ofGaussian_iff _ near.1).mp (normLe_of_eqv (eqv_symm (ofGaussian_sub _ _)) near)
  change Norm.Basic.normSq (_ - Horner.Sample.sample z j) < target
  rw [twoAtanhRat_horner_sample R pos small]
  apply close.trans_lt
  calc
    _ ≤ (e + e) ^ 2 := Arithmetic.pow_le_pow_direct near.1
      (Arithmetic.add_le_add_right_direct (sampleTolerance_antitone hi) e) 2
    _ = 4 * e ^ 2 := by ring1
    _ = _ := sampleTolerance_budget k
    _ < target := firstQuarterBelow_accurate _ (by decide) _ _ positive

private theorem real_le_third {x : Rational} (safe : Norm.Basic.normSq (realPoint x) ≤ 1 / 9) : x ≤ 1 / 3 :=
  Arithmetic.nonnegative_le_of_sq_le_sq (by decide : (0 : Rational) ≤ 1 / 3)
    ((normSq_realPoint x).symm.trans_le (safe.trans_eq (by decide)))

/-- Every real point in the certified local logarithm disk lies strictly below one. -/
theorem real_lt_one_of_safe {x : Rational} (safe : Norm.Basic.normSq (realPoint x) ≤ 1 / 9) : x < 1 :=
  (real_le_third safe).trans_lt (by decide)

/-- At a nonnegative real Cayley argument the local logarithm reads the sharp value of the odd analytic series. -/
theorem twoAtanhSeries_horner_readback (x : Rational) (nonneg : 0 ≤ x)
    (safe : Norm.Basic.normSq (realPoint x) ≤ 1 / 9) (bits : Nat) :
    Eqv (ofChannel (Name.Coherent.CoherentNamed.ofApproximation
      (Primitive.source (realPoint x) safe).toApproximation) bits)
      (twoAtanhSeries x nonneg (real_lt_one_of_safe safe)) := by
  let E := twoAtanhRat (1 / 2) (by decide) (by decide)
  have half : x < 1 / 2 := (real_le_third safe).trans_lt (by decide)
  have within : x < E.toAnalytic.radius := by
    rw [RatAnalyticElement.toAnalytic_radius, twoAtanhRat_radius]; exact half
  have bound : Norm.Basic.normSq (realPoint x - E.toAnalytic.center) ≤ x ^ 2 := by
    rw [RatAnalyticElement.toAnalytic_center, twoAtanhRat_center, Basic.sub_zero, normSq_realPoint]
  let value := E.toAnalytic.evalG (realPoint x) x nonneg within bound
  have same : Eqv (twoAtanhSeries x nonneg (real_lt_one_of_safe safe)) value := by
    dsimp only [value]
    rw [AnalyticElement.evalG_eq_eval]
    exact twoAtanhSeries_eqv_eval x _ nonneg half (by decide)
  have named := twoAtanhRat_toLocalHorner (1 / 2) (by decide) (by decide) (realPoint x) safe x nonneg within bound
  exact eqv_trans (ofChannel_congr named.symm bits bits) (eqv_trans (ofChannel_toChannel value bits) (eqv_symm same))

/-- Exponentiating a finite-bit local logarithm at a nonnegative Cayley argument recovers its rational endpoint. -/
private theorem expVal_horner_nonneg (x : Rational) (nonneg : 0 ≤ x)
    (safe : Norm.Basic.normSq (realPoint x) ≤ 1 / 9) (bits : Nat) :
    Eqv (expVal (ofChannel (Name.Coherent.CoherentNamed.ofApproximation
      (Primitive.source (realPoint x) safe).toApproximation) bits))
      (ofGaussian (realPoint ((1 + x) / (1 - x)))) :=
  eqv_trans (expVal_congr (twoAtanhSeries_horner_readback x nonneg safe bits))
    (expVal_twoAtanhSeries nonneg (real_lt_one_of_safe safe))

/-- The sharp real local logarithm reads the native odd Horner source on its certified disk. -/
@[expose] def localLogVal (x : Rational) (safe : Norm.Basic.normSq (realPoint x) ≤ 1 / 9) (bits : Nat) : ComplexVal :=
  ofChannel (Name.Coherent.CoherentNamed.ofApproximation (Primitive.source (realPoint x) safe).toApproximation) bits

private theorem realPoint_neg (x : Rational) : realPoint (-x) = -realPoint x := by
  apply Basic.ext
  · rfl
  · change (0 : Rational) = -0
    decide

/-- Negating a real point preserves membership in the certified local logarithm disk. -/
theorem reflected_safe {x : Rational} (safe : Norm.Basic.normSq (realPoint x) ≤ 1 / 9) :
    Norm.Basic.normSq (realPoint (-x)) ≤ 1 / 9 := by
  rw [realPoint_neg, Norm.Basic.normSq_neg]
  exact safe

/-- Negating the Cayley argument negates the sharp readback, also when the two requests emit different bit counts. -/
theorem localLogVal_neg (x : Rational) (safe : Norm.Basic.normSq (realPoint x) ≤ 1 / 9) (bits reflected : Nat) :
    Eqv (localLogVal (-x) (reflected_safe safe) reflected) (neg (localLogVal x safe bits)) := by
  let a := Primitive.source (realPoint x) safe
  let b := Primitive.source (realPoint (-x)) (reflected_safe safe)
  let base := Name.Coherent.CoherentNamed.ofApproximation a.toApproximation
  let opposite := Name.Coherent.CoherentNamed.ofApproximation b.toApproximation
  have names : Equivalence.NamedEquivalent opposite.name base.neg.name :=
    Geometric.Coherent.Comparison.geometricTarget_equivalent_statefulNeg a b (fun j => by
      change Horner.Sample.sample (realPoint (-x)) j = -Horner.Sample.sample (realPoint x) j
      rw [realPoint_neg, Horner.Sample.sample_neg])
  exact eqv_trans (ofChannel_congr names reflected bits) (ofChannel_neg base bits bits)

private theorem negRead {x : Rational} (safe : Norm.Basic.normSq (realPoint x) ≤ 1 / 9) (bits : Nat) :
    Eqv (localLogVal x safe bits) (neg (localLogVal (-x) (reflected_safe safe) bits)) :=
  eqv_trans (eqv_symm (neg_neg_eqv _)) (neg_congr (eqv_symm (localLogVal_neg x safe bits bits)))

/-- Exponentiating any signed real local logarithm recovers its exact Cayley endpoint throughout the closed chart. -/
theorem expVal_horner_cayley (x : Rational) (safe : Norm.Basic.normSq (realPoint x) ≤ 1 / 9) (bits : Nat) :
    Eqv (expVal (localLogVal x safe bits)) (ofGaussian (realPoint ((1 + x) / (1 - x)))) := by
  by_cases nonneg : 0 ≤ x
  · exact expVal_horner_nonneg x nonneg safe bits
  · have positive : 0 ≤ -x := (show (0 : Rational) = -0 by decide).trans_le
      (Arithmetic.neg_le_neg_direct (le_of_not_ge nonneg))
    have opposite := reflected_safe safe
    have h₁ := Arithmetic.sub_pos_direct ((real_le_third safe).trans_lt (by decide : (1 / 3 : Rational) < 1))
    have h₂ := Arithmetic.sub_pos_direct ((real_le_third opposite).trans_lt (by decide : (1 / 3 : Rational) < 1))
    have factor : 1 - -x = 1 + x := congrArg (fun t : Rational => 1 + t) (_root_.neg_neg x)
    have reciprocal : ((1 + -x) / (1 - -x)) * ((1 + x) / (1 - x)) = 1 := by
      rw [factor, show 1 + -x = 1 - x from rfl, Fraction.Field.div_mul_div_direct]
      let d := (1 + x) * (1 - x)
      have nz : d ≠ 0 := (Arithmetic.mul_pos_direct (factor ▸ h₂) h₁).ne'
      apply Fraction.Field.mul_right_cancel_of_ne nz
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ nz, Fraction.Field.one_mul, Fraction.Field.mul_comm]
    apply eqv_trans (expVal_congr (negRead safe bits))
    apply expVal_neg_of_exact (expVal_horner_nonneg (-x) positive opposite bits)
    exact (RationalEmbedding.coordinate_mul _ _).symm.trans
      (congrArg realPoint reciprocal)

/-- Every real local logarithm has a real sharp readback, on both sides of the chart. -/
theorem localLogVal_isReal (x : Rational) (safe : Norm.Basic.normSq (realPoint x) ≤ 1 / 9) (bits : Nat) :
    IsRealVal (localLogVal x safe bits) := by
  have nonnegative (y : Rational) (hy : 0 ≤ y) (bound : Norm.Basic.normSq (realPoint y) ≤ 1 / 9) :
      IsRealVal (localLogVal y bound bits) :=
    IsRealVal.of_eqv (twoAtanhSeries_horner_readback y hy bound bits)
      (twoAtanhSeries_isReal y hy (real_lt_one_of_safe bound))
  by_cases hx : 0 ≤ x
  · exact nonnegative x hx safe
  · have hy : 0 ≤ -x := (show (0 : Rational) = -0 by decide).trans_le (Arithmetic.neg_le_neg_direct (le_of_not_ge hx))
    exact IsRealVal.of_eqv (negRead safe bits) (nonnegative (-x) hy (reflected_safe safe)).neg

/-- Exponentiating the local logarithm of a normalized rational with `y + 1 ≠ 0` recovers that rational exactly. -/
theorem expVal_localLogVal_reduced (y : Rational) (defined : y + 1 ≠ 0)
    (safe : Norm.Basic.normSq (realPoint (Purelib.Approximation.Rat.Logarithm.Reduction.reducedArgument y)) ≤ 1 / 9)
    (bits : Nat) : Eqv (expVal (localLogVal _ safe bits)) (ofGaussian (realPoint y)) := by
  have inverse := expVal_horner_cayley _ safe bits
  rw [Purelib.Approximation.Rat.Logarithm.Reduction.cayley_reducedArgument defined] at inverse
  exact inverse

end Purelib.NumberTheory.Dirichlet
