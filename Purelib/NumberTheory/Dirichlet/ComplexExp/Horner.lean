module

public import Purelib.NumberTheory.Dirichlet.ComplexExp.Series
public import Purelib.Calculus.Analytic.ComplexVal.Channel
public import Purelib.Calculus.Analytic.ComplexVal.Cursor
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Exponential.Taylor.Basic
public import Purelib.Approximation.Gaussian.Exponential.Progressive.Local.Name
public import Purelib.Data.Gaussian.Basic
import Purelib.Calculus.Analytic.ComplexVal.CCL
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Process.Coherence.Sampling
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Exponential.Progressive.Local.Sampling
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Exponential.Horner.Taylor
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Scale

/-! Exact Horner readback and sharp analytic agreement for the local exponential on Gaussian rationals. -/

public section
namespace Purelib.NumberTheory.Dirichlet

open Purelib.Algebra.FiniteSum
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Rational.Geometric.Search
open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

private theorem factorial_eq (n : Nat) : Nat.factorial n = Purelib.Data.Nat.Factorial.Basic.factorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n + 1) * Nat.factorial n = _
    rw [ih, Purelib.Data.Nat.Factorial.Basic.factorial_succ, Nat.mul_comm]

/-- The degree-`n` Horner polynomial is the first `n + 1` terms of the exact Dirichlet exponential series. -/
theorem expRat_partialSumG (R : Rational) (pos : 0 < R) (z : Basic.Canonical) (n : Nat) :
    (expRat R pos).partialSumG z (n + 1) = Taylor.Basic.truncatedExp z n := by
  induction n with
  | zero =>
    rw [RatAnalyticElement.partialSumG, Prefix.sum_succ, Prefix.sum_zero, expRat_coeff, pow_zero,
      Basic.mul_one, Basic.zero_add]
    rfl
  | succ n ih =>
    change Prefix.sum _ ((n + 1) + 1) = _
    rw [Prefix.sum_succ]
    change (expRat R pos).partialSumG z (n + 1) + _ = _
    rw [ih, Taylor.Basic.truncatedExp_succ, expRat_coeff, expRat_center, Basic.sub_zero]
    apply congrArg (_ + ·)
    rw [factorial_eq]
    exact Scale.scalar_mul_eq_scale _ _

/-- Every finite unit-disk Horner sample has the tail bound of the original Dirichlet majorant at radius one. -/
private theorem horner_tail (z : Basic.Canonical) (unit : Norm.Basic.normSq z ≤ 1) (j : Nat) :
    NormLe (sub (seriesExp (ofGaussian z)) (ofGaussian (Horner.Sample.sample z j)))
      ((expRat 2 (by decide)).tailBound 1 (j + 2)) := by
  let E := expRat 2 (by decide)
  have within : (1 : Rational) < E.toAnalytic.radius := by
    rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; decide
  have onDisk : Norm.Basic.normSq (z - E.toAnalytic.center) ≤ (1 : Rational) ^ 2 := by
    rw [RatAnalyticElement.toAnalytic_center, expRat_center, Basic.sub_zero]
    exact unit
  have same : Eqv (seriesExp (ofGaussian z)) (E.toAnalytic.evalG z 1 (by decide) within onDisk) := by
    rw [AnalyticElement.evalG_eq_eval]
    exact seriesExp_eqv_eval _ 2 1 (by decide) (by decide) (by decide)
      ((normLe_ofGaussian_iff z (r := 1) (by decide)).mpr unit)
  rw [Horner.Taylor.sample_eq_truncatedExp, ← expRat_partialSumG 2 (by decide)]
  exact normLe_of_eqv (sub_congr (eqv_symm same) (eqv_refl _))
    (E.evalG_toAnalytic_tail_bound z 1 (by decide) within onDisk (j + 2))

/-- The native local exponential of a coherent unit-disk input agrees with sharp analytic evaluation.

The comparison pays the canonical input witness, analytic Lipschitz error and polynomial tail independently.
The number of cursor bits used to read the analytic input is arbitrary. -/
def seriesExp_toLocalHorner_ofChannel (channel : Name.Coherent.CoherentNamed) (domain : Name.UnitDisk channel.name)
    (bits : Nat) : Equivalence.NamedEquivalent (seriesExp (ofChannel channel bits)).toChannel.name
      (Progressive.Local.Name.named channel.name domain) := by
  let x := ofChannel channel bits
  let result := seriesExp x
  let E := expRat 2 (by decide)
  have rho : (1 : Rational) < E.radius := by rw [expRat_radius]; decide
  have xUnit : NormLe x 1 := normLe_ofChannel_of_possible channel bits (by decide)
    (fun _ possible => domain.possible_unit possible)
  apply result.sampledChannel_equivalent.symm.trans
  apply Equivalence.Equivalent.toNamed (left := result.geometric.toApproximation)
    (right := Progressive.Local.Name.approximation channel.name domain)
  constructor
  intro a b target pos
  let c := 2 + expLipConst 1
  let k := firstQuarterBelow (c ^ 2) a target
  let e := sampleTolerance k
  have he := sampleTolerance_pos k
  let m := E.evalCutoff 1 e
  let payment := e ^ 2 / 4
  have hp : 0 < payment := Field.div_pos_direct (Arithmetic.pow_pos_direct he 2) (by decide)
  let l := firstQuarterBelow 1 (max b m) (channel.coherent.accuracyRequest payment)
  have starts : max b m ≤ l := firstQuarterBelow_ge ..
  refine ⟨k, l, firstQuarterBelow_ge .., (Purelib.Data.Nat.Order.le_max_left _ _).trans starts, ?_⟩
  intro i j hi hj
  let q := Name.Sampling.Exp.inputSample channel.name j
  have qUnit := Progressive.Local.Sampling.inputSample_unit domain j
  let s := Process.Sampling.stateAt channel.name.process channel.name.state j
  have paid := channel.coherent.stateAt_allowance_lt channel.name.state j payment hp
    ((Geometric.QuarterRadius.quarterRadius_antitone (by decide) hj).trans_lt
      (firstQuarterBelow_accurate 1 (by decide) _ _ (channel.coherent.accuracyRequest_pos hp)))
  have move : NormLe (sub x (ofGaussian q)) e := normLe_ofChannel_sub_reading channel bits
    (channel.name.process.witness s).property he.le paid.le
  have lip := seriesExp_lipschitz xUnit
    ((normLe_ofGaussian_iff q (by decide : (0 : Rational) ≤ 1)).mpr qUnit) move
  have hm : m ≤ j + 2 := (((Purelib.Data.Nat.Order.le_max_right b m).trans starts).trans hj).trans
    (Nat.le_add_right j 2)
  have tail := normLe_mono (horner_tail q qUnit j) (E.tailBound_le_eps (by decide) rho he hm)
  have near := normLe_sub_trans (normLe_approx_sub result _ (sampleTolerance_pos i)) (normLe_sub_trans lip tail)
  have bound := (normLe_ofGaussian_iff _ near.1).mp (normLe_of_eqv (eqv_symm (ofGaussian_sub _ _)) near)
  change Norm.Basic.normSq (_ - Horner.Sample.sample q j) < target
  apply bound.trans_lt
  calc
    _ ≤ (e + (e * expLipConst 1 + e)) ^ 2 := Arithmetic.pow_le_pow_direct near.1
      (Arithmetic.add_le_add_right_direct (sampleTolerance_antitone hi) _) 2
    _ = (c * e) ^ 2 := by dsimp only [c]; ring1
    _ = Geometric.QuarterRadius.quarterRadius (c ^ 2) k := by
      rw [Fraction.Field.mul_pow_direct, sampleTolerance_sq, Geometric.QuarterRadius.quarterRadius_eq_mul_pow,
        Geometric.QuarterRadius.quarterRadius_eq_mul_pow, _root_.one_mul]
    _ < target := firstQuarterBelow_accurate _ (Arithmetic.sq_nonneg_direct _) _ _ pos

end Purelib.NumberTheory.Dirichlet
