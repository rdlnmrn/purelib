module

import Purelib.Dynamics.Interval.Stability
import Purelib.Examples.Dynamics.Interval.ThreeCycle.Validated
import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Tactic.Ring

/-!
# Regressions for orbit multipliers, perturbation persistence, and logistic period-doubling

Checks:
1. Quantified `OrbitMultiplier.ofPeriodicOrbit` chain-rule and `Q_n'(x_0) ≃ λ - 1`
   contracts on arbitrary validated inputs and periods `n > 0`.
2. Quantified `persistUnderPerturbation` contract preserving bracket, orientation,
   and half slope floor under certified endpoint and derivative perturbations.
3. Quantified logistic period-doubling bifurcation across `r = 3` (attracting for
   `1 < r < 3`, exact `λ = -1` at `r = 3`, repelling + attracting born period-2
   orbit for `3 < r` with `r^2 - 2*r < 5`).
4. Concrete `check : IO Unit` testing `OrbitMultiplier` on `quadraticOrbit 3`,
   logistic hyperbolicity at `r = 2, 3, 13/4`, and `persistUnderPerturbation`
   on the fixed point of `P_2(x) = 2x(1-x)` perturbed to `r = 21/10`.
-/

namespace TestPurelib.Dynamics.Interval.Stability

open Purelib.Data.Gaussian.Basic (Canonical ext)
open Purelib.Data.Gaussian.Cast.CoordinateTaylor (ofCoordinate)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative (derivative eval_derivative)
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial eval_gaussianPolynomial)
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration (returnTable ofAscending_returnAscending)
open Purelib.Polynomial.Ascending.Rational.Iteration.Degree (eval_returnPolynomial)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Dynamics.Interval
open Purelib.Dynamics.Interval.Stability
open Purelib.Dynamics.Interval.Stability.LogisticBifurcation
open Purelib.Examples.Dynamics.Interval.ThreeCycle

/-- Quantified multiplier contract: chain rule and `Q_n'(x_0) ≃ λ - 1` for every period `n > 0`
across `PeriodicOrbit`, `MarkovOrbit`, and `MinimalOrbit`. -/
theorem multiplier_contract (input : Input) (n : Nat) (positive : 0 < n) :
    let orb := PeriodThree.construct input n positive
    let mult := OrbitMultiplier.ofPeriodicOrbit orb
    let minOrb := Sharkovsky.MinimalOrbit.ofPeriodicOrbit orb
    let multMin := OrbitMultiplier.ofMinimalOrbit minOrb
    Nonempty (NamedEquivalent mult.value.name (chainProduct input.polynomial n orb.base).name) ∧
      Nonempty (NamedEquivalent
        (Horner.polynomialEval (derivative (returnTable input.polynomial n).gaussian) orb.base).name
        (mult.value.add (Coherence.exact 1).neg).name) ∧
      Nonempty (NamedEquivalent multMin.value.name (chainProduct input.polynomial n minOrb.base).name) := by
  intro orb mult minOrb multMin
  exact ⟨⟨mult.chainRule⟩, ⟨mult.returnDerivativeEq⟩, ⟨multMin.chainRule⟩⟩

/-- Quantified `OrbitMultiplier.ofMarkovOrbit` contract. -/
theorem markov_multiplier_contract {polynomial : CoefficientPolynomial} {k : Nat}
    {partition : Markov.OrderedPartition k} {graph : Markov.MarkovGraph polynomial partition}
    {n : Nat} {pos : 0 < n} {cycle : Markov.AdmissibleCycle graph n pos}
    (orb : Markov.MarkovOrbit cycle) :
    Nonempty (NamedEquivalent (OrbitMultiplier.ofMarkovOrbit orb).value.name
      (chainProduct polynomial n orb.base).name) :=
  ⟨(OrbitMultiplier.ofMarkovOrbit orb).chainRule⟩

/-- Quantified `PersistedOrbit.returns` and `uniqueInBracket` uniqueness contract. -/
theorem persisted_returns_and_unique_contract {perturbed : CoefficientPolynomial} {n : Nat}
    {sourceBracket : Purelib.Data.Rat.Interval.Bounds} {increasing : Bool} {halfSlope : Rational}
    (orb : PersistedOrbit perturbed n sourceBracket increasing halfSlope)
    {y : Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed}
    (yReal : NamedEquivalent y.name y.conj.name)
    (yLo : EndpointCover.Weak (Stability.ratChan sourceBracket.lower) y)
    (yHi : EndpointCover.Weak y (Stability.ratChan sourceBracket.upper))
    (yZero : NamedEquivalent
      (Horner.polynomialEval (returnTable perturbed n).gaussian y).name (Coherence.exact 0).name) :
    Nonempty (NamedEquivalent
      (Purelib.Polynomial.Ascending.Rational.Iteration.iterateChannel perturbed n orb.channel).name
      orb.channel.name) ∧
    Nonempty (NamedEquivalent y.name orb.channel.name) :=
  ⟨⟨orb.returns⟩, ⟨orb.uniqueInBracket yReal yLo yHi yZero⟩⟩

/-- Quantified persistence contract: every monotone return bracket persists under
explicit endpoint and slope perturbations with preserved bracket and half slope floor. -/
theorem persistence_contract {polynomial perturbed : CoefficientPolynomial} {n : Nat}
    (b : MonotoneReturnBracket polynomial n)
    (endpointClose :
      -(b.margin / 2) ≤ (returnTable perturbed n).dense.eval b.bracket.lower -
          (returnTable polynomial n).dense.eval b.bracket.lower ∧
      (returnTable perturbed n).dense.eval b.bracket.lower -
          (returnTable polynomial n).dense.eval b.bracket.lower ≤ b.margin / 2 ∧
      -(b.margin / 2) ≤ (returnTable perturbed n).dense.eval b.bracket.upper -
          (returnTable polynomial n).dense.eval b.bracket.upper ∧
      (returnTable perturbed n).dense.eval b.bracket.upper -
          (returnTable polynomial n).dense.eval b.bracket.upper ≤ b.margin / 2)
    (slopeClose :
      ∀ x : Rational, b.bracket.Contains x →
        -(b.slopeFloor / 2) ≤ (derivative (returnTable perturbed n).dense).eval x -
            (derivative (returnTable polynomial n).dense).eval x ∧
        (derivative (returnTable perturbed n).dense).eval x -
            (derivative (returnTable polynomial n).dense).eval x ≤ b.slopeFloor / 2) :
    let p := persistUnderPerturbation b endpointClose slopeClose
    p.preserved.bracket = b.bracket ∧ p.preserved.slopeFloor = b.slopeFloor / 2 := by
  intro p
  exact ⟨p.bracket_eq, p.slopeFloor_eq⟩

/-- Quantified logistic bifurcation contract: for every rational `r` with `3 < r` and
`r^2 - 2*r < 5`, the fixed point is flip-repelling and the born period-2 orbit exists
with exact multiplier `4 + 2*r - r^2` and is strictly attracting. -/
theorem logistic_bifurcation_contract {r : Rational} (gt3 : 3 < r) (inWindow : r ^ 2 - 2 * r < 5) :
    Nonempty (Hyperbolicity (Horner.polynomialEval (multiplierPoly (logisticFamily r) 1)
      (LogisticBifurcation.ratChan (nontrivialFixed r)))) ∧
    Nonempty (BornPeriodTwo r) ∧
    Nonempty (Hyperbolicity (Horner.polynomialEval (multiplierPoly (logisticFamily r) 2)
      (constructBornPeriodTwo gt3).base)) :=
  ⟨⟨fixedPointHyperbolicity_repelling gt3⟩,
   ⟨constructBornPeriodTwo gt3⟩,
   ⟨bornPeriodTwo_attracting gt3 inWindow⟩⟩

private theorem eval_return1_logistic (r x : Rational) :
    (returnTable (logisticFamily r) 1).dense.eval x = r * x * (1 - x) - x := by
  rw [(returnTable (logisticFamily r) 1).dense_eq, (returnTable (logisticFamily r) 1).ascending_eq,
    ofAscending_returnAscending, eval_returnPolynomial]
  exact congrArg (· - x) (scalarEval_logisticFamily r x)

private theorem eval_deriv_return1_logistic (r x : Rational) :
    (derivative (returnTable (logisticFamily r) 1).dense).eval x = r - 1 - 2 * r * x := by
  have hL : (derivative (returnTable (logisticFamily r) 1).dense).eval x =
      ((gaussianPolynomial (derivative (returnTable (logisticFamily r) 1).dense)).eval
        (ofCoordinate x)).re := by
    rw [eval_gaussianPolynomial]; rfl
  rw [hL, eval_gaussian_derivative]
  let q : GaussianPoly := ⟨[realPoint (-r), realPoint (r - 1), realPoint 0]⟩
  have hSame : ∀ z, (gaussianPolynomial (returnTable (logisticFamily r) 1).dense).eval z = q.eval z := by
    have hRet : ∀ u : Rational, (gaussianPolynomial (returnTable (logisticFamily r) 1).dense - q).eval
        (ofCoordinate u) = 0 := fun u => by
      rw [DensePolynomial.eval_sub, eval_gaussianPolynomial, eval_return1_logistic]
      change realPoint (r * u * (1 - u) - u) -
        (((0 * realPoint u + realPoint (-r)) * realPoint u + realPoint (r - 1)) * realPoint u +
          realPoint 0) = 0
      apply ext <;> simp only [realPoint, Canonical.add_re, Canonical.add_im,
        Canonical.sub_re, Canonical.sub_im, Canonical.mul_re, Canonical.mul_im,
        Canonical.zero_re, Canonical.zero_im] <;> ring1
    have hIsZ := isZero_of_real_eval_zero
      (gaussianPolynomial (returnTable (logisticFamily r) 1).dense - q) hRet
    intro z
    have hZ := DensePolynomial.eval_eq_zero_of_isZero hIsZ z
    rw [DensePolynomial.eval_sub] at hZ
    calc _ = (_ - q.eval z) + q.eval z := by
          apply ext <;> simp only [Canonical.add_re, Canonical.add_im,
            Canonical.sub_re, Canonical.sub_im] <;> ring1
      _ = 0 + q.eval z := by rw [hZ]
      _ = q.eval z := by
          apply ext <;> simp only [Canonical.add_re, Canonical.add_im,
            Canonical.zero_re, Canonical.zero_im] <;> ring1
  rw [eval_derivative_eq_of_eval_eq hSame, eval_derivative]
  change ((((0 * realPoint x + realPoint (-r)) * realPoint x + realPoint (r - 1)) * realPoint x + realPoint 0),
    (((0 * realPoint x + 0) * realPoint x + (0 * realPoint x + realPoint (-r))) * realPoint x +
      ((0 * realPoint x + realPoint (-r)) * realPoint x + realPoint (r - 1)))).2.re = r - 1 - 2 * r * x
  simp only [realPoint, Canonical.add_re, Canonical.add_im, Canonical.mul_re, Canonical.mul_im,
    Canonical.zero_re, Canonical.zero_im]
  ring1

/-- Concrete monotone return bracket for the attracting fixed point `x* = 1/2` of
`P_2(x) = 2x(1-x)` on `[3/8, 5/8]`, where `Q_1(3/8) = 3/32 ≥ 1/16`,
`Q_1(5/8) = -5/32 ≤ -1/16`, and `Q_1'(x) = 1 - 4x ≤ -1/2`. -/
private def logisticTwoBracket : MonotoneReturnBracket (logisticFamily 2) 1 where
  bracket := ⟨3 / 8, 5 / 8, by decide⟩
  strict := by decide
  margin := 1 / 16
  marginPos := by decide
  slopeFloor := 1 / 2
  slopeFloorPos := by decide
  increasing := false
  endpointMargin := by
    dsimp only
    rw [eval_return1_logistic, eval_return1_logistic]
    constructor <;> decide
  slopeClearance := fun x hx => by
    rw [eval_deriv_return1_logistic]
    have hGe : (3 : Rational) / 8 ≤ x := hx.1
    have hMul : (4 : Rational) * (3 / 8) ≤ 4 * x := mul_le_mul_of_nonneg_left_direct hGe (by decide)
    have hSub := sub_le_sub_left_direct hMul 1
    have eL : (1 : Rational) - 4 * x = 2 - 1 - 2 * 2 * x := by ring1
    have eR : (1 : Rational) - 4 * (3 / 8) = -(1 / 2) := by decide
    rwa [eL, eR] at hSub

/-- Concrete persistence of the `r = 2` fixed point inside `[3/8, 5/8]` when perturbed to `r = 17/8`. -/
private def persistedLogisticFixed (_ : Unit := ()) :
    PersistedOrbit (logisticFamily (17 / 8)) 1 ⟨3 / 8, 5 / 8, by decide⟩ false ((1 / 2) / 2) :=
  persistUnderPerturbation logisticTwoBracket
    (by
      rw [eval_return1_logistic, eval_return1_logistic, eval_return1_logistic, eval_return1_logistic]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel)
    (fun x hx => by
      rw [eval_deriv_return1_logistic, eval_deriv_return1_logistic]
      have hC1 : ((17 / 8 : Rational) - 1) - (2 - 1) = 1 / 8 := by decide +kernel
      have hC2 : (2 : Rational) * (17 / 8) - 2 * 2 = 1 / 4 := by decide +kernel
      have hDiff : ((17 / 8 : Rational) - 1 - 2 * (17 / 8) * x) - (2 - 1 - 2 * 2 * x) =
          1 / 8 - (1 / 4) * x := by
        calc ((17 / 8 : Rational) - 1 - 2 * (17 / 8) * x) - (2 - 1 - 2 * 2 * x)
            = (((17 / 8 : Rational) - 1) - (2 - 1)) - ((2 * (17 / 8) - 2 * 2)) * x := by ring1
          _ = 1 / 8 - (1 / 4) * x := by rw [hC1, hC2]
      rw [hDiff]
      constructor
      · have hMul := mul_le_mul_of_nonneg_left_direct hx.2 (by decide : (0 : Rational) ≤ 1 / 4)
        have hSub := sub_le_sub_left_direct hMul (1 / 8)
        have hBot : -((1 : Rational) / 2 / 2) ≤ 1 / 8 - 1 / 4 * (5 / 8) := by decide +kernel
        exact hBot.trans hSub
      · have hMul := mul_le_mul_of_nonneg_left_direct hx.1 (by decide : (0 : Rational) ≤ 1 / 4)
        have hSub := sub_le_sub_left_direct hMul (1 / 8)
        have hTop : (1 : Rational) / 8 - 1 / 4 * (3 / 8) ≤ (1 / 2) / 2 := by decide +kernel
        exact hSub.trans hTop)

/-- Concrete runtime verification of `OrbitMultiplier`, logistic bifurcation across `r = 3`,
and quantitative perturbation persistence. -/
public def check : IO Unit := do
  let orb3 := quadraticOrbit 3 (by decide)
  let mult3 := OrbitMultiplier.ofPeriodicOrbit orb3
  match mult3.hyperbolicity with
  | .repellingPos _ => pure ()
  | _ => throw (IO.userError "quadratic three-cycle multiplier was not classified as repellingPos (35/8 > 1)")
  match fixedPointHyperbolicity_attracting (r := 2) (by decide) (by decide) with
  | .attracting _ _ => pure ()
  | _ => throw (IO.userError "logistic fixed point at r = 2 was not attracting")
  match fixedPointHyperbolicity_at_three with
  | .periodDoubling _ => pure ()
  | _ => throw (IO.userError "logistic fixed point at r = 3 was not periodDoubling")
  match fixedPointHyperbolicity_repelling (r := 13 / 4) (by decide) with
  | .repellingNeg _ => pure ()
  | _ => throw (IO.userError "logistic fixed point at r = 13/4 was not repellingNeg")
  match bornPeriodTwo_attracting (r := 13 / 4) (by decide) (by decide) with
  | .attracting _ _ => pure ()
  | _ => throw (IO.userError "born period-2 orbit at r = 13/4 was not attracting")
  let _ := (persistedLogisticFixed ()).channel
  pure ()

end TestPurelib.Dynamics.Interval.Stability
