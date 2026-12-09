module

import Purelib.Measure.OptimalTransport.MaximalCoupling
meta import Purelib.Measure.OptimalTransport.MaximalCoupling
import Purelib.Data.Rat.Distance.Basic
meta import Purelib.Data.Rat.Distance.Basic

/-! Signed transport costs, attained dual values, total variation, and mismatch vs distance on the rational line. -/

namespace TestPurelib.Measure.OptimalTransport

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Distance (rationalSeparation)
open Purelib.GameTheory
open Purelib.Measure
open Purelib.Measure.OptimalTransport

private def problem : TransportProblem 2 2 :=
  { mu := ⟨fun i => if i.val = 0 then 1 / 4 else 3 / 4, by decide +kernel, by decide +kernel⟩
    nu := ⟨fun _ => 1 / 2, by decide +kernel, by decide +kernel⟩
    cost := fun i j => if i = j then -1 else 1 }

private def exactPlan : TransportPlan problem :=
  ⟨fun i j => if i.val = 0 ∧ j.val = 1 then 0 else if i.val = 1 ∧ j.val = 1 then 1 / 2 else 1 / 4,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

private def potentials : DualPotentials problem :=
  ⟨fun i => if i.val = 0 then -1 else 1, fun j => if j.val = 0 then 0 else -2, by decide +kernel⟩

private def exactAnswer : OptimalTransportCertificate problem := ⟨exactPlan, potentials, by decide +kernel⟩

private def solverAgrees : Bool :=
  let actual := solveOptimalTransport problem
  decide (actual.plan.totalCost = -(1 / 2 : Rational)) &&
    decide (actual.potentials.dualValue = exactAnswer.plan.totalCost) &&
    (List.ofFn (fun i => List.ofFn (actual.plan.pi i)) == List.ofFn (fun i => List.ofFn (exactPlan.pi i)))

private def half : SimplexVector 2 := ⟨fun _ => 1 / 2, by decide +kernel, by decide +kernel⟩
private def xs (i : Fin 2) : Rational := if i.val = 0 then 0 else 2
private def ys (j : Fin 2) : Rational := if j.val = 0 then 1 else 3
private def source : Distribution Rational := Distribution.ofSimplex half xs
private def target : Distribution Rational := Distribution.ofSimplex half ys

private def L : source.IndexedSupport :=
  ⟨2, xs, by change ∀ i j : Fin 2, xs i = xs j → i = j; decide +kernel, half,
    Distribution.ofSimplex_expectation half xs⟩

private def R : target.IndexedSupport :=
  ⟨2, ys, by change ∀ i j : Fin 2, ys i = ys j → i = j; decide +kernel, half,
    Distribution.ofSimplex_expectation half ys⟩

private abbrev line := indexedProblem L R rationalSeparation

private def alignedPlan : TransportPlan line :=
  ⟨fun i j => if i.val = j.val then 1 / 2 else 0, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def crossedPlan : TransportPlan line :=
  ⟨fun i j => if i.val = j.val then 0 else 1 / 2, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def distancePotentials : DualPotentials line := ⟨fun i => -xs i, ys, by decide +kernel⟩

private def mismatchLower : DualPotentials (indexedProblem L R mismatchCost) :=
  ⟨fun _ => 1, fun _ => 0, by decide +kernel⟩

private def aligned : LawCoupling source target := alignedPlan.lawCoupling L R rationalSeparation
private def crossed : LawCoupling source target := crossedPlan.lawCoupling L R rationalSeparation

private theorem all_mismatch (w : LawCoupling source target) :
    w.mismatchProbability LawCoupling.equalityRelation = 1 := by
  have lower := mismatchLower.law_bound L R mismatchCost w
  have exactValue : mismatchLower.dualValue = 1 := by decide +kernel
  exact le_antisymm (w.mismatchProbability_le_one _) (exactValue.symm.trans_le (lower.trans_eq (mismatch_cost_eq w)))

private theorem line_comparison :
    aligned.mismatchProbability LawCoupling.equalityRelation =
      crossed.mismatchProbability LawCoupling.equalityRelation ∧
    aligned.transportCost rationalSeparation = 1 ∧ crossed.transportCost rationalSeparation = 2 ∧
    aligned.transportCost rationalSeparation < crossed.transportCost rationalSeparation := by
  have a := (alignedPlan.lawCost L R rationalSeparation).trans (by decide +kernel : alignedPlan.totalCost = 1)
  have b := (crossedPlan.lawCost L R rationalSeparation).trans (by decide +kernel : crossedPlan.totalCost = 2)
  exact ⟨(all_mismatch aligned).trans (all_mismatch crossed).symm, a, b,
    a.trans_lt ((by decide +kernel : (1 : Rational) < 2).trans_eq b.symm)⟩

#guard solverAgrees
#guard decide ((solveLawCoupling source target rationalSeparation).law.transportCost rationalSeparation = 1)
#guard decide ((solveLawCoupling source target mismatchCost).law.transportCost mismatchCost = 1)

example : (source.maximalLawCoupling target).transportCost mismatchCost = source.totalVariationDistance target :=
  (maximalCoupling_optimal source target).1

example : aligned.transportCost rationalSeparation < crossed.transportCost rationalSeparation := line_comparison.2.2.2

example (w : LawCoupling source target) :
    aligned.transportCost rationalSeparation ≤ w.transportCost rationalSeparation :=
  line_comparison.2.1.trans_le ((by decide +kernel : (1 : Rational) = distancePotentials.dualValue).trans_le
    (distancePotentials.law_bound L R rationalSeparation w))

example (d : DualPotentials problem) : d.dualValue ≤ exactAnswer.potentials.dualValue :=
  exactAnswer.dual_optimal d

example (other : OptimalTransportCertificate problem) : exactAnswer.plan.totalCost = other.plan.totalCost :=
  exactAnswer.value_eq other

example : exactAnswer.potentials.u 0 + exactAnswer.potentials.v 0 = problem.cost 0 0 :=
  exactAnswer.complementary_slackness 0 0 (by decide +kernel)

example (w : OptimalLawCoupling source target rationalSeparation) :
    (solveLawCoupling source target rationalSeparation).law.transportCost rationalSeparation =
      w.law.transportCost rationalSeparation :=
  (solveLawCoupling source target rationalSeparation).value_eq rationalSeparation w

end TestPurelib.Measure.OptimalTransport
