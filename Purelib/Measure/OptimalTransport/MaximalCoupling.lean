module

public import Purelib.Measure.OptimalTransport.LawSolver
public import Purelib.Measure.MaximalCoupling
import Purelib.Measure.Coupling.Law.TotalVariation
import Purelib.Tactic.Ring

/-! The unit mismatch transport problem, its explicit indicator potentials and its maximal coupling. -/

public section

namespace Purelib.Measure.OptimalTransport

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra.LinearProgramming

variable {α : Type} [DecidableEq α]

/-- Transporting mass to another payload costs one, and leaving it in place costs zero. -/
@[expose] def mismatchCost (x y : α) : Rational := if x = y then 0 else 1

/-- Unit mismatch cost integrates to the coupling's probability of unequal payloads. -/
theorem mismatch_cost_eq {μ ν : Distribution α} (w : LawCoupling μ ν) :
    w.transportCost mismatchCost = w.mismatchProbability LawCoupling.equalityRelation := by
  let J := w.coupling.joint
  apply Eq.trans _ (J.expectation_indicator (Coupling.mismatchEvent LawCoupling.equalityRelation))
  apply J.expectation_congr
  intro p
  by_cases eq : p.1 = p.2
  · change (if p.1 = p.2 then (0 : Rational) else 1) =
      (match !decide (p.1 = p.2) with | true => 1 | false => 0)
    rw [ite_eq_left eq, decide_eq_true eq]; rfl
  · change (if p.1 = p.2 then (0 : Rational) else 1) =
      (match !decide (p.1 = p.2) with | true => 1 | false => 0)
    rw [ite_eq_right eq, decide_eq_false eq]; rfl

variable (μ ν : Distribution α)

private abbrev excess := complementEvent (ν.totalVariationEvent μ)

/-- The source potential takes value one exactly where its original singleton mass exceeds the target mass. -/
@[expose] def mismatchPotential (x : α) : Rational := if μ.atomMass x ≤ ν.atomMass x then 0 else 1

private theorem indicator_read (x : α) :
    Distribution.indicator (excess μ ν) x = mismatchPotential μ ν x := by
  change (match !decide (μ.atomMass x ≤ ν.atomMass x) with | true => (1 : Rational) | false => 0) = _
  unfold mismatchPotential
  by_cases le : μ.atomMass x ≤ ν.atomMass x
  · rw [decide_eq_true le, ite_eq_left le]; rfl
  · rw [decide_eq_false le, ite_eq_right le]; rfl

private theorem excess_difference : μ.probability (excess μ ν) - ν.probability (excess μ ν) =
    μ.totalVariationDistance ν := by
  let E := ν.totalVariationEvent μ
  have complement (D : Distribution α) : D.probability (complementEvent E) = 1 - D.probability E := by
    calc
      _ = (D.probability E + D.probability (complementEvent E)) - D.probability E := by ring1
      _ = _ := congrArg (· - D.probability E) (D.probability_add_complement E)
  rw [show excess μ ν = complementEvent E from rfl, complement μ, complement ν]
  exact (show (1 - μ.probability E) - (1 - ν.probability E) = ν.probability E - μ.probability E by ring1).trans
    ((ν.probability_sub_at_totalVariationEvent μ).trans (ν.totalVariationDistance_symm μ))

/-- The strict-excess indicator at the source and its negative at the target are feasible mismatch potentials. -/
def mismatchPotentials (L : μ.IndexedSupport) (R : ν.IndexedSupport) :
    DualPotentials (indexedProblem L R mismatchCost) :=
  { u := fun i => mismatchPotential μ ν (L.label i), v := fun j => -mismatchPotential μ ν (R.label j)
    feasible := fun i j => by
      change mismatchPotential μ ν (L.label i) + -mismatchPotential μ ν (R.label j) ≤
        mismatchCost (L.label i) (R.label j)
      unfold mismatchCost
      by_cases same : L.label i = R.label j
      · rw [ite_eq_left same, same, _root_.add_neg_cancel]
      · rw [ite_eq_right same]
        unfold mismatchPotential
        split <;> split <;> decide +kernel }

/-- The explicit feasible indicator potentials attain the total variation distance. -/
theorem mismatchPotentials_value (L : μ.IndexedSupport) (R : ν.IndexedSupport) :
    (mismatchPotentials μ ν L R).dualValue = μ.totalVariationDistance ν := by
  let f := mismatchPotential μ ν
  have read (D : Distribution α) (I : D.IndexedSupport) :
      I.masses.mean (fun i => f (I.label i)) = D.probability (excess μ ν) :=
    (I.masses.mean_congr fun i => (indicator_read μ ν (I.label i)).symm).trans
      ((I.expectation_mean _).symm.trans (D.expectation_indicator _))
  change L.masses.mean (fun i => f (L.label i)) + R.masses.mean (fun j => -f (R.label j)) = _
  rw [R.masses.mean_neg, read μ L, read ν R]
  exact excess_difference μ ν

/-- The library's maximal coupling attains the unit-cost transport minimum, equal to total variation. -/
theorem maximalCoupling_optimal :
    (μ.maximalLawCoupling ν).transportCost mismatchCost = μ.totalVariationDistance ν ∧
    ∀ w : LawCoupling μ ν, (μ.maximalLawCoupling ν).transportCost mismatchCost ≤ w.transportCost mismatchCost := by
  have cost := (mismatch_cost_eq (μ.maximalLawCoupling ν)).trans (μ.maximalLawCoupling_mismatchProbability ν)
  exact ⟨cost, fun w => cost.trans_le
    (w.totalVariationDistance_le_mismatchProbability.trans_eq (mismatch_cost_eq w).symm)⟩

/-- The rational LP solver attains the same value as the explicit maximal coupling. -/
theorem optimal_mismatch_eq_totalVariation :
    (solveLawCoupling μ ν mismatchCost).law.transportCost mismatchCost = μ.totalVariationDistance ν :=
  let solved := solveLawCoupling μ ν mismatchCost
  let maximal := maximalCoupling_optimal μ ν
  le_antisymm ((solved.optimal mismatchCost (μ.maximalLawCoupling ν)).trans_eq maximal.1)
    (maximal.1.symm.trans_le (maximal.2 solved.law))

end Purelib.Measure.OptimalTransport
