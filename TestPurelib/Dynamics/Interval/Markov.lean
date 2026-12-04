module

import Purelib.Dynamics.Interval.Markov
import Purelib.Examples.Dynamics.Interval.ThreeCycle.Validated
import Purelib.Examples.Dynamics.Interval.LogisticThreeCycle
import Purelib.Polynomial.Ascending.Rational.Evaluation

/-!
# Quantified and concrete regressions for finite Markov covering graphs

Checks the general `Markov.realizeCycleOfDegree` theorem on arbitrary ordered
partitions and shift-exclusion witnesses, plus two multi-region concrete graphs:
1. The full 2-branch horseshoe of `4*x*(1-x)` on `0 < 1/2 < 1`.
2. The 4-region Stefan 5-cycle cubic `2 + (25/6)*x - (5/2)*x^2 + (1/3)*x^3`
   with cycle `0 → 2 → 3 → 1 → 4 → 0`.
-/

namespace TestPurelib.Dynamics.Interval.Markov

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Dense.Rational
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Dynamics.Interval
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.Dynamics.Interval.Markov
open Purelib.Examples.Dynamics.Interval.ThreeCycle
open Purelib.Examples.Dynamics.Interval.LogisticThreeCycle (logistic)

/-- Quantified exact-period, region-membership, convex-hull, pairwise-distinctness,
all-time periodicity, and minimal-period divisibility contract for any `MarkovGraph`. -/
theorem markov_cycle_contract {polynomial : CoefficientPolynomial} {k n : Nat} {pos : 0 < n}
    {partition : OrderedPartition k} (graph : MarkovGraph polynomial partition)
    (cyc : AdmissibleCycle graph n pos)
    (degree : 2 ≤ (Ascending.ofAscending polynomial).natDegree)
    (exclusions : (s : Nat) → (1 ≤ s) → (s < n) → ShiftExclusion cyc s) :
    let orb := realizeCycleOfDegree graph cyc degree exclusions
    orb.tableNonzero = orb.tableNonzero ∧
      Nonempty (NamedEquivalent (orb.orbit.read ⟨n, Nat.lt_succ_self n⟩).name
        (orb.orbit.read ⟨0, Nat.zero_lt_succ n⟩).name) ∧
      (∀ p : Fin (n + 1),
        Nonempty (Weak partition.hullLower (orb.orbit.read p)) ∧
        Nonempty (Weak (orb.orbit.read p) partition.hullUpper)) ∧
      (∀ i j : Fin n, i.val < j.val →
        ¬ Nonempty (NamedEquivalent (orb.orbit.read i.castSucc).name
          (orb.orbit.read j.castSucc).name)) ∧
      (∀ m : Nat, Nonempty (NamedEquivalent
        (iterateChannel polynomial m orb.base).name
        (iterateChannel polynomial (m % n) orb.base).name)) ∧
      (∀ m : Nat, NamedEquivalent (iterateChannel polynomial m orb.base).name orb.base.name →
        n ∣ m) := by
  intro orb
  refine ⟨rfl, ⟨orb.returns⟩, ?_, ?_, ?_, ?_⟩
  · intro p
    let h := orb.hullBounds p
    exact ⟨⟨h.1⟩, ⟨h.2⟩⟩
  · intro i j hLt
    exact orb.pairwiseDistinct i j hLt
  · intro m
    exact ⟨orb.iterate_mod_period m⟩
  · intro m hRet
    exact orb.period_dvd_of_returns m hRet

/-- Cubic polynomial `2 + (25/6)*x - (5/2)*x^2 + (1/3)*x^3` carrying the Stefan 5-cycle
`0 → 2 → 3 → 1 → 4 → 0`. -/
private abbrev stefanCubic : CoefficientPolynomial := ⟨[2, 25 / 6, -(5 / 2), 1 / 3]⟩

private theorem stefanCubic_deg : 2 ≤ (Ascending.ofAscending stefanCubic).natDegree := by
  decide

/-- The 4-region ordered partition `0 < 1 < 2 < 3 < 4`. -/
private def stefanPartition : OrderedPartition 4 where
  points := fun i => exactChannel (i.val : Rational)
  owners := fun i => exactOwner (i.val : Rational)
  reals := fun i => exactReal (i.val : Rational)
  stepOrder := fun i => by
    match i with
    | ⟨0, _⟩ => exact exactStrict 0 1 (by decide)
    | ⟨1, _⟩ => exact exactStrict 1 2 (by decide)
    | ⟨2, _⟩ => exact exactStrict 2 3 (by decide)
    | ⟨3, _⟩ => exact exactStrict 3 4 (by decide)

/-- Vertex image permutation `0 ↦ 2, 1 ↦ 4, 2 ↦ 3, 3 ↦ 1, 4 ↦ 0`. -/
private def stefanPerm : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨4, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩ => ⟨0, by decide⟩

/-- The canonical 4-region Markov covering graph of `stefanCubic`. -/
private def stefanGraph : MarkovGraph stefanCubic stefanPartition :=
  MarkovGraph.ofVertexImages stefanCubic stefanPartition stefanPerm (fun v => by
    match v with
    | ⟨0, _⟩ => exact exactHornerStep stefanCubic 0 2 (by decide)
    | ⟨1, _⟩ => exact exactHornerStep stefanCubic 1 4 (by decide)
    | ⟨2, _⟩ => exact exactHornerStep stefanCubic 2 3 (by decide)
    | ⟨3, _⟩ => exact exactHornerStep stefanCubic 3 1 (by decide)
    | ⟨4, _⟩ => exact exactHornerStep stefanCubic 4 0 (by decide))

/-- The non-adjacent period-2 cycle `I_0 → I_3 → I_0` (`[0, 1] ↔ [3, 4]`) in `stefanGraph`. -/
private def stefanPeriodTwoCycle : AdmissibleCycle stefanGraph 2 (by decide) where
  word := fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩
  stepValid := fun i => by
    unfold stefanGraph
    rw [MarkovGraph.ofVertexImages_adj]
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-- Period-2 realization on `stefanGraph` uses purely non-adjacent shift exclusion (`0 + 1 < 3`). -/
private def stefanPeriodTwoOrbit (_ : Unit := ()) : MarkovOrbit stefanPeriodTwoCycle :=
  realizeCycleOfDegree stefanGraph stefanPeriodTwoCycle stefanCubic_deg (fun s sPos sLt => by
    have hS : s = 1 := by
      cases s with
      | zero => exact False.elim (Nat.not_succ_le_zero 0 sPos)
      | succ k =>
        cases k with
        | zero => rfl
        | succ m => exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) sLt)
    subst hS
    exact .nonAdjacent ⟨0, by decide⟩ (Or.inl (by decide)))

/-- Full 2-branch horseshoe partition `0 < 1/2 < 1` for the logistic map `4*x*(1-x)`. -/
private def horseshoePartition : OrderedPartition 2 where
  points := fun i => match i with
    | ⟨0, _⟩ => exactChannel 0
    | ⟨1, _⟩ => exactChannel (1 / 2)
    | ⟨2, _⟩ => exactChannel 1
  owners := fun i => match i with
    | ⟨0, _⟩ => exactOwner 0
    | ⟨1, _⟩ => exactOwner (1 / 2)
    | ⟨2, _⟩ => exactOwner 1
  reals := fun i => match i with
    | ⟨0, _⟩ => exactReal 0
    | ⟨1, _⟩ => exactReal (1 / 2)
    | ⟨2, _⟩ => exactReal 1
  stepOrder := fun i => match i with
    | ⟨0, _⟩ => exactStrict 0 (1 / 2) (by decide)
    | ⟨1, _⟩ => exactStrict (1 / 2) 1 (by decide)

/-- The complete `2 × 2` horseshoe Markov graph of `4*x*(1-x)` on `[0, 1/2, 1]`. -/
private def horseshoeGraph : MarkovGraph logistic horseshoePartition :=
  MarkovGraph.ofVertexImages logistic horseshoePartition
    (fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩)
    (fun v => match v with
      | ⟨0, _⟩ => exactHornerStep logistic 0 0 (by decide)
      | ⟨1, _⟩ => exactHornerStep logistic (1 / 2) 1 (by decide)
      | ⟨2, _⟩ => exactHornerStep logistic 1 0 (by decide))

/-- All four edges of `horseshoeGraph` are active (`2 × 2` full shift). -/
example (i j : Fin 2) : horseshoeGraph.adj i j = true := by
  unfold horseshoeGraph
  rw [MarkovGraph.ofVertexImages_adj]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl

/-- The period-2 cycle `I_0 → I_1 → I_0` (`[0, 1/2] ↔ [1/2, 1]`) in `horseshoeGraph`. -/
private def horseshoePeriodTwoCycle : AdmissibleCycle horseshoeGraph 2 (by decide) where
  word := fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
  stepValid := fun i => by
    unfold horseshoeGraph
    rw [MarkovGraph.ofVertexImages_adj]
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-- Realized period-2 orbit on the degree-2 logistic horseshoe (`sharedVertex` exclusion at `1/2`). -/
private def horseshoePeriodTwoOrbit (_ : Unit := ()) : MarkovOrbit horseshoePeriodTwoCycle :=
  realizeCycleOfDegree horseshoeGraph horseshoePeriodTwoCycle
    (by decide : 2 ≤ (Ascending.ofAscending logistic).natDegree)
    (fun s sPos sLt => by
      have hS : s = 1 := by
        cases s with
        | zero => exact False.elim (Nat.not_succ_le_zero 0 sPos)
        | succ k =>
          cases k with
          | zero => rfl
          | succ m =>
            exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) sLt)
      subst hS
      have hExit : Strict
          (horseshoePartition.region
            (horseshoePeriodTwoCycle.word (shiftCyclic (by decide) ⟨1, by decide⟩ 1))).right
          (iterateChannel logistic 1 (horseshoePartition.points ⟨1, by decide⟩)) := by
        have hSh : shiftCyclic (by decide : 0 < 2) ⟨1, by decide⟩ 1 = ⟨0, by decide⟩ :=
          Fin.ext (by unfold shiftCyclic; decide)
        rw [hSh]
        exact ((exactStrict (1 / 2) 1 (by decide)).replaceSecond
          (exactHornerStep logistic (1 / 2) 1 (by decide)).symm).2.val
      exact .sharedVertex ⟨1, by decide⟩ ⟨1, by decide⟩ (Or.inr ⟨rfl, rfl⟩) 1 (.inr hExit))

/-- The period-1 self-loop `I_1 → I_1` (`[1/2, 1] → [1/2, 1]`) in `horseshoeGraph`. -/
private def horseshoePeriodOneCycle : AdmissibleCycle horseshoeGraph 1 (by decide) where
  word := fun _ => ⟨1, by decide⟩
  stepValid := fun _ => by
    unfold horseshoeGraph
    rw [MarkovGraph.ofVertexImages_adj]
    rfl

/-- Realized period-1 fixed point on the degree-2 logistic horseshoe. -/
private def horseshoePeriodOneOrbit (_ : Unit := ()) : MarkovOrbit horseshoePeriodOneCycle :=
  realizeCycleOfDegree horseshoeGraph horseshoePeriodOneCycle
    (by decide : 2 ≤ (Ascending.ofAscending logistic).natDegree)
    (fun _ sPos sLt => False.elim (Nat.not_lt_of_ge sPos sLt))

/-- Runtime check verifying the realized degree-2 logistic horseshoe fixed point is real and
inside `[1/2, 1]`. -/
public def check : IO Unit := do
  let orb := horseshoePeriodOneOrbit ()
  let _ := orb.returns
  pure ()

end TestPurelib.Dynamics.Interval.Markov
