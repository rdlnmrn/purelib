module

public import Purelib.Measure.Distribution.IndexedSupport
public import Purelib.Measure.OptimalTransport.Solver
public import Purelib.Measure.Coupling.Law.Basic
import Purelib.Measure.Weighted.EssentialBound
import Purelib.Measure.Weighted.AlmostEverywhere

/-! Realizing indexed transport plans as optimal couplings over all joint laws with the original marginals. -/

public section

namespace Purelib.Measure.OptimalTransport

open Purelib.GameTheory
open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra.LinearProgramming
open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod)

section Coupling

variable {α β : Type} {μ : Distribution α} {ν : Distribution β}
    (L : μ.IndexedSupport) (R : ν.IndexedSupport) (c : α → β → Rational)

/-- Restrict an arbitrary payload cost to the two displayed finite supports. -/
@[expose] def indexedProblem : TransportProblem L.size R.size :=
  ⟨L.masses, R.masses, fun i j => c (L.label i) (R.label j)⟩

variable (t : TransportPlan (indexedProblem L R c))

private def weights : SimplexVector (L.size * R.size) :=
  { weight := fun e => t.pi (divNat e) (modNat e), nonneg := fun e => t.nonnegative (divNat e) (modNat e)
    sum_one := (sumFin_product _ _ _).trans ((sumFin_congr fun i =>
      (sumFin_congr fun j => congrArg₂ t.pi (divNat_mkDivMod i j) (modNat_mkDivMod i j)).trans (t.rowSums i)).trans
        L.masses.sum_one) }

/-- Materialize all indexed shipments as a distribution of the actual original payload pairs. -/
def TransportPlan.coupling : Coupling α β :=
  ⟨Distribution.ofSimplex (weights L R c t) (fun e => (L.label (divNat e), R.label (modNat e)))⟩

private theorem TransportPlan.joint_expectation (f : α × β → Rational) :
    (t.coupling L R c).joint.expectation f =
      sumFin (fun i => sumFin (fun j => t.pi i j * f (L.label i, R.label j))) := by
  apply Eq.trans (Distribution.ofSimplex_expectation _ _ _)
  apply Eq.trans (sumFin_product _ _ _)
  apply sumFin_congr
  intro i
  apply sumFin_congr
  intro j
  change t.pi (divNat (Fin.mkDivMod i j)) (modNat (Fin.mkDivMod i j)) *
    f (L.label (divNat (Fin.mkDivMod i j)), R.label (modNat (Fin.mkDivMod i j))) = _
  rw [divNat_mkDivMod, modNat_mkDivMod]

/-- The joint distribution's projections agree with both original laws on every event and observable. -/
def TransportPlan.lawCoupling : LawCoupling μ ν :=
  { coupling := t.coupling L R c
    leftEquivalent := Distribution.EvaluationEquivalent.of_expectation_eq (fun f =>
      ((t.coupling L R c).leftMarginal_expectation f).trans ((t.joint_expectation L R c (fun p => f p.1)).trans
        ((sumFin_congr fun i => (sumFin_mul_right _ _).trans (congrArg (· * f (L.label i)) (t.rowSums i))).trans
          (L.expectation f).symm)))
    rightEquivalent := Distribution.EvaluationEquivalent.of_expectation_eq (fun f =>
      ((t.coupling L R c).rightMarginal_expectation f).trans ((t.joint_expectation L R c (fun p => f p.2)).trans
        ((sumFin_swap _).trans ((sumFin_congr fun j => (sumFin_mul_right _ _).trans
          (congrArg (· * f (R.label j)) (t.colSums j))).trans (R.expectation f).symm)))) }

/-- Transport cost of the realized coupling is exactly the objective certified by the finite solver. -/
theorem TransportPlan.lawCost : (t.lawCoupling L R c).transportCost c = t.totalCost :=
  (t.joint_expectation L R c (fun p => c p.1 p.2)).trans
    (sumFin_congr fun i => sumFin_congr fun j => Purelib.Data.Rat.Fraction.mul_comm (t.pi i j) _)

end Coupling

section Solver

variable {α β : Type} [DecidableEq α] [DecidableEq β] {μ : Distribution α} {ν : Distribution β}
    (L : μ.IndexedSupport) (R : ν.IndexedSupport) (c : α → β → Rational)

omit [DecidableEq β] in
private theorem left_mass (w : LawCoupling μ ν) {a : Weighted (α × β)} (mem : a ∈ w.coupling.joint.atoms) :
    a.weight ≤ μ.atomMass a.item.1 := by
  let event := atomEvent a.item.1
  have bound := atom_weight_le_eventWeight_of_mem (event := fun p : α × β => event p.1) mem (decide_eq_true rfl)
  exact bound.trans_eq ((w.coupling.leftMarginal_probability event).symm.trans
    (w.leftEquivalent.probability_eq event))

omit [DecidableEq α] in
private theorem right_mass (w : LawCoupling μ ν) {a : Weighted (α × β)} (mem : a ∈ w.coupling.joint.atoms) :
    a.weight ≤ ν.atomMass a.item.2 := by
  let event := atomEvent a.item.2
  have bound := atom_weight_le_eventWeight_of_mem (event := fun p : α × β => event p.2) mem (decide_eq_true rfl)
  exact bound.trans_eq ((w.coupling.rightMarginal_probability event).symm.trans
    (w.rightEquivalent.probability_eq event))

/-- The indexed dual value bounds costs of arbitrary joint laws with the original marginals.
Every positive joint occurrence has both coordinates in the consolidated supports. -/
theorem DualPotentials.law_bound (d : DualPotentials (indexedProblem L R c)) (w : LawCoupling μ ν) :
    d.dualValue ≤ w.transportCost c := by
  let u := L.extend d.u
  let v := R.extend d.v
  let joint := w.coupling.joint
  have first := (w.coupling.leftMarginal_expectation u).symm.trans
    ((w.leftEquivalent.expectation_eq u).trans (L.expectation_extend d.u))
  have second := (w.coupling.rightMarginal_expectation v).symm.trans
    ((w.rightEquivalent.expectation_eq v).trans (R.expectation_extend d.v))
  have value : joint.expectation (fun p => u p.1 + v p.2) = d.dualValue :=
    (joint.expectation_add (fun p => u p.1) (fun p => v p.2)).trans (congrArg₂ (· + ·) first second)
  apply value.symm.trans_le
  apply expectationWeight_mono_off_zero
  intro a mem
  by_cases zero : a.weight = 0
  · exact .inl zero
  · have pos := lt_of_le_of_ne a.nonnegative (Ne.symm zero)
    obtain ⟨i, hi⟩ := L.covers_positive (pos.trans_le (left_mass w mem))
    obtain ⟨j, hj⟩ := R.covers_positive (pos.trans_le (right_mass w mem))
    apply Or.inr
    change L.extend d.u a.item.1 + R.extend d.v a.item.2 ≤ c a.item.1 a.item.2
    rw [← hi, ← hj, L.extend_label, R.extend_label]
    exact d.feasible i j

set_option genInjectivity false in
/-- A realized optimal law coupling with its two finite support tables and its exact primal-dual certificate. -/
structure OptimalLawCoupling (μ : Distribution α) (ν : Distribution β) (c : α → β → Rational) where
  /-- Consolidated coordinates for the source law. -/ source : μ.IndexedSupport
  /-- Consolidated coordinates for the target law. -/ target : ν.IndexedSupport
  /-- Optimal shipments and dual potentials on those same coordinates. -/
  certificate : OptimalTransportCertificate (indexedProblem source target c)
  /-- The actual joint law with its two observed marginals. -/ law : LawCoupling μ ν
  /-- The reported joint is precisely the materialization of the certified shipments. -/
  realized : law = certificate.plan.lawCoupling source target c

/-- This coupling attains a cost no greater than that of any coupling of the two original laws. -/
theorem OptimalLawCoupling.optimal (w : OptimalLawCoupling μ ν c) (other : LawCoupling μ ν) :
    w.law.transportCost c ≤ other.transportCost c :=
  ((congrArg (fun a : LawCoupling μ ν => a.transportCost c) w.realized).trans
    ((w.certificate.plan.lawCost _ _ _).trans w.certificate.strong_duality)).trans_le
      (w.certificate.potentials.law_bound _ _ _ other)

/-- Any two optimal law couplings of the same marginals and cost attain the exact same transport cost. -/
theorem OptimalLawCoupling.value_eq (w₁ w₂ : OptimalLawCoupling μ ν c) :
    w₁.law.transportCost c = w₂.law.transportCost c :=
  le_antisymm (w₁.optimal c w₂.law) (w₂.optimal c w₁.law)

omit [DecidableEq α] [DecidableEq β] in
/-- Feasible dual potentials on the consolidated supports cannot exceed the optimal certificate's dual value. -/
theorem OptimalLawCoupling.dual_optimal (w : OptimalLawCoupling μ ν c)
    (other : DualPotentials (indexedProblem w.source w.target c)) :
    other.dualValue ≤ w.certificate.potentials.dualValue :=
  w.certificate.dual_optimal other

/-- Consolidate both supports once, solve their transport problem and materialize the certified optimal joint. -/
def solveLawCoupling (μ : Distribution α) (ν : Distribution β) (c : α → β → Rational) : OptimalLawCoupling μ ν c :=
  let L := μ.indexedSupport
  let R := ν.indexedSupport
  let cert := solveOptimalTransport (indexedProblem L R c)
  ⟨L, R, cert, cert.plan.lawCoupling L R c, rfl⟩

end Solver

end Purelib.Measure.OptimalTransport

end
