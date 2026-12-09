module

public import Purelib.Dynamics.Interval.Input
public import Purelib.Dynamics.Interval.Markov.Cycle
public import Purelib.Dynamics.Interval.Entropy.PrimitiveWords
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega

/-!
# Realizing distinct primitive itineraries and cross-orbit separation

Constructs the canonical 2-region `MarkovGraph` on any validated three-cycle
`Input` (`p_0 < p_1 < p_2`), proves the Universal Boundary-Exclusion Theorem
(no periodic orbit of any primitive `{A, B}`-word of length `n ≠ 3` can ever hit
the shared boundary `p_1`), realizes EVERY primitive cyclic `{A, B}`-word of
length `n ≠ 3` as an exact-period-`n` `MarkovOrbit`, proves cross-orbit pairwise
`OrbitSeparation` between any two cyclically inequivalent primitive words, and
constructs an exponential `2 ^ k`-sized family of pairwise-disjoint periodic
orbits of exact period `4 + 5 * k`.
-/

public section
namespace Purelib.Dynamics.Interval.Entropy

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration (iterateChannel)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Dynamics.Interval
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.Dynamics.Interval.Itinerary
open Purelib.Dynamics.Interval.Markov
open Purelib.Dynamics.Interval.ThreeCycleCover

/-! ### Canonical 2-region partition and Markov graph of any three-cycle `Input` -/

/-- Sorted 2-region `OrderedPartition 2` (`p_0 < p_1 < p_2`) of a validated three-cycle `Input`. -/
def threeCyclePartition (input : Input) : OrderedPartition 2 :=
  let cov := input.cover
  let s := cov.sorted
  let idx : Fin 3 → Fin 3
    | ⟨0, _⟩ => s.lower
    | ⟨1, _⟩ => s.middle
    | ⟨2, _⟩ => s.upper
  { points := fun i => Sidecar.threeChannels input.first.channel input.second.channel input.third.channel (idx i)
    owners := fun i => input.ownerAt (idx i)
    reals := fun i => input.realAt (idx i)
    stepOrder := fun i => match i with
      | ⟨0, _⟩ => s.lower_middle
      | ⟨1, _⟩ => s.middle_upper }

/-- Orientation flag of `input`: `true` for forward (`p_0 → p_1 → p_2 → p_0`),
`false` for reverse (`p_0 → p_2 → p_1 → p_0`). -/
def threeCycleIsForward (input : Input) : Bool :=
  match input.cover.graph with
  | .inl _ => true
  | .inr _ => false

/-- Vertex image permutation of the sorted three-cycle (`Fin 3 → Fin 3`). -/
def threeCyclePerm (input : Input) : Fin 3 → Fin 3 :=
  match input.cover.graph with
  | .inl _ => fun i => match i with
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨2, by decide⟩
    | ⟨2, _⟩ => ⟨0, by decide⟩
  | .inr _ => fun i => match i with
    | ⟨0, _⟩ => ⟨2, by decide⟩
    | ⟨1, _⟩ => ⟨0, by decide⟩
    | ⟨2, _⟩ => ⟨1, by decide⟩

/-- Operational image identity `P(p_v) ≃ p_{threeCyclePerm v}` for all three vertices. -/
def threeCyclePermImage (input : Input) (v : Fin 3) :
    NamedEquivalent (output input.polynomial ((threeCyclePartition input).points v)).name
      ((threeCyclePartition input).points (threeCyclePerm input v)).name := by
  unfold threeCyclePartition threeCyclePerm
  dsimp only
  cases hCase : input.cover.graph with
  | inl fwd =>
    match v with
    | ⟨0, _⟩ =>
      exact imageTo _ _ _ _ input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
        _ _ fwd.lower_next
    | ⟨1, _⟩ =>
      exact imageTo _ _ _ _ input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
        _ _ fwd.middle_next
    | ⟨2, _⟩ =>
      exact imageTo _ _ _ _ input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
        _ _ fwd.upper_next
  | inr rev =>
    match v with
    | ⟨0, _⟩ =>
      exact imageTo _ _ _ _ input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
        _ _ rev.lower_next
    | ⟨1, _⟩ =>
      exact imageTo _ _ _ _ input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
        _ _ rev.middle_next
    | ⟨2, _⟩ =>
      exact imageTo _ _ _ _ input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
        _ _ rev.upper_next

/-- Canonical 2-region `MarkovGraph` of any validated three-cycle `Input`. -/
def threeCycleGraph (input : Input) : MarkovGraph input.polynomial (threeCyclePartition input) :=
  MarkovGraph.ofVertexImages input.polynomial (threeCyclePartition input)
    (threeCyclePerm input) (threeCyclePermImage input)

/-- Vertex images in the forward three-cycle orientation (`0 ↦ 1 ↦ 2 ↦ 0`). -/
theorem threeCyclePerm_forward (input : Input) {fwd} (hC : input.cover.graph = .inl fwd) :
    threeCyclePerm input ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧
    threeCyclePerm input ⟨1, by decide⟩ = ⟨2, by decide⟩ ∧
    threeCyclePerm input ⟨2, by decide⟩ = ⟨0, by decide⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold threeCyclePerm; rw [hC])

/-- Vertex images in the reverse three-cycle orientation (`0 ↦ 2 ↦ 1 ↦ 0`). -/
theorem threeCyclePerm_reverse (input : Input) {rev} (hC : input.cover.graph = .inr rev) :
    threeCyclePerm input ⟨0, by decide⟩ = ⟨2, by decide⟩ ∧
    threeCyclePerm input ⟨1, by decide⟩ = ⟨0, by decide⟩ ∧
    threeCyclePerm input ⟨2, by decide⟩ = ⟨1, by decide⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold threeCyclePerm; rw [hC])

/-- Covering edge `1 → 0` (`B → A`) in the forward three-cycle orientation. -/
theorem threeCycleGraph_forward_ba (input : Input) {fwd} (hC : input.cover.graph = .inl fwd) :
    (threeCycleGraph input).adj ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by
  unfold threeCycleGraph; rw [MarkovGraph.ofVertexImages_adj]
  unfold threeCyclePerm; rw [hC]; rfl

/-- Covering edge `0 → 1` (`B → A`) in the reverse three-cycle orientation. -/
theorem threeCycleGraph_reverse_ba (input : Input) {rev} (hC : input.cover.graph = .inr rev) :
    (threeCycleGraph input).adj ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by
  unfold threeCycleGraph; rw [MarkovGraph.ofVertexImages_adj]
  unfold threeCyclePerm; rw [hC]; rfl

/-- Map an abstract `{A = false, B = true}` symbol to its `Fin 2` region index in `threeCyclePartition`:
forward uses `A = 0, B = 1`; reverse uses `A = 1, B = 0`. -/
def threeCycleSymbolRegion (input : Input) (sym : Bool) : Fin 2 :=
  match input.cover.graph with
  | .inl _ => if sym then ⟨1, by decide⟩ else ⟨0, by decide⟩
  | .inr _ => if sym then ⟨0, by decide⟩ else ⟨1, by decide⟩

/-- Every transition except `A → A` (`false → false`) is an edge of `threeCycleGraph input`. -/
theorem threeCycleGraph_adj_of_noAdjA (input : Input) (s1 s2 : Bool)
    (hNoAA : s1 = false → s2 = true) :
    (threeCycleGraph input).adj (threeCycleSymbolRegion input s1) (threeCycleSymbolRegion input s2) = true := by
  unfold threeCycleGraph
  rw [MarkovGraph.ofVertexImages_adj]
  unfold threeCycleSymbolRegion threeCyclePerm
  cases input.cover.graph with
  | inl _ =>
    cases s1 with
    | false => rw [hNoAA rfl]; rfl
    | true => cases s2 <;> rfl
  | inr _ =>
    cases s1 with
    | false => rw [hNoAA rfl]; rfl
    | true => cases s2 <;> rfl

/-- `threeCycleSymbolRegion` is injective: distinct `{A, B}` symbols map to distinct regions. -/
theorem threeCycleSymbolRegion_inj (input : Input) {s1 s2 : Bool}
    (hEq : threeCycleSymbolRegion input s1 = threeCycleSymbolRegion input s2) : s1 = s2 := by
  unfold threeCycleSymbolRegion at hEq
  cases hC : input.cover.graph with
  | inl _ =>
    rw [hC] at hEq
    cases s1 <;> cases s2 <;> first | rfl | (have hV := congrArg Fin.val hEq; nomatch hV)
  | inr _ =>
    rw [hC] at hEq
    cases s1 <;> cases s2 <;> first | rfl | (have hV := congrArg Fin.val hEq; nomatch hV)

/-! ### Universal Boundary-Exclusion Theorem for primitive words of length `n ≠ 3` -/

/-- Splitting iteration count for `iterateChannel`. -/
private theorem iter_add (polynomial : CoefficientPolynomial) :
    (a b : Nat) → (x : CoherentNamed) →
    iterateChannel polynomial (a + b) x = iterateChannel polynomial b (iterateChannel polynomial a x)
  | 0, _, _ => by rw [Nat.zero_add]; rfl
  | a + 1, b, x => by rw [Nat.succ_add]; exact iter_add polynomial a b (output polynomial x)

/-- Operational `q * n`-step return from an `n`-step return. -/
private def iter_mul_ret {polynomial : CoefficientPolynomial} {n : Nat} {x : CoherentNamed}
    (ret : NamedEquivalent (iterateChannel polynomial n x).name x.name) :
    (q : Nat) → NamedEquivalent (iterateChannel polynomial (q * n) x).name x.name
  | 0 => by rw [Nat.zero_mul]; exact NamedEquivalent.refl x.name
  | q + 1 => by
    have hM : (q + 1) * n = n + q * n := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hM, iter_add]
    exact (Itinerary.iterate_congr polynomial (q * n) ret).trans (iter_mul_ret ret q)

/-- Operational reduction modulo `n`: `P^[m](x) ≃ P^[m % n](x)`. -/
private def iter_mod_ret {polynomial : CoefficientPolynomial} {n : Nat} {x : CoherentNamed}
    (ret : NamedEquivalent (iterateChannel polynomial n x).name x.name) (m : Nat) :
    NamedEquivalent (iterateChannel polynomial m x).name (iterateChannel polynomial (m % n) x).name := by
  have hDiv : (m / n) * n + m % n = m := by
    rw [Nat.add_comm, Nat.mul_comm]
    exact Data.Nat.Division.mod_add_div m n
  have hEq : iterateChannel polynomial m x =
      iterateChannel polynomial (m % n) (iterateChannel polynomial ((m / n) * n) x) :=
    (congrArg (fun c => iterateChannel polynomial c x) hDiv.symm).trans
      (iter_add polynomial ((m / n) * n) (m % n) x)
  exact hEq.symm ▸ Itinerary.iterate_congr polynomial (m % n) (iter_mul_ret ret (m / n))

/-- Helper: `x ≃ p_2` (`> p_1`) cannot lie in region `0 = [p_0, p_1]`. -/
private theorem upper_not_in_region0 (input : Input) {x : CoherentNamed}
    (hEq : NamedEquivalent x.name ((threeCyclePartition input).points ⟨2, by decide⟩).name)
    (hHi : Weak x ((threeCyclePartition input).points ⟨1, by decide⟩)) : False := by
  have hStrict : Strict ((threeCyclePartition input).points ⟨1, by decide⟩)
      ((threeCyclePartition input).points ⟨2, by decide⟩) :=
    (threeCyclePartition input).stepOrder ⟨1, by decide⟩
  match hHi with
  | .inl lt => exact Strict.not_reverse hStrict ⟨(lt.replaceFirst hEq).2.val⟩
  | .inr eq => exact (hStrict.replaceSecond (eq.symm.trans hEq).symm).2.val.false_of_self

/-- Helper: `x ≃ p_0` (`< p_1`) cannot lie in region `1 = [p_1, p_2]`. -/
private theorem lower_not_in_region1 (input : Input) {x : CoherentNamed}
    (hEq : NamedEquivalent x.name ((threeCyclePartition input).points ⟨0, by decide⟩).name)
    (hLo : Weak ((threeCyclePartition input).points ⟨1, by decide⟩) x) : False := by
  have hStrict : Strict ((threeCyclePartition input).points ⟨0, by decide⟩)
      ((threeCyclePartition input).points ⟨1, by decide⟩) :=
    (threeCyclePartition input).stepOrder ⟨0, by decide⟩
  match hLo with
  | .inl lt => exact Strict.not_reverse hStrict ⟨(lt.replaceSecond hEq).2.val⟩
  | .inr eq => exact (hStrict.replaceFirst (hEq.symm.trans eq.symm)).2.val.false_of_self

/-- Helper: `threeCycleGraph` forbids `0 → 0` in forward case and `1 → 1` in reverse case. -/
private theorem threeCycleGraph_no_self_A (input : Input) :
    (match input.cover.graph with
     | .inl _ => (threeCycleGraph input).adj ⟨0, by decide⟩ ⟨0, by decide⟩ = false
     | .inr _ => (threeCycleGraph input).adj ⟨1, by decide⟩ ⟨1, by decide⟩ = false) := by
  cases hC : input.cover.graph with
  | inl _ =>
    dsimp only
    unfold threeCycleGraph; rw [MarkovGraph.ofVertexImages_adj]; unfold threeCyclePerm; rw [hC]; rfl
  | inr _ =>
    dsimp only
    unfold threeCycleGraph; rw [MarkovGraph.ofVertexImages_adj]; unfold threeCyclePerm; rw [hC]; rfl

/-- Helper: `p_1` returns to `p_1` in 3 steps, visiting `p_2, p_0` (forward) or `p_0, p_2` (reverse). -/
private def middleIter3 (input : Input) :
    NamedEquivalent (iterateChannel input.polynomial 3 ((threeCyclePartition input).points ⟨1, by decide⟩)).name
      ((threeCyclePartition input).points ⟨1, by decide⟩).name := by
  have s0 := threeCyclePermImage input ⟨0, by decide⟩
  have s1 := threeCyclePermImage input ⟨1, by decide⟩
  have s2 := threeCyclePermImage input ⟨2, by decide⟩
  cases hC : input.cover.graph with
  | inl _ =>
    have e1 : threeCyclePerm input ⟨1, by decide⟩ = ⟨2, by decide⟩ := by unfold threeCyclePerm; rw [hC]
    have e2 : threeCyclePerm input ⟨2, by decide⟩ = ⟨0, by decide⟩ := by unfold threeCyclePerm; rw [hC]
    have e0 : threeCyclePerm input ⟨0, by decide⟩ = ⟨1, by decide⟩ := by unfold threeCyclePerm; rw [hC]
    rw [e1] at s1; rw [e2] at s2; rw [e0] at s0
    have h1 : NamedEquivalent
        (iterateChannel input.polynomial 2 ((threeCyclePartition input).points ⟨1, by decide⟩)).name
        ((threeCyclePartition input).points ⟨0, by decide⟩).name :=
      (Itinerary.iterate_congr input.polynomial 1 s1).trans s2
    exact (Itinerary.iterate_congr input.polynomial 1 h1).trans s0
  | inr _ =>
    have e1 : threeCyclePerm input ⟨1, by decide⟩ = ⟨0, by decide⟩ := by unfold threeCyclePerm; rw [hC]
    have e0 : threeCyclePerm input ⟨0, by decide⟩ = ⟨2, by decide⟩ := by unfold threeCyclePerm; rw [hC]
    have e2 : threeCyclePerm input ⟨2, by decide⟩ = ⟨1, by decide⟩ := by unfold threeCyclePerm; rw [hC]
    rw [e1] at s1; rw [e0] at s0; rw [e2] at s2
    have h1 : NamedEquivalent
        (iterateChannel input.polynomial 2 ((threeCyclePartition input).points ⟨1, by decide⟩)).name
        ((threeCyclePartition input).points ⟨2, by decide⟩).name :=
      (Itinerary.iterate_congr input.polynomial 1 s1).trans s0
    exact (Itinerary.iterate_congr input.polynomial 1 h1).trans s2

/-- Helper: modular shift composition `shiftCyclic pos (shiftCyclic pos i a) b = shiftCyclic pos i (a + b)`. -/
private theorem shiftCyclic_add {n : Nat} (pos : 0 < n) (i : Fin n) (a b : Nat) :
    shiftCyclic pos (shiftCyclic pos i a) b = shiftCyclic pos i (a + b) := by
  apply Fin.ext
  unfold shiftCyclic
  change ((i.val + a) % n + b) % n = (i.val + (a + b)) % n
  have hDiv := Data.Nat.Division.mod_add_div (i.val + a) n
  have hEq : i.val + (a + b) = ((i.val + a) % n + b) + ((i.val + a) / n) * n := by
    have hMul : n * ((i.val + a) / n) = ((i.val + a) / n) * n := Nat.mul_comm _ _
    omega0
  rw [hEq, Nat.add_mul_mod_self_right]

/-- **Universal Boundary-Exclusion Theorem:**
For any primitive admissible cycle `cyc` of length `n ≠ 3` on `threeCycleGraph input`,
NO `n`-periodic orbit staying in `cyc.word j` at every step `j : Fin n` can EVER hit
the shared boundary `p_1` (`(threeCyclePartition input).points ⟨1, _⟩`). -/
theorem no_boundary_hit_of_primitive {input : Input} {n : Nat} {pos : 0 < n} (hne3 : n ≠ 3)
    (cyc : AdmissibleCycle (threeCycleGraph input) n pos)
    (primitive : ∀ s : Nat, 1 ≤ s → s < n → ∃ j : Fin n, cyc.word j ≠ cyc.word (shiftCyclic pos j s))
    {base : CoherentNamed}
    (returns : NamedEquivalent (iterateChannel input.polynomial n base).name base.name)
    (inRegion : (j : Fin n) →
      Weak ((threeCyclePartition input).region (cyc.word j)).left (iterateChannel input.polynomial j.val base) ×
      Weak (iterateChannel input.polynomial j.val base) ((threeCyclePartition input).region (cyc.word j)).right)
    (r : Fin n)
    (hitsB : NamedEquivalent (iterateChannel input.polynomial r.val base).name
      ((threeCyclePartition input).points ⟨1, by decide⟩).name) : False := by
  let p := threeCyclePartition input
  let b := p.points ⟨1, by decide⟩
  have hAt : ∀ t : Nat, NamedEquivalent (iterateChannel input.polynomial (shiftCyclic pos r t).val base).name
      (iterateChannel input.polynomial (t % 3) b).name := fun t => by
    have h1 := Itinerary.iterate_congr input.polynomial t hitsB
    have hAdd : iterateChannel input.polynomial t (iterateChannel input.polynomial r.val base) =
        iterateChannel input.polynomial (r.val + t) base := (iter_add input.polynomial r.val t base).symm
    have hModN := iter_mod_ret returns (r.val + t)
    have hMod3 := iter_mod_ret (middleIter3 input) t
    exact hModN.symm.trans ((hAdd ▸ h1).trans hMod3)
  have hNoSelf := threeCycleGraph_no_self_A input
  have hS1 := threeCyclePermImage input ⟨1, by decide⟩
  have hS2 := threeCyclePermImage input ⟨2, by decide⟩
  have hS0 := threeCyclePermImage input ⟨0, by decide⟩
  -- Every index `j = shiftCyclic pos r t` has `cyc.word j` forced by `t % 3`!
  have hPer3 : ∀ t : Nat, cyc.word (shiftCyclic pos r (t + 3)) = cyc.word (shiftCyclic pos r t) := by
    intro t
    have hModT : ∀ d : Nat,
        NamedEquivalent (iterateChannel input.polynomial (shiftCyclic pos r d).val base).name
          (iterateChannel input.polynomial (d % 3) b).name := hAt
    cases hC : input.cover.graph with
    | inl _ =>
      rw [hC] at hNoSelf
      have e1 : threeCyclePerm input ⟨1, by decide⟩ = ⟨2, by decide⟩ := by unfold threeCyclePerm; rw [hC]
      have e2 : threeCyclePerm input ⟨2, by decide⟩ = ⟨0, by decide⟩ := by unfold threeCyclePerm; rw [hC]
      rw [e1] at hS1; rw [e2] at hS2
      have hB1 : NamedEquivalent (iterateChannel input.polynomial 1 b).name (p.points ⟨2, by decide⟩).name := hS1
      have hB2 : NamedEquivalent (iterateChannel input.polynomial 2 b).name (p.points ⟨0, by decide⟩).name :=
        (Itinerary.iterate_congr input.polynomial 1 hS1).trans hS2
      have hForce : ∀ d : Nat,
          (d % 3 = 1 → cyc.word (shiftCyclic pos r d) = ⟨1, by decide⟩) ∧
          (d % 3 = 2 → cyc.word (shiftCyclic pos r d) = ⟨0, by decide⟩) ∧
          (d % 3 = 0 → cyc.word (shiftCyclic pos r d) = ⟨1, by decide⟩) := fun d => by
        have hEq1 : d % 3 = 1 → cyc.word (shiftCyclic pos r d) = ⟨1, by decide⟩ := fun hm => by
          have hX : NamedEquivalent (iterateChannel input.polynomial (shiftCyclic pos r d).val base).name
              (p.points ⟨2, by decide⟩).name :=
            (hModT d).trans (by rw [hm]; exact hB1)
          have hBnd := inRegion (shiftCyclic pos r d)
          cases hW : cyc.word (shiftCyclic pos r d) with
          | mk v hv =>
            cases v with
            | zero =>
              have hHi : Weak (iterateChannel input.polynomial (shiftCyclic pos r d).val base)
                  (p.points ⟨1, by decide⟩) := by
                have hR : (p.region (cyc.word (shiftCyclic pos r d))).right = p.points ⟨1, by decide⟩ := by
                  rw [hW]; rfl
                exact hR ▸ hBnd.2
              exact False.elim (upper_not_in_region0 input hX hHi)
            | succ v' => exact Fin.ext (by change v' + 1 = 1; omega0)
        have hEq2 : d % 3 = 2 → cyc.word (shiftCyclic pos r d) = ⟨0, by decide⟩ := fun hm => by
          have hX : NamedEquivalent (iterateChannel input.polynomial (shiftCyclic pos r d).val base).name
              (p.points ⟨0, by decide⟩).name :=
            (hModT d).trans (by rw [hm]; exact hB2)
          have hBnd := inRegion (shiftCyclic pos r d)
          cases hW : cyc.word (shiftCyclic pos r d) with
          | mk v hv =>
            cases v with
            | zero => exact Fin.ext rfl
            | succ v' =>
              have hV1 : v' = 0 := by omega0
              subst hV1
              have hLo : Weak (p.points ⟨1, by decide⟩)
                  (iterateChannel input.polynomial (shiftCyclic pos r d).val base) := by
                have hL : (p.region (cyc.word (shiftCyclic pos r d))).left = p.points ⟨1, by decide⟩ := by
                  rw [hW]; rfl
                exact hL ▸ hBnd.1
              exact False.elim (lower_not_in_region1 input hX hLo)
        refine ⟨hEq1, hEq2, fun hm => ?_⟩
        let prev := shiftCyclic pos r (d + (3 * n - 1))
        have hNextPrev : nextCyclic pos prev = shiftCyclic pos r d := by
          rw [← shiftCyclic_one, shiftCyclic_add]
          apply Fin.ext; unfold shiftCyclic
          change (r.val + (d + (3 * n - 1) + 1)) % n = (r.val + d) % n
          have hEq : r.val + (d + (3 * n - 1) + 1) = (r.val + d) + 3 * n := by omega0
          rw [hEq, Nat.add_mul_mod_self_right]
        have hPrevMod : (d + (3 * n - 1)) % 3 = 2 := by
          have hDiv := Data.Nat.Division.mod_add_div d 3
          rw [hm, Nat.zero_add] at hDiv
          have hEq : d + (3 * n - 1) = 2 + (d / 3 + n - 1) * 3 := by omega0
          rw [hEq, Nat.add_mul_mod_self_right]
        have hPrev0 : cyc.word prev = ⟨0, by decide⟩ := by
          have hX : NamedEquivalent (iterateChannel input.polynomial prev.val base).name
              (p.points ⟨0, by decide⟩).name :=
            (hModT (d + (3 * n - 1))).trans (by rw [hPrevMod]; exact hB2)
          have hBnd := inRegion prev
          cases hW : cyc.word prev with
          | mk v hv =>
            cases v with
            | zero => exact Fin.ext rfl
            | succ v' =>
              have hV1 : v' = 0 := by omega0
              subst hV1
              have hLo : Weak (p.points ⟨1, by decide⟩) (iterateChannel input.polynomial prev.val base) := by
                have hL : (p.region (cyc.word prev)).left = p.points ⟨1, by decide⟩ := by rw [hW]; rfl
                exact hL ▸ hBnd.1
              exact False.elim (lower_not_in_region1 input hX hLo)
        have hEdge := cyc.stepValid prev
        rw [hPrev0, hNextPrev] at hEdge
        cases hW : cyc.word (shiftCyclic pos r d) with
        | mk v hv =>
          cases v with
          | zero => rw [hW, hNoSelf] at hEdge; nomatch hEdge
          | succ v' => exact Fin.ext (by change v' + 1 = 1; omega0)
      have hM3 : (t + 3) % 3 = t % 3 := Nat.add_mod_right t 3
      have hLt3 : t % 3 < 3 := Nat.mod_lt t (by decide : 0 < 3)
      cases hR3 : t % 3 with
      | zero => rw [(hForce (t + 3)).2.2 (hM3.trans hR3), (hForce t).2.2 hR3]
      | succ r1 =>
        cases r1 with
        | zero => rw [(hForce (t + 3)).1 (hM3.trans hR3), (hForce t).1 hR3]
        | succ r2 =>
          rw [hR3] at hLt3
          have h2 : r2 = 0 := by omega0
          subst h2
          rw [(hForce (t + 3)).2.1 (hM3.trans hR3), (hForce t).2.1 hR3]
    | inr _ =>
      rw [hC] at hNoSelf
      have e1 : threeCyclePerm input ⟨1, by decide⟩ = ⟨0, by decide⟩ := by unfold threeCyclePerm; rw [hC]
      have e0 : threeCyclePerm input ⟨0, by decide⟩ = ⟨2, by decide⟩ := by unfold threeCyclePerm; rw [hC]
      rw [e1] at hS1; rw [e0] at hS0
      have hB1 : NamedEquivalent (iterateChannel input.polynomial 1 b).name (p.points ⟨0, by decide⟩).name := hS1
      have hB2 : NamedEquivalent (iterateChannel input.polynomial 2 b).name (p.points ⟨2, by decide⟩).name :=
        (Itinerary.iterate_congr input.polynomial 1 hS1).trans hS0
      have hForce : ∀ d : Nat,
          (d % 3 = 1 → cyc.word (shiftCyclic pos r d) = ⟨0, by decide⟩) ∧
          (d % 3 = 2 → cyc.word (shiftCyclic pos r d) = ⟨1, by decide⟩) ∧
          (d % 3 = 0 → cyc.word (shiftCyclic pos r d) = ⟨0, by decide⟩) := fun d => by
        have hEq1 : d % 3 = 1 → cyc.word (shiftCyclic pos r d) = ⟨0, by decide⟩ := fun hm => by
          have hX : NamedEquivalent (iterateChannel input.polynomial (shiftCyclic pos r d).val base).name
              (p.points ⟨0, by decide⟩).name :=
            (hModT d).trans (by rw [hm]; exact hB1)
          have hBnd := inRegion (shiftCyclic pos r d)
          cases hW : cyc.word (shiftCyclic pos r d) with
          | mk v hv =>
            cases v with
            | zero => exact Fin.ext rfl
            | succ v' =>
              have hV1 : v' = 0 := by omega0
              subst hV1
              have hLo : Weak (p.points ⟨1, by decide⟩)
                  (iterateChannel input.polynomial (shiftCyclic pos r d).val base) := by
                have hL : (p.region (cyc.word (shiftCyclic pos r d))).left = p.points ⟨1, by decide⟩ := by
                  rw [hW]; rfl
                exact hL ▸ hBnd.1
              exact False.elim (lower_not_in_region1 input hX hLo)
        have hEq2 : d % 3 = 2 → cyc.word (shiftCyclic pos r d) = ⟨1, by decide⟩ := fun hm => by
          have hX : NamedEquivalent (iterateChannel input.polynomial (shiftCyclic pos r d).val base).name
              (p.points ⟨2, by decide⟩).name :=
            (hModT d).trans (by rw [hm]; exact hB2)
          have hBnd := inRegion (shiftCyclic pos r d)
          cases hW : cyc.word (shiftCyclic pos r d) with
          | mk v hv =>
            cases v with
            | zero =>
              have hHi : Weak (iterateChannel input.polynomial (shiftCyclic pos r d).val base)
                  (p.points ⟨1, by decide⟩) := by
                have hR : (p.region (cyc.word (shiftCyclic pos r d))).right = p.points ⟨1, by decide⟩ := by
                  rw [hW]; rfl
                exact hR ▸ hBnd.2
              exact False.elim (upper_not_in_region0 input hX hHi)
            | succ v' => exact Fin.ext (by change v' + 1 = 1; omega0)
        refine ⟨hEq1, hEq2, fun hm => ?_⟩
        let prev := shiftCyclic pos r (d + (3 * n - 1))
        have hNextPrev : nextCyclic pos prev = shiftCyclic pos r d := by
          rw [← shiftCyclic_one, shiftCyclic_add]
          apply Fin.ext; unfold shiftCyclic
          change (r.val + (d + (3 * n - 1) + 1)) % n = (r.val + d) % n
          have hEq : r.val + (d + (3 * n - 1) + 1) = (r.val + d) + 3 * n := by omega0
          rw [hEq, Nat.add_mul_mod_self_right]
        have hPrevMod : (d + (3 * n - 1)) % 3 = 2 := by
          have hDiv := Data.Nat.Division.mod_add_div d 3
          rw [hm, Nat.zero_add] at hDiv
          have hEq : d + (3 * n - 1) = 2 + (d / 3 + n - 1) * 3 := by omega0
          rw [hEq, Nat.add_mul_mod_self_right]
        have hPrev1 : cyc.word prev = ⟨1, by decide⟩ := by
          have hX : NamedEquivalent (iterateChannel input.polynomial prev.val base).name
              (p.points ⟨2, by decide⟩).name :=
            (hModT (d + (3 * n - 1))).trans (by rw [hPrevMod]; exact hB2)
          have hBnd := inRegion prev
          cases hW : cyc.word prev with
          | mk v hv =>
            cases v with
            | zero =>
              have hHi : Weak (iterateChannel input.polynomial prev.val base) (p.points ⟨1, by decide⟩) := by
                have hR : (p.region (cyc.word prev)).right = p.points ⟨1, by decide⟩ := by rw [hW]; rfl
                exact hR ▸ hBnd.2
              exact False.elim (upper_not_in_region0 input hX hHi)
            | succ v' => exact Fin.ext (by change v' + 1 = 1; omega0)
        have hEdge := cyc.stepValid prev
        rw [hPrev1, hNextPrev] at hEdge
        cases hW : cyc.word (shiftCyclic pos r d) with
        | mk v hv =>
          cases v with
          | zero => exact Fin.ext rfl
          | succ v' =>
            have hV1 : v' = 0 := by omega0
            subst hV1
            rw [hW, hNoSelf] at hEdge; nomatch hEdge
      have hM3 : (t + 3) % 3 = t % 3 := Nat.add_mod_right t 3
      have hLt3 : t % 3 < 3 := Nat.mod_lt t (by decide : 0 < 3)
      cases hR3 : t % 3 with
      | zero => rw [(hForce (t + 3)).2.2 (hM3.trans hR3), (hForce t).2.2 hR3]
      | succ r1 =>
        cases r1 with
        | zero => rw [(hForce (t + 3)).1 (hM3.trans hR3), (hForce t).1 hR3]
        | succ r2 =>
          rw [hR3] at hLt3
          have h2 : r2 = 0 := by omega0
          subst h2
          rw [(hForce (t + 3)).2.1 (hM3.trans hR3), (hForce t).2.1 hR3]
  -- Now derive contradiction from `n ≠ 3`:
  by_cases hGt3 : 3 < n
  · obtain ⟨j, hjNe⟩ := primitive 3 (by decide) hGt3
    -- Express `j = shiftCyclic pos r t` where `t = (j.val + n - r.val) % n`!
    let t := (j.val + n - r.val) % n
    have hShiftJ : shiftCyclic pos r t = j := by
      apply Fin.ext; unfold shiftCyclic
      change (r.val + (j.val + n - r.val) % n) % n = j.val
      by_cases hLe : r.val ≤ j.val
      · have hD : j.val + n - r.val = (j.val - r.val) + n := by omega0
        have hDLt : j.val - r.val < n := by have := j.isLt; omega0
        rw [hD, Nat.add_mod_right, Nat.mod_eq_of_lt hDLt]
        have hSum : r.val + (j.val - r.val) = j.val := by omega0
        rw [hSum, Nat.mod_eq_of_lt j.isLt]
      · have hLt : j.val + n - r.val < n := by omega0
        rw [Nat.mod_eq_of_lt hLt]
        have hSum : r.val + (j.val + n - r.val) = j.val + n := by omega0
        rw [hSum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hEq := hPer3 t
    rw [← shiftCyclic_add pos r t 3, hShiftJ] at hEq
    exact hjNe hEq.symm
  · -- `n = 1` or `n = 2`: `P^[n](b) ≃ b` contradicts `b` having exact period 3!
    have hRetB : NamedEquivalent (iterateChannel input.polynomial n b).name b.name := by
      have h1 := Itinerary.iterate_congr input.polynomial n hitsB.symm
      have hAdd : iterateChannel input.polynomial n (iterateChannel input.polynomial r.val base) =
          iterateChannel input.polynomial r.val (iterateChannel input.polynomial n base) := by
        rw [← iter_add, Nat.add_comm, iter_add]
      have h2 := Itinerary.iterate_congr input.polynomial r.val returns
      exact h1.trans ((hAdd ▸ h2).trans hitsB)
    have hLt3 : n < 3 := by omega0
    have hN12 : n = 1 ∨ n = 2 := by
      by_cases h1 : n = 1
      · exact Or.inl h1
      · exact Or.inr (by omega0)
    have hNe1 : ¬ Nonempty (NamedEquivalent (iterateChannel input.polynomial 1 b).name b.name) := fun ⟨hEq⟩ => by
      cases hC : input.cover.graph with
      | inl _ =>
        have e1 : threeCyclePerm input ⟨1, by decide⟩ = ⟨2, by decide⟩ := by unfold threeCyclePerm; rw [hC]
        rw [e1] at hS1
        exact ((p.stepOrder ⟨1, by decide⟩).replaceSecond (hS1.symm.trans hEq)).2.val.false_of_self
      | inr _ =>
        have e1 : threeCyclePerm input ⟨1, by decide⟩ = ⟨0, by decide⟩ := by unfold threeCyclePerm; rw [hC]
        rw [e1] at hS1
        exact ((p.stepOrder ⟨0, by decide⟩).replaceFirst (hS1.symm.trans hEq)).2.val.false_of_self
    have hNe2 : ¬ Nonempty (NamedEquivalent (iterateChannel input.polynomial 2 b).name b.name) := fun ⟨hEq⟩ => by
      cases hC : input.cover.graph with
      | inl _ =>
        have e1 : threeCyclePerm input ⟨1, by decide⟩ = ⟨2, by decide⟩ := by unfold threeCyclePerm; rw [hC]
        have e2 : threeCyclePerm input ⟨2, by decide⟩ = ⟨0, by decide⟩ := by unfold threeCyclePerm; rw [hC]
        rw [e1] at hS1; rw [e2] at hS2
        have hB2 : NamedEquivalent (iterateChannel input.polynomial 2 b).name (p.points ⟨0, by decide⟩).name :=
          (Itinerary.iterate_congr input.polynomial 1 hS1).trans hS2
        exact ((p.stepOrder ⟨0, by decide⟩).replaceFirst (hB2.symm.trans hEq)).2.val.false_of_self
      | inr _ =>
        have e1 : threeCyclePerm input ⟨1, by decide⟩ = ⟨0, by decide⟩ := by unfold threeCyclePerm; rw [hC]
        have e0 : threeCyclePerm input ⟨0, by decide⟩ = ⟨2, by decide⟩ := by unfold threeCyclePerm; rw [hC]
        rw [e1] at hS1; rw [e0] at hS0
        have hB2 : NamedEquivalent (iterateChannel input.polynomial 2 b).name (p.points ⟨2, by decide⟩).name :=
          (Itinerary.iterate_congr input.polynomial 1 hS1).trans hS0
        exact ((p.stepOrder ⟨1, by decide⟩).replaceSecond (hB2.symm.trans hEq)).2.val.false_of_self
    rcases hN12 with h1 | h2
    · exact hNe1 ⟨h1 ▸ hRetB⟩
    · exact hNe2 ⟨h2 ▸ hRetB⟩

/-- Helper: if `x` lies in both region `0` and region `1` of `threeCyclePartition input`, then `x ≃ p_1`. -/
private def equiv_middle_of_both_regions (input : Input) {x : CoherentNamed}
    (xOwner : Sidecar x) (xReal : NamedEquivalent x.name x.conj.name)
    (hHi : Weak x ((threeCyclePartition input).points ⟨1, by decide⟩))
    (hLo : Weak ((threeCyclePartition input).points ⟨1, by decide⟩) x) :
    NamedEquivalent x.name ((threeCyclePartition input).points ⟨1, by decide⟩).name :=
  let b := (threeCyclePartition input).points ⟨1, by decide⟩
  let bOwner := (threeCyclePartition input).owners ⟨1, by decide⟩
  let bReal := (threeCyclePartition input).reals ⟨1, by decide⟩
  match (Sidecar.compareOrder xOwner bOwner xReal bReal).order with
  | .inl eq => eq
  | .inr (.inl lt) =>
    False.elim (match hLo with
      | .inl gt => Strict.not_reverse gt ⟨lt⟩
      | .inr eq => (lt.replaceFirst eq.symm).2.val.false_of_self)
  | .inr (.inr gt) =>
    False.elim (match hHi with
      | .inl lt => Strict.not_reverse lt ⟨gt⟩
      | .inr eq => (gt.replaceSecond eq).2.val.false_of_self)

/-- **Universal Three-Cycle Primitive Word Realizer:**
Realizes ANY primitive admissible cycle `cyc` of length `n ≠ 3` on `threeCycleGraph input`
as a certified exact-period-`n` `MarkovOrbit` (with full pairwise separation, convex-hull
containment, and minimal-period divisibility). -/
def realizeThreeCycleWord {input : Input} {n : Nat} {pos : 0 < n} (hne3 : n ≠ 3)
    (cyc : AdmissibleCycle (threeCycleGraph input) n pos)
    (primitive : ∀ s : Nat, 1 ≤ s → s < n → ∃ j : Fin n, cyc.word j ≠ cyc.word (shiftCyclic pos j s))
    (request rootRequest : Option Rational := none) :
    MarkovOrbit cyc request rootRequest := by
  let excl : (s : Nat) → 1 ≤ s → s < n → ShiftExclusion cyc s := fun s sPos sLt =>
    .custom (fun base baseOwner baseReal returns inRegion ⟨baseEqS⟩ => by
      obtain ⟨j, hjNe⟩ := primitive s sPos sLt
      have hShiftEq : NamedEquivalent (iterateChannel input.polynomial j.val base).name
          (iterateChannel input.polynomial (shiftCyclic pos j s).val base).name := by
        have h1 := Itinerary.iterate_congr input.polynomial j.val baseEqS
        have h2 : iterateChannel input.polynomial j.val (iterateChannel input.polynomial s base) =
            iterateChannel input.polynomial (s + j.val) base :=
          (iter_add input.polynomial s j.val base).symm
        have hComm : s + j.val = j.val + s := Nat.add_comm s j.val
        have h3 := iter_mod_ret returns (j.val + s)
        exact h1.trans ((hComm ▸ h2) ▸ h3)
      have bJ := inRegion j
      have bJS := inRegion (shiftCyclic pos j s)
      let xjOwner := iterateSidecar input.polynomial j.val baseOwner
      let xjReal := iterateReal input.polynomial j.val baseReal
      have hHitsB : NamedEquivalent (iterateChannel input.polynomial j.val base).name
          ((threeCyclePartition input).points ⟨1, by decide⟩).name := by
        cases hW1 : cyc.word j with
        | mk v1 hv1 =>
          cases v1 with
          | zero =>
            cases hW2 : cyc.word (shiftCyclic pos j s) with
            | mk v2 hv2 =>
              cases v2 with
              | zero => exact False.elim (hjNe (hW1.trans hW2.symm))
              | succ v2' =>
                have h2 : v2' = 0 := by omega0
                subst h2
                have hHi : Weak (iterateChannel input.polynomial j.val base)
                    ((threeCyclePartition input).points ⟨1, by decide⟩) := by
                  have hR : ((threeCyclePartition input).region (cyc.word j)).right =
                      (threeCyclePartition input).points ⟨1, by decide⟩ := by rw [hW1]; rfl
                  exact hR ▸ bJ.2
                have hLoRaw : Weak ((threeCyclePartition input).points ⟨1, by decide⟩)
                    (iterateChannel input.polynomial (shiftCyclic pos j s).val base) := by
                  have hL : ((threeCyclePartition input).region (cyc.word (shiftCyclic pos j s))).left =
                      (threeCyclePartition input).points ⟨1, by decide⟩ := by rw [hW2]; rfl
                  exact hL ▸ bJS.1
                have hLo : Weak ((threeCyclePartition input).points ⟨1, by decide⟩)
                    (iterateChannel input.polynomial j.val base) :=
                  match hLoRaw with
                  | .inl lt => .inl (lt.replaceSecond hShiftEq.symm).2.val
                  | .inr eq => .inr (eq.trans hShiftEq.symm)
                exact equiv_middle_of_both_regions input xjOwner xjReal hHi hLo
          | succ v1' =>
            have h1 : v1' = 0 := by omega0
            subst h1
            cases hW2 : cyc.word (shiftCyclic pos j s) with
            | mk v2 hv2 =>
              cases v2 with
              | zero =>
                have hLo : Weak ((threeCyclePartition input).points ⟨1, by decide⟩)
                    (iterateChannel input.polynomial j.val base) := by
                  have hL : ((threeCyclePartition input).region (cyc.word j)).left =
                      (threeCyclePartition input).points ⟨1, by decide⟩ := by rw [hW1]; rfl
                  exact hL ▸ bJ.1
                have hHiRaw : Weak (iterateChannel input.polynomial (shiftCyclic pos j s).val base)
                    ((threeCyclePartition input).points ⟨1, by decide⟩) := by
                  have hR : ((threeCyclePartition input).region (cyc.word (shiftCyclic pos j s))).right =
                      (threeCyclePartition input).points ⟨1, by decide⟩ := by rw [hW2]; rfl
                  exact hR ▸ bJS.2
                have hHi : Weak (iterateChannel input.polynomial j.val base)
                    ((threeCyclePartition input).points ⟨1, by decide⟩) :=
                  match hHiRaw with
                  | .inl lt => .inl (lt.replaceFirst hShiftEq.symm).2.val
                  | .inr eq => .inr (hShiftEq.trans eq)
                exact equiv_middle_of_both_regions input xjOwner xjReal hHi hLo
              | succ v2' =>
                have h2 : v2' = 0 := by omega0
                subst h2
                exact False.elim (hjNe (hW1.trans hW2.symm))
      exact no_boundary_hit_of_primitive hne3 cyc primitive returns inRegion j hHitsB)
  exact realizeCycleOfDegree (threeCycleGraph input) cyc input.degree excl request rootRequest

/-- **Cross-Orbit Separation Theorem:**
Given any two cyclically inequivalent primitive cycles `cyc1, cyc2` of length `n ≠ 3` on
`threeCycleGraph input`, constructs an owned positive rational `OrbitSeparation` between
EVERY point `orb1[i]` and EVERY point `orb2[j]`. -/
def crossOrbitSeparation {input : Input} {n : Nat} {pos : 0 < n} (hne3 : n ≠ 3)
    {cyc1 cyc2 : AdmissibleCycle (threeCycleGraph input) n pos}
    {req1 rreq1 req2 rreq2 : Option Rational}
    (prim1 : ∀ s : Nat, 1 ≤ s → s < n → ∃ j : Fin n, cyc1.word j ≠ cyc1.word (shiftCyclic pos j s))
    (inequiv : ∀ s : Nat, ∃ r : Fin n, cyc1.word r ≠ cyc2.word (shiftCyclic pos r s))
    (orb1 : MarkovOrbit cyc1 req1 rreq1) (orb2 : MarkovOrbit cyc2 req2 rreq2)
    (i j : Fin n) :
    OrbitSeparation (orb1.orbit.read i.castSucc) (orb2.orbit.read j.castSucc) := by
  have hDistinct : ¬ Nonempty (NamedEquivalent (orb1.orbit.read i.castSucc).name
      (orb2.orbit.read j.castSucc).name) := fun ⟨hEq⟩ => by
    -- Shift offset aligning `i` with `j`: `j.val + n - i.val`.
    let offset := j.val + n - i.val
    obtain ⟨r, hrNe⟩ := inequiv offset
    let step := (r.val + n - i.val) % n
    have hShiftI : shiftCyclic pos i step = r := by
      apply Fin.ext; unfold shiftCyclic
      change (i.val + (r.val + n - i.val) % n) % n = r.val
      by_cases hLe : i.val ≤ r.val
      · have hD : r.val + n - i.val = (r.val - i.val) + n := by omega0
        have hDLt : r.val - i.val < n := by have := r.isLt; omega0
        rw [hD, Nat.add_mod_right, Nat.mod_eq_of_lt hDLt]
        have hSum : i.val + (r.val - i.val) = r.val := by omega0
        rw [hSum, Nat.mod_eq_of_lt r.isLt]
      · have hLt : r.val + n - i.val < n := by omega0
        rw [Nat.mod_eq_of_lt hLt]
        have hSum : i.val + (r.val + n - i.val) = r.val + n := by omega0
        rw [hSum, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    have hShiftJ : shiftCyclic pos j step = shiftCyclic pos r offset := by
      apply Fin.ext; unfold shiftCyclic
      change (j.val + (r.val + n - i.val) % n) % n = (r.val + (j.val + n - i.val)) % n
      have hDiv := Data.Nat.Division.mod_add_div (r.val + n - i.val) n
      have hMul : n * ((r.val + n - i.val) / n) = ((r.val + n - i.val) / n) * n := Nat.mul_comm _ _
      have hEq1 : j.val + (r.val + n - i.val) =
          (j.val + (r.val + n - i.val) % n) + ((r.val + n - i.val) / n) * n := by omega0
      have hEq2 : j.val + (r.val + n - i.val) = r.val + (j.val + n - i.val) := by
        have := i.isLt; omega0
      rw [← hEq2, hEq1, Nat.add_mul_mod_self_right]
    -- Advance `orb1[i] ≃ orb2[j]` by `step` iterations to obtain `orb1[r] ≃ orb2[shiftCyclic r offset]`!
    have hIterEq : NamedEquivalent (iterateChannel input.polynomial r.val orb1.base).name
        (iterateChannel input.polynomial (shiftCyclic pos r offset).val orb2.base).name := by
      have hI := orb1.orbit.read_eq_iterate i.castSucc
      have hJ := orb2.orbit.read_eq_iterate j.castSucc
      rw [hI, hJ] at hEq
      have hPush := Itinerary.iterate_congr input.polynomial step hEq
      have h1 : iterateChannel input.polynomial step (iterateChannel input.polynomial i.val orb1.base) =
          iterateChannel input.polynomial (i.val + step) orb1.base :=
        (iter_add input.polynomial i.val step orb1.base).symm
      have h2 : iterateChannel input.polynomial step (iterateChannel input.polynomial j.val orb2.base) =
          iterateChannel input.polynomial (j.val + step) orb2.base :=
        (iter_add input.polynomial j.val step orb2.base).symm
      have hM1 : NamedEquivalent (iterateChannel input.polynomial (i.val + step) orb1.base).name
          (iterateChannel input.polynomial r.val orb1.base).name := by
        have h := iter_mod_ret orb1.iterateReturns (i.val + step)
        have hV : (i.val + step) % n = r.val := congrArg Fin.val hShiftI
        exact hV ▸ h
      have hM2 : NamedEquivalent (iterateChannel input.polynomial (j.val + step) orb2.base).name
          (iterateChannel input.polynomial (shiftCyclic pos r offset).val orb2.base).name := by
        have h := iter_mod_ret orb2.iterateReturns (j.val + step)
        have hV : (j.val + step) % n = (shiftCyclic pos r offset).val := congrArg Fin.val hShiftJ
        exact hV ▸ h
      exact hM1.symm.trans ((h1 ▸ (h2 ▸ hPush)).trans hM2)
    have hIn1 : (u : Fin n) →
        Weak ((threeCyclePartition input).region (cyc1.word u)).left
          (iterateChannel input.polynomial u.val orb1.base) ×
        Weak (iterateChannel input.polynomial u.val orb1.base)
          ((threeCyclePartition input).region (cyc1.word u)).right :=
      fun u => by
        have hE := orb1.orbit.read_eq_iterate u.castSucc
        change orb1.orbit.read u.castSucc = iterateChannel input.polynomial u.val orb1.base at hE
        rw [← hE]; exact orb1.regionBounds u
    have hIn2 : (u : Fin n) →
        Weak ((threeCyclePartition input).region (cyc2.word u)).left
          (iterateChannel input.polynomial u.val orb2.base) ×
        Weak (iterateChannel input.polynomial u.val orb2.base)
          ((threeCyclePartition input).region (cyc2.word u)).right :=
      fun u => by
        have hE := orb2.orbit.read_eq_iterate u.castSucc
        change orb2.orbit.read u.castSucc = iterateChannel input.polynomial u.val orb2.base at hE
        rw [← hE]; exact orb2.regionBounds u
    have b1 := hIn1 r
    have b2 := hIn2 (shiftCyclic pos r offset)
    let xrOwner := iterateSidecar input.polynomial r.val orb1.baseOwner
    let xrReal := iterateReal input.polynomial r.val orb1.baseReal
    have hHitsB : NamedEquivalent (iterateChannel input.polynomial r.val orb1.base).name
        ((threeCyclePartition input).points ⟨1, by decide⟩).name := by
      cases hW1 : cyc1.word r with
      | mk v1 hv1 =>
        cases v1 with
        | zero =>
          cases hW2 : cyc2.word (shiftCyclic pos r offset) with
          | mk v2 hv2 =>
            cases v2 with
            | zero => exact False.elim (hrNe (hW1.trans hW2.symm))
            | succ v2' =>
              have h2 : v2' = 0 := by omega0
              subst h2
              have hHi : Weak (iterateChannel input.polynomial r.val orb1.base)
                  ((threeCyclePartition input).points ⟨1, by decide⟩) := by
                have hR : ((threeCyclePartition input).region (cyc1.word r)).right =
                    (threeCyclePartition input).points ⟨1, by decide⟩ := by rw [hW1]; rfl
                exact hR ▸ b1.2
              have hLoRaw : Weak ((threeCyclePartition input).points ⟨1, by decide⟩)
                  (iterateChannel input.polynomial (shiftCyclic pos r offset).val orb2.base) := by
                have hL : ((threeCyclePartition input).region (cyc2.word (shiftCyclic pos r offset))).left =
                    (threeCyclePartition input).points ⟨1, by decide⟩ := by rw [hW2]; rfl
                exact hL ▸ b2.1
              have hLo : Weak ((threeCyclePartition input).points ⟨1, by decide⟩)
                  (iterateChannel input.polynomial r.val orb1.base) :=
                match hLoRaw with
                | .inl lt => .inl (lt.replaceSecond hIterEq.symm).2.val
                | .inr eq => .inr (eq.trans hIterEq.symm)
              exact equiv_middle_of_both_regions input xrOwner xrReal hHi hLo
        | succ v1' =>
          have h1 : v1' = 0 := by omega0
          subst h1
          cases hW2 : cyc2.word (shiftCyclic pos r offset) with
          | mk v2 hv2 =>
            cases v2 with
            | zero =>
              have hLo : Weak ((threeCyclePartition input).points ⟨1, by decide⟩)
                  (iterateChannel input.polynomial r.val orb1.base) := by
                have hL : ((threeCyclePartition input).region (cyc1.word r)).left =
                    (threeCyclePartition input).points ⟨1, by decide⟩ := by rw [hW1]; rfl
                exact hL ▸ b1.1
              have hHiRaw : Weak (iterateChannel input.polynomial (shiftCyclic pos r offset).val orb2.base)
                  ((threeCyclePartition input).points ⟨1, by decide⟩) := by
                have hR : ((threeCyclePartition input).region (cyc2.word (shiftCyclic pos r offset))).right =
                    (threeCyclePartition input).points ⟨1, by decide⟩ := by rw [hW2]; rfl
                exact hR ▸ b2.2
              have hHi : Weak (iterateChannel input.polynomial r.val orb1.base)
                  ((threeCyclePartition input).points ⟨1, by decide⟩) :=
                match hHiRaw with
                | .inl lt => .inl (lt.replaceFirst hIterEq.symm).2.val
                | .inr eq => .inr (hIterEq.trans eq)
              exact equiv_middle_of_both_regions input xrOwner xrReal hHi hLo
            | succ v2' =>
              have h2 : v2' = 0 := by omega0
              subst h2
              exact False.elim (hrNe (hW1.trans hW2.symm))
    exact no_boundary_hit_of_primitive hne3 cyc1 prim1 orb1.iterateReturns hIn1 r hHitsB
  let ownI : Sidecar (orb1.orbit.read i.castSucc) :=
    (orb1.orbit.read_eq_iterate i.castSucc).symm ▸ iterateSidecar input.polynomial i.val orb1.baseOwner
  let ownJ : Sidecar (orb2.orbit.read j.castSucc) :=
    (orb2.orbit.read_eq_iterate j.castSucc).symm ▸ iterateSidecar input.polynomial j.val orb2.baseOwner
  exact separationOfDistinct ownI ownJ (orb1.coordinateReal i.castSucc) (orb2.coordinateReal j.castSucc) hDistinct

/-! ### Exponential `2 ^ k`-sized family of pairwise-disjoint periodic orbits of period `4 + 5 * k` -/

/-- The `AdmissibleCycle` of length `4 + 5 * k` on `threeCycleGraph input` encoded by `code : Nat`. -/
def framedCycle (input : Input) (k code : Nat) :
    AdmissibleCycle (threeCycleGraph input) (framedLen k) (framedLen_pos k) where
  word i := threeCycleSymbolRegion input (framedSymbol k code i)
  stepValid i :=
    threeCycleGraph_adj_of_noAdjA input (framedSymbol k code i) (framedSymbol k code (framedNext k i))
      (framedSymbol_noCyclicAdjA k code i)

/-- Primitivity of `framedCycle input k code`. -/
theorem framedCycle_primitive (input : Input) (k code s : Nat) (hs1 : 1 ≤ s) (hsLt : s < framedLen k) :
    ∃ j : Fin (framedLen k),
      (framedCycle input k code).word j ≠
      (framedCycle input k code).word (shiftCyclic (framedLen_pos k) j s) := by
  obtain ⟨j, hjNe⟩ := framedSymbol_primitive k code s hs1 hsLt
  exact ⟨j, fun hEq => hjNe (threeCycleSymbolRegion_inj input hEq)⟩

/-- Realize the `code`-th framed primitive orbit of exact period `4 + 5 * k` on any three-cycle `Input`. -/
def realizeFramedOrbit (input : Input) (k code : Nat)
    (request rootRequest : Option Rational := none) :
    MarkovOrbit (framedCycle input k code) request rootRequest :=
  realizeThreeCycleWord (framedLen_ne_three k) (framedCycle input k code)
    (framedCycle_primitive input k code) request rootRequest

/-- Pairwise cross-orbit `OrbitSeparation` between any two distinct framed orbits `c1 ≠ c2 < 2 ^ k`
at every pair of orbit coordinates `i, j : Fin (4 + 5 * k)`. -/
def framedOrbit_crossSeparation (input : Input) (k : Nat)
    {c1 c2 : Fin (2 ^ k)} (hNe : c1 ≠ c2)
    (i j : Fin (framedLen k)) :
    OrbitSeparation ((realizeFramedOrbit input k c1.val).orbit.read i.castSucc)
      ((realizeFramedOrbit input k c2.val).orbit.read j.castSucc) :=
  crossOrbitSeparation (framedLen_ne_three k)
    (framedCycle_primitive input k c1.val)
    (fun s => by
      obtain ⟨r, hrNe⟩ := framedSymbol_cyclically_inequiv k c1.val c2.val c1.isLt c2.isLt
        (fun hV => hNe (Fin.ext hV)) s
      exact ⟨r, fun hEq => hrNe (threeCycleSymbolRegion_inj input hEq)⟩)
    (realizeFramedOrbit input k c1.val)
    (realizeFramedOrbit input k c2.val)
    i j

end Purelib.Dynamics.Interval.Entropy
end
