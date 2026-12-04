module

public import Purelib.Dynamics.Interval.EndpointCover
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Finite ordered real-algebraic partitions and Markov covering graphs

Generalizes the two-region `{A, B}` endpoint cover to an arbitrary finite
ordered partition `p_0 < p_1 < ... < p_k` of real algebraic channels and a
directed covering graph on the `k` adjacent `OwnedInterval` regions
`[p_0, p_1], ..., [p_{k-1}, p_k]`.
-/

public section
namespace Purelib.Dynamics.Interval.Markov

open Purelib.Data
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Dynamics.Interval.EndpointCover

set_option genInjectivity false in
/-- A finite strictly ordered partition `p_0 < p_1 < ... < p_k` of real algebraic channels,
inducing `k` adjacent `OwnedInterval` regions `[p_i, p_{i+1}]`. -/
structure OrderedPartition (k : Nat) where
  /-- The `k + 1` partition vertices in strictly increasing real order. -/
  points : Fin (k + 1) → CoherentNamed
  /-- Retained algebraic sidecar for every partition vertex. -/
  owners : (i : Fin (k + 1)) → Sidecar (points i)
  /-- Operational realness certificate for every partition vertex. -/
  reals : (i : Fin (k + 1)) → NamedEquivalent (points i).name (points i).conj.name
  /-- Adjacent strict real order `p_i < p_{i+1}` for every `0 ≤ i < k`. -/
  stepOrder : (i : Fin k) → Strict (points i.castSucc) (points i.succ)

constructive_injectivity OrderedPartition

namespace OrderedPartition

variable {k : Nat} (p : OrderedPartition k)

/-- Strict real order between `p_i` and `p_{i + d + 1}` built by transitivity along adjacent steps. -/
private def orderOfSteps (p : OrderedPartition k) : (i d : Nat) → (hi : i + d + 1 < k + 1) →
    Strict (p.points ⟨i, by omega0⟩) (p.points ⟨i + d + 1, hi⟩)
  | i, 0, hi =>
    have hiK : i < k := by omega0
    p.stepOrder ⟨i, hiK⟩
  | i, d + 1, hi =>
    have hMid : i + d + 1 < k + 1 := by omega0
    have hStepK : i + d + 1 < k := by omega0
    (orderOfSteps p i d hMid).trans (p.stepOrder ⟨i + d + 1, hStepK⟩)

/-- Strict real order `p_i < p_j` for any two indices `i < j`. -/
def orderOfLt {i j : Fin (k + 1)} (hLt : i.val < j.val) :
    Strict (p.points i) (p.points j) := by
  let d := j.val - i.val - 1
  have hEq : i.val + d + 1 = j.val := by omega0
  have hLtK : i.val + d + 1 < k + 1 := hEq ▸ j.isLt
  have hStrict := orderOfSteps p i.val d hLtK
  have hI : (⟨i.val, by omega0⟩ : Fin (k + 1)) = i := Fin.ext rfl
  have hJ : (⟨i.val + d + 1, hLtK⟩ : Fin (k + 1)) = j := Fin.ext hEq
  rw [hI, hJ] at hStrict
  exact hStrict

/-- Weak real order `p_i ≤ p_j` for any two indices `i ≤ j`. -/
def weakOfLe {i j : Fin (k + 1)} (hLe : i.val ≤ j.val) :
    Weak (p.points i) (p.points j) :=
  if hLt : i.val < j.val then
    .inl (p.orderOfLt hLt)
  else
    have hEq : i = j := Fin.ext (by omega0)
    .inr (hEq ▸ NamedEquivalent.refl (p.points i).name)

/-- The `i`-th adjacent region `[p_i, p_{i+1}]` as an `OwnedInterval`. -/
@[expose] def region (i : Fin k) : OwnedInterval where
  left := p.points i.castSucc
  right := p.points i.succ
  leftOwner := p.owners i.castSucc
  rightOwner := p.owners i.succ
  leftReal := p.reals i.castSucc
  rightReal := p.reals i.succ
  order := p.stepOrder i

/-- The lower convex-hull endpoint `p_0`. -/
@[expose] def hullLower : CoherentNamed := p.points ⟨0, Nat.zero_lt_succ k⟩

/-- The upper convex-hull endpoint `p_k`. -/
@[expose] def hullUpper : CoherentNamed := p.points ⟨k, Nat.lt_succ_self k⟩

/-- Strict order `p_0 < p_k` whenever the partition has at least one region (`0 < k`). -/
def hullOrder (pos : 0 < k) : Strict p.hullLower p.hullUpper :=
  p.orderOfLt (i := ⟨0, Nat.zero_lt_succ k⟩) (j := ⟨k, Nat.lt_succ_self k⟩) pos

/-- Every partition region lies weakly inside `[hullLower, hullUpper]`. -/
def regionInHull (i : Fin k) :
    Weak p.hullLower (p.region i).left × Weak (p.region i).right p.hullUpper :=
  ⟨p.weakOfLe (Nat.zero_le i.val), p.weakOfLe (Nat.succ_le_of_lt i.isLt)⟩

/-- Non-adjacent regions `i + 1 < j` are strictly separated: `(region i).right < (region j).left`. -/
def nonAdjacentStrict {i j : Fin k} (hFar : i.val + 1 < j.val) :
    Strict (p.region i).right (p.region j).left :=
  p.orderOfLt (i := i.succ) (j := j.castSucc) hFar

end OrderedPartition

/-- Endpoint-covering witness from region `src` to region `dst` under `polynomial`. -/
abbrev CoverEdge (polynomial : CoefficientPolynomial) {k : Nat}
    (partition : OrderedPartition k) (src dst : Fin k) :=
  Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial))
    (partition.region src).left (partition.region src).right
    (partition.region dst).left (partition.region dst).right

set_option genInjectivity false in
/-- A finite directed Markov covering graph over an `OrderedPartition k`.

The executable boolean adjacency matrix `adj` supports finite graph algorithms
and word enumeration, while `cover` supplies the actual constructive endpoint
cover for every directed edge `adj i j = true`.
-/
structure MarkovGraph (polynomial : CoefficientPolynomial) {k : Nat}
    (partition : OrderedPartition k) where
  /-- Executable directed adjacency predicate on the `k` partition regions. -/
  adj : Fin k → Fin k → Bool
  /-- Constructive endpoint-cover witness for every directed edge. -/
  cover : (src dst : Fin k) → adj src dst = true → CoverEdge polynomial partition src dst

constructive_injectivity MarkovGraph

namespace MarkovGraph

/-- Transport a weak comparison across an operational equivalence on the left channel. -/
private def weakReplaceFirst {a a' b : CoherentNamed} (w : Weak a b)
    (eq : NamedEquivalent a.name a'.name) : Weak a' b :=
  match w with
  | .inl lt => .inl (lt.replaceFirst eq).2.val
  | .inr same => .inr (eq.symm.trans same)

/-- Transport a weak comparison across an operational equivalence on the right channel. -/
private def weakReplaceSecond {a b b' : CoherentNamed} (w : Weak a b)
    (eq : NamedEquivalent b.name b'.name) : Weak a b' :=
  match w with
  | .inl lt => .inl (lt.replaceSecond eq).2.val
  | .inr same => .inr (same.trans eq)

/-- Build the canonical Markov covering graph directly from vertex image indices
`P(p_v) ≃ p_{imageOf v}`: region `i = [p_i, p_{i+1}]` covers region `j = [p_j, p_{j+1}]`
whenever the closed span of `{imageOf i, imageOf (i+1)}` contains `[j, j+1]`. -/
def ofVertexImages (polynomial : CoefficientPolynomial) {k : Nat}
    (partition : OrderedPartition k)
    (imageOf : Fin (k + 1) → Fin (k + 1))
    (imageEq : (v : Fin (k + 1)) →
      NamedEquivalent (output polynomial (partition.points v)).name
        (partition.points (imageOf v)).name) :
    MarkovGraph polynomial partition where
  adj src dst :=
    decide (((imageOf src.castSucc).val ≤ dst.val ∧ dst.val + 1 ≤ (imageOf src.succ).val) ∨
            ((imageOf src.succ).val ≤ dst.val ∧ dst.val + 1 ≤ (imageOf src.castSucc).val))
  cover src dst hEdge := by
    have hCond :
        ((imageOf src.castSucc).val ≤ dst.val ∧ dst.val + 1 ≤ (imageOf src.succ).val) ∨
        ((imageOf src.succ).val ≤ dst.val ∧ dst.val + 1 ≤ (imageOf src.castSucc).val) :=
      of_decide_eq_true hEdge
    if hFwd : (imageOf src.castSucc).val ≤ dst.val ∧ dst.val + 1 ≤ (imageOf src.succ).val then
      have wL := weakReplaceFirst (partition.weakOfLe (j := dst.castSucc) hFwd.1) (imageEq src.castSucc).symm
      have wR := weakReplaceSecond (partition.weakOfLe (i := dst.succ) hFwd.2) (imageEq src.succ).symm
      exact .inl ⟨wL, wR⟩
    else
      have hRev : (imageOf src.succ).val ≤ dst.val ∧ dst.val + 1 ≤ (imageOf src.castSucc).val :=
        match hCond with
        | .inl h => False.elim (hFwd h)
        | .inr h => h
      have wL := weakReplaceFirst (partition.weakOfLe (j := dst.castSucc) hRev.1) (imageEq src.succ).symm
      have wR := weakReplaceSecond (partition.weakOfLe (i := dst.succ) hRev.2) (imageEq src.castSucc).symm
      exact .inr ⟨wL, wR⟩

/-- Adjacency formula for `MarkovGraph.ofVertexImages`. -/
theorem ofVertexImages_adj (polynomial : CoefficientPolynomial) {k : Nat}
    (partition : OrderedPartition k)
    (imageOf : Fin (k + 1) → Fin (k + 1))
    (imageEq : (v : Fin (k + 1)) →
      NamedEquivalent (output polynomial (partition.points v)).name
        (partition.points (imageOf v)).name)
    (src dst : Fin k) :
    (ofVertexImages polynomial partition imageOf imageEq).adj src dst =
      decide (((imageOf src.castSucc).val ≤ dst.val ∧ dst.val + 1 ≤ (imageOf src.succ).val) ∨
              ((imageOf src.succ).val ≤ dst.val ∧ dst.val + 1 ≤ (imageOf src.castSucc).val)) := by
  unfold ofVertexImages
  rfl

end MarkovGraph

/-- Cyclic successor index `(i + 1) mod n` without using `%`. -/
@[expose] def nextCyclic {n : Nat} (pos : 0 < n) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, pos⟩

/-- Cyclic shift `(i + s) mod n` for arbitrary natural offset `s`. -/
@[expose] def shiftCyclic {n : Nat} (pos : 0 < n) (i : Fin n) (s : Nat) : Fin n :=
  ⟨(i.val + s) % n, Nat.mod_lt (i.val + s) pos⟩

/-- `shiftCyclic pos i 0 = i`. -/
theorem shiftCyclic_zero {n : Nat} (pos : 0 < n) (i : Fin n) :
    shiftCyclic pos i 0 = i := by
  apply Fin.ext
  change (i.val + 0) % n = i.val
  rw [Nat.add_zero]
  exact Nat.mod_eq_of_lt i.isLt

/-- `shiftCyclic pos i 1 = nextCyclic pos i`. -/
theorem shiftCyclic_one {n : Nat} (pos : 0 < n) (i : Fin n) :
    shiftCyclic pos i 1 = nextCyclic pos i := by
  apply Fin.ext
  unfold shiftCyclic nextCyclic
  split
  · rename_i hLt
    exact Nat.mod_eq_of_lt hLt
  · rename_i hNotLt
    have hEq : i.val + 1 = n := by omega0
    change (i.val + 1) % n = 0
    rw [hEq]
    exact Nat.mod_self n

set_option genInjectivity false in
/-- An admissible cyclic word of length `n > 0` in a `MarkovGraph`. -/
structure AdmissibleCycle {polynomial : CoefficientPolynomial} {k : Nat}
    {partition : OrderedPartition k} (graph : MarkovGraph polynomial partition)
    (n : Nat) (pos : 0 < n) where
  /-- The region index visited at each step `0 ≤ i < n`. -/
  word : Fin n → Fin k
  /-- Every consecutive cyclic transition is an edge of `graph`. -/
  stepValid : (i : Fin n) → graph.adj (word i) (word (nextCyclic pos i)) = true

constructive_injectivity AdmissibleCycle

/-- Convert an `AdmissibleCycle` of length `n` into a closed `n + 1`-vertex path
`word 0 → word 1 → ... → word (n - 1) → word 0`. -/
@[expose] def AdmissibleCycle.toPath {polynomial : CoefficientPolynomial} {k : Nat}
    {partition : OrderedPartition k} {graph : MarkovGraph polynomial partition}
    {n : Nat} {pos : 0 < n} (cyc : AdmissibleCycle graph n pos) : Fin (n + 1) → Fin k :=
  fun i => if h : i.val < n then cyc.word ⟨i.val, h⟩ else cyc.word ⟨0, pos⟩

/-- Every step of `cyc.toPath` is an admissible edge of `graph`. -/
theorem AdmissibleCycle.toPath_valid {polynomial : CoefficientPolynomial} {k : Nat}
    {partition : OrderedPartition k} {graph : MarkovGraph polynomial partition}
    {n : Nat} {pos : 0 < n} (cyc : AdmissibleCycle graph n pos) (i : Fin n) :
    graph.adj (cyc.toPath i.castSucc) (cyc.toPath i.succ) = true := by
  have h1 : cyc.toPath i.castSucc = cyc.word i := by
    unfold toPath
    simp only [Fin.val_castSucc]
    rw [dite_eq_left i.isLt]
  have h2 : cyc.toPath i.succ = cyc.word (nextCyclic pos i) := by
    unfold toPath nextCyclic
    simp only [Fin.val_succ]
    by_cases hLt : i.val + 1 < n
    · rw [dite_eq_left hLt, dite_eq_left hLt]
    · rw [dite_eq_right hLt, dite_eq_right hLt]
  rw [h1, h2]
  exact cyc.stepValid i

/-- `cyc.toPath` starts at `cyc.word 0`. -/
theorem AdmissibleCycle.toPath_zero {polynomial : CoefficientPolynomial} {k : Nat}
    {partition : OrderedPartition k} {graph : MarkovGraph polynomial partition}
    {n : Nat} {pos : 0 < n} (cyc : AdmissibleCycle graph n pos) :
    cyc.toPath ⟨0, Nat.zero_lt_succ n⟩ = cyc.word ⟨0, pos⟩ := by
  unfold toPath
  rw [dite_eq_left pos]

/-- `cyc.toPath` ends at `cyc.word 0`. -/
theorem AdmissibleCycle.toPath_last {polynomial : CoefficientPolynomial} {k : Nat}
    {partition : OrderedPartition k} {graph : MarkovGraph polynomial partition}
    {n : Nat} {pos : 0 < n} (cyc : AdmissibleCycle graph n pos) :
    cyc.toPath ⟨n, Nat.lt_succ_self n⟩ = cyc.word ⟨0, pos⟩ := by
  unfold toPath
  rw [dite_eq_right (Nat.lt_irrefl n)]

end Purelib.Dynamics.Interval.Markov
end
