module

public import Purelib.Dynamics.Interval.Sharkovsky.Order
public import Purelib.Dynamics.Interval.Sharkovsky.PermGraph
public import Purelib.Dynamics.Interval.Sharkovsky.CycleInput
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Odd-cycle forcing and Stefan-spiral covering graphs

Proves the odd-period core of Sharkovsky's theorem constructively using finite
BFS on the Markov covering graph `G(π)` of a sorted minimal cycle `p_0 < ... < p_{m-1}`:

1. Finite graph reachability (`reachableIn`) from the center interval `I_c`
   reaches every interval in `G(π)` via the growing vertex-span argument.
2. Any cycle with a same-side point (`z ≤ c ∧ π(z) ≤ c` or `z ≥ c+1 ∧ π(z) ≥ c+1`)
   — in particular every odd cycle `m ≥ 3` — admits a shortest non-trivial
   return cycle `c = v_0 → v_1 → ... → v_{L-1} → c` (`2 ≤ L ≤ m - 1`) with
   distinct vertices, no forward shortcuts, and no early returns to `c`.
3. If `L < m - 1` (or `m` is even), either `C` or `C + c` has odd length
   `3 ≤ m' < m`, yielding a strictly shorter minimal odd cycle via `Markov.Cycle`.
4. If `m` is odd and `L = m - 1`, the Stefan-spiral induction proves that
   `v_{m-2}` covers `v_{2q}` for every `0 ≤ 2q ≤ m - 3`, yielding exact cycles
   of every even period `2 ≤ n ≤ m - 1`, while appending `≥ 2` self-loops at `c`
   yields exact cycles of every period `n > m`.
-/

public section
namespace Purelib.Dynamics.Interval.Sharkovsky

open Purelib.Data
open Purelib.Data.Function (iterateMap)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.Dynamics.Interval.Itinerary
open Purelib.Dynamics.Interval.Markov


/-- Single-cycle transitivity of `sc.perm`. -/
private theorem sortedCycle_perm_transitive {m : Nat} {hm : 2 ≤ m} {input : CycleInput m}
    (sc : SortedCycle hm input) (r1 r2 : Fin ((m - 1) + 1)) :
    ∃ t : Nat, iterateMap sc.perm t r1 = r2 := by
  let i1 := sc.sorted ⟨r1.val, by omega0⟩
  let i2 := sc.sorted ⟨r2.val, by omega0⟩
  let t := (i2.val + m - i1.val) % m
  refine ⟨t, ?_⟩
  have hImg := sc.perm_iterate_image t r1
  have hP1 : sc.partition.points r1 = input.points i1 := sc.points_eq r1
  have hP2 : sc.partition.points r2 = input.points i2 := sc.points_eq r2
  have hIt := input.iterate_eq t i1
  have hShift : shiftCyclic input.pos i1 t = i2 := by
    apply Fin.ext
    change (i1.val + (i2.val + m - i1.val) % m) % m = i2.val
    by_cases hLe : i1.val ≤ i2.val
    · have hDiff : i2.val + m - i1.val = (i2.val - i1.val) + m := by omega0
      have hDiffLt : i2.val - i1.val < m := by have := i2.isLt; omega0
      rw [hDiff, Nat.add_mod_right, Nat.mod_eq_of_lt hDiffLt]
      have hSum : i1.val + (i2.val - i1.val) = i2.val := by omega0
      rw [hSum, Nat.mod_eq_of_lt i2.isLt]
    · have hLt : i2.val + m - i1.val < m := by omega0
      rw [Nat.mod_eq_of_lt hLt]
      have hSum : i1.val + (i2.val + m - i1.val) = i2.val + m := by omega0
      rw [hSum, Nat.add_mod_right, Nat.mod_eq_of_lt i2.isLt]
  rw [hShift, ← hP2] at hIt
  rw [hP1] at hImg
  have hSame : NamedEquivalent (sc.partition.points (iterateMap sc.perm t r1)).name
      (sc.partition.points r2).name := hImg.symm.trans hIt
  by_cases hEq : iterateMap sc.perm t r1 = r2
  · exact hEq
  · exfalso
    have hNeVal : (iterateMap sc.perm t r1).val ≠ r2.val := fun h => hEq (Fin.ext h)
    by_cases hLt : (iterateMap sc.perm t r1).val < r2.val
    · exact ((sc.partition.orderOfLt hLt).replaceSecond hSame.symm).2.val.false_of_self
    · exact ((sc.partition.orderOfLt (by omega0 : r2.val < (iterateMap sc.perm t r1).val)).replaceSecond
        hSame).2.val.false_of_self


/-! ### Realizing cycles in `sc.graph` from `ShortestReturnCycle` -/

/-- Helper rewriting `sc.graph.adj` directly to `permAdj sc.perm`. -/
private theorem graph_adj_eq_permAdj {m : Nat} {hm : 2 ≤ m} {input : CycleInput m}
    (sc : SortedCycle hm input) (u v : Fin (m - 1)) :
    sc.graph.adj u v = permAdj sc.perm u v :=
  sc.graph_adj u v

/-- Helper: realize a simple cycle `C` (`3 ≤ C.len < m`) as a `MinimalOrbit`. -/
private def realizeShortCycle {m : Nat} {hm : 2 ≤ m} (hm3 : 3 ≤ m) {input : CycleInput m}
    (sc : SortedCycle hm input)
    (cyc : ShortestReturnCycle (permAdj sc.perm) sc.centerIndex.val)
    (hLenLt : cyc.len < m) : MinimalOrbit input.polynomial cyc.len := by
  have hPos : 0 < cyc.len := by have := cyc.twoLe; omega0
  let adm : AdmissibleCycle sc.graph cyc.len hPos :=
    { word := cyc.vert
      stepValid := fun i => by
        rw [graph_adj_eq_permAdj]
        unfold nextCyclic
        split
        · rename_i hLt
          exact cyc.edge_step i hLt
        · rename_i hNotLt
          have hLast : i = ⟨cyc.len - 1, by omega0⟩ := Fin.ext (by change i.val = cyc.len - 1; omega0)
          rw [hLast, cyc.start_eq]
          exact cyc.edge_close }
  have hDeg : 2 ≤ (Ascending.ofAscending input.polynomial).natDegree :=
    sc.degree_ge_two_of_ge_three hm3
  let excl : (s : Nat) → 1 ≤ s → s < cyc.len → ShiftExclusion adm s := fun s sPos sLt =>
    sc.shiftExclusionOfDistinctWord sPos (by omega0) ⟨0, hPos⟩ (fun hEq => by
      have hIdx := cyc.distinct ⟨0, hPos⟩ (shiftCyclic hPos ⟨0, hPos⟩ s) hEq
      have hV : (0 : Nat) = (0 + s) % cyc.len := congrArg Fin.val hIdx
      rw [Nat.zero_add, Nat.mod_eq_of_lt sLt] at hV
      omega0)
  exact MinimalOrbit.ofMarkovOrbit (realizeCycleOfDegree sc.graph adm hDeg excl)

/-- Helper: realize `C` plus one self-loop at `c` (length `L + 1 < m`). -/
private def realizeCyclePlusOneLoop {m : Nat} {hm : 2 ≤ m} (hm3 : 3 ≤ m) {input : CycleInput m}
    (sc : SortedCycle hm input)
    (cyc : ShortestReturnCycle (permAdj sc.perm) sc.centerIndex.val)
    (hLenPlusLt : cyc.len + 1 < m) : MinimalOrbit input.polynomial (cyc.len + 1) := by
  let c := sc.centerIndex.val
  have hPos : 0 < cyc.len + 1 := Nat.zero_lt_succ cyc.len
  let w : Fin (cyc.len + 1) → Fin (m - 1) := fun i =>
    if h : i.val < cyc.len then cyc.vert ⟨i.val, h⟩ else c
  let adm : AdmissibleCycle sc.graph (cyc.len + 1) hPos :=
    { word := w
      stepValid := fun i => by
        rw [graph_adj_eq_permAdj]
        unfold nextCyclic
        split
        · rename_i hLt
          dsimp only [w]
          by_cases hI : i.val + 1 < cyc.len
          · rw [dite_eq_left (by omega0), dite_eq_left hI]
            exact cyc.edge_step ⟨i.val, by omega0⟩ hI
          · have hEqLast : i.val = cyc.len - 1 := by omega0
            rw [dite_eq_left (by omega0), dite_eq_right (by omega0)]
            have hFin : (⟨i.val, by omega0⟩ : Fin cyc.len) = ⟨cyc.len - 1, by omega0⟩ := Fin.ext hEqLast
            rw [hFin]
            exact cyc.edge_close
        · rename_i hNotLt
          dsimp only [w]
          rw [dite_eq_right (by omega0), dite_eq_left (by have := cyc.twoLe; omega0), cyc.start_eq]
          have hLoop := sc.centerIndex_selfLoop
          rw [graph_adj_eq_permAdj] at hLoop
          exact hLoop }
  have hDeg : 2 ≤ (Ascending.ofAscending input.polynomial).natDegree :=
    sc.degree_ge_two_of_ge_three hm3
  let j1 : Fin (cyc.len + 1) := ⟨1, by have := cyc.twoLe; omega0⟩
  have hW1 : w j1 = cyc.vert ⟨1, by have := cyc.twoLe; omega0⟩ := by
    dsimp only [w, j1]; rw [dite_eq_left (by have := cyc.twoLe; omega0)]
  have hW1Ne : ∀ j : Fin (cyc.len + 1), j ≠ j1 → w j1 ≠ w j := fun j hNe hEq => by
    rw [hW1] at hEq
    dsimp only [w] at hEq
    split at hEq
    · rename_i hLt
      have hIdx := cyc.distinct ⟨1, by have := cyc.twoLe; omega0⟩ ⟨j.val, hLt⟩ hEq
      have hV : (1 : Nat) = j.val := congrArg Fin.val hIdx
      exact hNe (Fin.ext hV.symm)
    · have h0 : cyc.vert ⟨1, by have := cyc.twoLe; omega0⟩ = cyc.vert ⟨0, by have := cyc.twoLe; omega0⟩ :=
        hEq.trans cyc.start_eq.symm
      have hIdx := cyc.distinct _ _ h0
      have hV : (1 : Nat) = 0 := congrArg Fin.val hIdx
      nomatch hV
  let excl : (s : Nat) → 1 ≤ s → s < cyc.len + 1 → ShiftExclusion adm s := fun s sPos sLt =>
    sc.shiftExclusionOfDistinctWord sPos (by omega0) j1 (hW1Ne (shiftCyclic hPos j1 s) (fun hEq => by
      have hV : (1 + s) % (cyc.len + 1) = 1 := congrArg Fin.val hEq
      by_cases hSum : 1 + s < cyc.len + 1
      · rw [Nat.mod_eq_of_lt hSum] at hV; omega0
      · have hSub : 1 + s = (cyc.len + 1) + (1 + s - (cyc.len + 1)) := by omega0
        rw [hSub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega0)] at hV
        omega0))
  exact MinimalOrbit.ofMarkovOrbit (realizeCycleOfDegree sc.graph adm hDeg excl)

set_option genInjectivity false in
/-- Witness of a strictly shorter minimal odd periodic orbit extracted from a covering graph. -/
structure ShorterOddWitness (polynomial : CoefficientPolynomial) (m : Nat) : Type 2 where
  /-- The extracted shorter odd period. -/
  period : Nat
  /-- Proof that `period` is odd. -/
  odd : period % 2 = 1
  /-- Proof that `period ≥ 3`. -/
  geThree : 3 ≤ period
  /-- Proof that `period < m`. -/
  ltBound : period < m
  /-- Certified minimal periodic orbit of exact period `period`. -/
  orbit : MinimalOrbit polynomial period

constructive_injectivity ShorterOddWitness

/-- **Same-side odd-cycle extractor:**
Given any `SortedCycle hm input` (`m ≥ 3`) with a same-side vertex `z`, returns either:
- `.inl w`: a `ShorterOddWitness` of strictly smaller odd period `3 ≤ w.period < m`, OR
- `.inr ⟨cyc, hFull⟩`: a full-length (`cyc.len = m - 1`) `ShortestReturnCycle`. -/
private def extractOddOrFull {m : Nat} {hm : 2 ≤ m} (hm3 : 3 ≤ m) {input : CycleInput m}
    (sc : SortedCycle hm input)
    (hSame : ∃ z : Fin ((m - 1) + 1),
      (z.val ≤ sc.centerIndex.val.val ∧ (sc.perm z).val ≤ sc.centerIndex.val.val) ∨
      (sc.centerIndex.val.val + 1 ≤ z.val ∧ sc.centerIndex.val.val + 1 ≤ (sc.perm z).val)) :
    PSum (ShorterOddWitness input.polynomial m)
      { cyc : ShortestReturnCycle (permAdj sc.perm) sc.centerIndex.val // cyc.len = m - 1 } := by
  have hRet : ∃ v : Fin (m - 1), v ≠ sc.centerIndex.val ∧
      reachableIn (permAdj sc.perm) sc.centerIndex.val (m - 1) v = true ∧
      permAdj sc.perm v sc.centerIndex.val = true := by
    obtain ⟨v, hvNe, hvEdge⟩ := sameSide_implies_returnEdge hm sc.perm sc.centerIndex.val
      sc.centerIndex.property.1 sc.centerIndex.property.2 hSame
    have hvReach := all_reachable_from_center hm sc.perm (sortedCycle_perm_transitive sc)
      sc.centerIndex.val sc.centerIndex.property.1 sc.centerIndex.property.2 v
    exact ⟨v, hvNe, hvReach, hvEdge⟩
  let cyc := findShortestReturnCycle (permAdj sc.perm) sc.centerIndex.val (m - 1) hRet
  if hOddL : cyc.len % 2 = 1 then
    exact .inl ⟨cyc.len, hOddL, by have := cyc.twoLe; omega0, by have := cyc.lenLe; omega0,
      realizeShortCycle hm3 sc cyc (by have := cyc.lenLe; omega0)⟩
  else if hLtFull : cyc.len < m - 1 then
    have hOddNext : (cyc.len + 1) % 2 = 1 := by
      have hMod := Nat.mod_lt cyc.len (by decide : 0 < 2)
      omega0
    exact .inl ⟨cyc.len + 1, hOddNext, by have := cyc.twoLe; omega0, by omega0,
      realizeCyclePlusOneLoop hm3 sc cyc (by omega0)⟩
  else
    exact .inr ⟨cyc, by have := cyc.lenLe; omega0⟩

/-- **Exported for `Theorem.lean` (Case (ii) of `Even-forces-2`):**
For any EVEN `m ≥ 4` whose sorted cycle has a same-side vertex `z`, constructs a
minimal odd orbit of period `3 ≤ m' < m`. -/
def extractOddOfEvenSameSide {m : Nat} {hm : 2 ≤ m} (hm4 : 4 ≤ m) (hEven : m % 2 = 0)
    {input : CycleInput m} (sc : SortedCycle hm input)
    (hSame : ∃ z : Fin ((m - 1) + 1),
      (z.val ≤ sc.centerIndex.val.val ∧ (sc.perm z).val ≤ sc.centerIndex.val.val) ∨
      (sc.centerIndex.val.val + 1 ≤ z.val ∧ sc.centerIndex.val.val + 1 ≤ (sc.perm z).val)) :
    ShorterOddWitness input.polynomial m :=
  match extractOddOrFull (by omega0) sc hSame with
  | .inl res => res
  | .inr ⟨cyc, hFull⟩ =>
    ⟨cyc.len, by omega0, by omega0, by omega0, realizeShortCycle (by omega0) sc cyc (by omega0)⟩

/-- Helper: realize an even cycle of length `2 ≤ n ≤ m - 1` from a full-length Stefan cycle. -/
private def realizeStefanEven {m n : Nat} {hm : 2 ≤ m} (hm3 : 3 ≤ m) (hOdd : m % 2 = 1)
    {input : CycleInput m} (sc : SortedCycle hm input)
    (cyc : ShortestReturnCycle (permAdj sc.perm) sc.centerIndex.val)
    (hFull : cyc.len = m - 1)
    (hnEven : n % 2 = 0) (hnPos : 2 ≤ n) (hnLe : n ≤ m - 1) :
    MinimalOrbit input.polynomial n := by
  have hPos : 0 < n := by omega0
  let q := (m - 1 - n) / 2
  have h2q : 2 * q = m - 1 - n := by
    have hDiv := Data.Nat.Division.mod_add_div (m - 1 - n) 2
    have hMod : (m - 1 - n) % 2 = 0 := by omega0
    rw [hMod, Nat.zero_add] at hDiv
    exact hDiv
  have hBack : permAdj sc.perm (cyc.vert ⟨m - 2, by omega0⟩) (cyc.vert ⟨2 * q, by omega0⟩) = true :=
    stefan_backEdges hm3 hOdd sc.perm (fun _ _ => sc.perm_injective) sc.centerIndex.val
      sc.centerIndex.property.1 sc.centerIndex.property.2 cyc hFull q (by omega0)
  let w : Fin n → Fin (m - 1) := fun i => cyc.vert ⟨2 * q + i.val, by omega0⟩
  let adm : AdmissibleCycle sc.graph n hPos :=
    { word := w
      stepValid := fun i => by
        rw [graph_adj_eq_permAdj]
        unfold nextCyclic
        split
        · rename_i hLt
          dsimp only [w]
          have hStep := cyc.edge_step ⟨2 * q + i.val, by omega0⟩
            (by change (2 * q + i.val) + 1 < cyc.len; omega0)
          have hNext : (⟨2 * q + (i.val + 1), by omega0⟩ : Fin cyc.len) =
              ⟨(2 * q + i.val) + 1, by omega0⟩ := Fin.ext (by change 2 * q + (i.val + 1) = (2 * q + i.val) + 1; omega0)
          rw [hNext]
          exact hStep
        · rename_i hNotLt
          have hLast : (⟨2 * q + i.val, by omega0⟩ : Fin cyc.len) = ⟨m - 2, by omega0⟩ :=
            Fin.ext (by change 2 * q + i.val = m - 2; omega0)
          have hFirst : (⟨2 * q + 0, by omega0⟩ : Fin cyc.len) = ⟨2 * q, by omega0⟩ :=
            Fin.ext (by change 2 * q + 0 = 2 * q; omega0)
          dsimp only [w]
          rw [hLast, hFirst]
          exact hBack }
  have hDeg : 2 ≤ (Ascending.ofAscending input.polynomial).natDegree :=
    sc.degree_ge_two_of_ge_three hm3
  let excl : (s : Nat) → 1 ≤ s → s < n → ShiftExclusion adm s := fun s sPos sLt =>
    sc.shiftExclusionOfDistinctWord sPos (by omega0) ⟨0, hPos⟩ (fun hEq => by
      have hIdx := cyc.distinct ⟨2 * q + 0, by omega0⟩
        ⟨2 * q + (shiftCyclic hPos ⟨0, hPos⟩ s).val, by omega0⟩ hEq
      have hV : 2 * q + 0 = 2 * q + (0 + s) % n := congrArg Fin.val hIdx
      rw [Nat.zero_add, Nat.mod_eq_of_lt sLt] at hV
      omega0)
  exact MinimalOrbit.ofMarkovOrbit (realizeCycleOfDegree sc.graph adm hDeg excl)

/-- Helper: realize ANY period `n > m` from a full-length cycle `cyc` (`cyc.len = m - 1`)
by appending `n - (m - 1) ≥ 2` self-loops at `c` (giving 3 consecutive visits to `I_c`!). -/
private def realizeLongPeriod {m n : Nat} {hm : 2 ≤ m} (hm3 : 3 ≤ m) {input : CycleInput m}
    (sc : SortedCycle hm input)
    (cyc : ShortestReturnCycle (permAdj sc.perm) sc.centerIndex.val)
    (hFull : cyc.len = m - 1) (hnGt : m < n) :
    MinimalOrbit input.polynomial n := by
  let c := sc.centerIndex.val
  have hPos : 0 < n := by omega0
  let w : Fin n → Fin (m - 1) := fun i =>
    if h : i.val < cyc.len then cyc.vert ⟨i.val, h⟩ else c
  let adm : AdmissibleCycle sc.graph n hPos :=
    { word := w
      stepValid := fun i => by
        rw [graph_adj_eq_permAdj]
        unfold nextCyclic
        split
        · rename_i hLt
          dsimp only [w]
          by_cases h1 : i.val + 1 < cyc.len
          · rw [dite_eq_left (by omega0), dite_eq_left h1]
            exact cyc.edge_step ⟨i.val, by omega0⟩ h1
          · by_cases h2 : i.val < cyc.len
            · rw [dite_eq_left h2, dite_eq_right h1]
              have hLast : (⟨i.val, h2⟩ : Fin cyc.len) = ⟨cyc.len - 1, by omega0⟩ :=
                Fin.ext (by change i.val = cyc.len - 1; omega0)
              rw [hLast]
              exact cyc.edge_close
            · rw [dite_eq_right h2, dite_eq_right h1]
              have hLoop := sc.centerIndex_selfLoop
              rw [graph_adj_eq_permAdj] at hLoop
              exact hLoop
        · rename_i hNotLt
          dsimp only [w]
          rw [dite_eq_right (by omega0), dite_eq_left (by have := cyc.twoLe; omega0), cyc.start_eq]
          have hLoop := sc.centerIndex_selfLoop
          rw [graph_adj_eq_permAdj] at hLoop
          exact hLoop }
  have hDeg : 2 ≤ (Ascending.ofAscending input.polynomial).natDegree :=
    sc.degree_ge_two_of_ge_three hm3
  let j1 : Fin n := ⟨1, by omega0⟩
  have hW1 : w j1 = cyc.vert ⟨1, by have := cyc.twoLe; omega0⟩ := by
    dsimp only [w, j1]; rw [dite_eq_left (by have := cyc.twoLe; omega0)]
  have hW1Ne : ∀ j : Fin n, j ≠ j1 → w j1 ≠ w j := fun j hNe hEq => by
    rw [hW1] at hEq
    dsimp only [w] at hEq
    split at hEq
    · rename_i hLt
      have hIdx := cyc.distinct ⟨1, by have := cyc.twoLe; omega0⟩ ⟨j.val, hLt⟩ hEq
      have hV : (1 : Nat) = j.val := congrArg Fin.val hIdx
      exact hNe (Fin.ext hV.symm)
    · have h0 : cyc.vert ⟨1, by have := cyc.twoLe; omega0⟩ = cyc.vert ⟨0, by have := cyc.twoLe; omega0⟩ :=
        hEq.trans cyc.start_eq.symm
      have hIdx := cyc.distinct _ _ h0
      have hV : (1 : Nat) = 0 := congrArg Fin.val hIdx
      nomatch hV
  let excl : (s : Nat) → 1 ≤ s → s < n → ShiftExclusion adm s := fun s sPos sLt =>
    have hNeShift : w j1 ≠ w (shiftCyclic hPos j1 s) := hW1Ne (shiftCyclic hPos j1 s) (fun hEq => by
      have hV : (1 + s) % n = 1 := congrArg Fin.val hEq
      by_cases hSum : 1 + s < n
      · rw [Nat.mod_eq_of_lt hSum] at hV; omega0
      · have hSub : 1 + s = n + (1 + s - n) := by omega0
        rw [hSub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega0)] at hV
        omega0)
    if hSLtM : s < m then
      sc.shiftExclusionOfDistinctWord sPos hSLtM j1 hNeShift
    else
      let w1 := w j1
      let w2 := w (shiftCyclic hPos j1 s)
      have hNeVal : w1.val ≠ w2.val := fun h => hNeShift (Fin.ext h)
      if hFar1 : w1.val + 1 < w2.val then
        .nonAdjacent j1 (Or.inl hFar1)
      else if hFar2 : w2.val + 1 < w1.val then
        .nonAdjacent j1 (Or.inr hFar2)
      else
        .custom (fun base baseOwner baseReal returns inRegion ⟨baseEqS⟩ => by
          clear hNeShift hW1Ne
          have hShiftEq : NamedEquivalent (iterateChannel input.polynomial 1 base).name
              (iterateChannel input.polynomial (shiftCyclic hPos j1 s).val base).name := by
            have h1 := Itinerary.iterate_congr input.polynomial 1 baseEqS
            have h2 : iterateChannel input.polynomial 1 (iterateChannel input.polynomial s base) =
                iterateChannel input.polynomial (s + 1) base :=
              (iterateChannel_add input.polynomial s 1 base).symm
            have hComm : s + 1 = 1 + s := Nat.add_comm s 1
            have hDiv : ((1 + s) / n) * n + (1 + s) % n = 1 + s := by
              rw [Nat.add_comm, Nat.mul_comm]
              exact Data.Nat.Division.mod_add_div (1 + s) n
            have hMod : NamedEquivalent (iterateChannel input.polynomial (1 + s) base).name
                (iterateChannel input.polynomial ((1 + s) % n) base).name := by
              have hEqD : iterateChannel input.polynomial (1 + s) base =
                  iterateChannel input.polynomial ((1 + s) % n)
                    (iterateChannel input.polynomial (((1 + s) / n) * n) base) :=
                calc iterateChannel input.polynomial (1 + s) base
                    = iterateChannel input.polynomial (((1 + s) / n) * n + (1 + s) % n) base :=
                        congrArg (fun k => iterateChannel input.polynomial k base) hDiv.symm
                  _ = _ := iterateChannel_add input.polynomial (((1 + s) / n) * n) ((1 + s) % n) base
              let rec mulRet : (q : Nat) →
                  NamedEquivalent (iterateChannel input.polynomial (q * n) base).name base.name
                | 0 => by have h0 : 0 * n = 0 := Nat.zero_mul n; rw [h0]; exact NamedEquivalent.refl _
                | q + 1 => by
                  have hM : (q + 1) * n = n + q * n := by rw [Nat.succ_mul, Nat.add_comm]
                  rw [hM, iterateChannel_add]
                  exact (Itinerary.iterate_congr input.polynomial (q * n) returns).trans (mulRet q)
              exact hEqD.symm ▸ Itinerary.iterate_congr input.polynomial ((1 + s) % n) (mulRet ((1 + s) / n))
            exact h1.trans ((hComm ▸ h2) ▸ hMod)
          have hNoVertex : ∀ b : Fin ((m - 1) + 1),
              Weak (sc.partition.points b) (iterateChannel input.polynomial 1 base) →
              Weak (iterateChannel input.polynomial 1 base) (sc.partition.points b) →
              False := fun b hLo hHi => by
            have hEqB : NamedEquivalent (iterateChannel input.polynomial 1 base).name
                (sc.partition.points b).name :=
              match (Sidecar.compareOrder (iterateSidecar input.polynomial 1 baseOwner)
                  (sc.partition.owners b) (iterateReal input.polynomial 1 baseReal)
                  (sc.partition.reals b)).order with
              | .inl eq => eq
              | .inr (.inl lt) =>
                False.elim (match hLo with
                  | .inl gt => Strict.not_reverse gt ⟨lt⟩
                  | .inr eq => (lt.replaceFirst eq.symm).2.val.false_of_self)
              | .inr (.inr gt) =>
                False.elim (match hHi with
                  | .inl lt => Strict.not_reverse lt ⟨gt⟩
                  | .inr eq => (gt.replaceSecond eq).2.val.false_of_self)
            have hInC : ∀ (r : Fin ((m - 1) + 1)) (x : CoherentNamed),
                NamedEquivalent x.name (sc.partition.points r).name →
                Weak (sc.partition.points c.castSucc) x × Weak x (sc.partition.points c.succ) →
                r.val = c.val ∨ r.val = c.val + 1 := fun r x hXR hBnd => by
              by_cases hLt : r.val < c.val
              · exfalso
                have hStrict := sc.partition.orderOfLt (i := r) (j := c.castSucc) hLt
                match hBnd.1 with
                | .inl hC_X =>
                  exact Strict.not_reverse hStrict ⟨(hC_X.replaceSecond hXR).2.val⟩
                | .inr hC_X =>
                  exact (hStrict.replaceSecond (hC_X.trans hXR)).2.val.false_of_self
              · by_cases hGt : c.val + 1 < r.val
                · exfalso
                  have hStrict := sc.partition.orderOfLt (i := c.succ) (j := r) hGt
                  match hBnd.2 with
                  | .inl hX_C1 =>
                    exact Strict.not_reverse hStrict ⟨(hX_C1.replaceFirst hXR).2.val⟩
                  | .inr hX_C1 =>
                    exact (hStrict.replaceFirst (hX_C1.symm.trans hXR)).2.val.false_of_self
                · by_cases hEq : r.val = c.val
                  · exact Or.inl hEq
                  · exact Or.inr (by omega0)
            let b0 := iterateMap sc.perm (n - 3) b
            let b1 := sc.perm b0
            let b2 := sc.perm b1
            have hEq0 : NamedEquivalent (iterateChannel input.polynomial (n - 2) base).name
                (sc.partition.points b0).name := by
              have hA : iterateChannel input.polynomial (n - 2) base =
                  iterateChannel input.polynomial (n - 3) (iterateChannel input.polynomial 1 base) := by
                have hS : 1 + (n - 3) = n - 2 := by omega0
                rw [← hS, iterateChannel_add]
              rw [hA]
              exact (Itinerary.iterate_congr input.polynomial (n - 3) hEqB).trans
                (sc.perm_iterate_image (n - 3) b)
            have hEq1 : NamedEquivalent (iterateChannel input.polynomial (n - 1) base).name
                (sc.partition.points b1).name := by
              have hA : iterateChannel input.polynomial (n - 1) base =
                  output input.polynomial (iterateChannel input.polynomial (n - 2) base) := by
                have hS : (n - 2) + 1 = n - 1 := by omega0
                rw [← hS, iterateChannel_add]; rfl
              rw [hA]
              exact (Itinerary.iterate_congr input.polynomial 1 hEq0).trans (sc.perm_image b0)
            have hEq2 : NamedEquivalent base.name (sc.partition.points b2).name := by
              have hA : iterateChannel input.polynomial n base =
                  output input.polynomial (iterateChannel input.polynomial (n - 1) base) := by
                have hS : (n - 1) + 1 = n := by omega0
                rw [← hS, iterateChannel_add]; rfl
              have hN : NamedEquivalent (iterateChannel input.polynomial n base).name
                  (sc.partition.points b2).name := by
                rw [hA]
                exact (Itinerary.iterate_congr input.polynomial 1 hEq1).trans (sc.perm_image b1)
              exact returns.symm.trans hN
            have hW_n2 : adm.word ⟨n - 2, by omega0⟩ = c := by
              change w ⟨n - 2, by omega0⟩ = c; dsimp only [w]; rw [dite_eq_right (by omega0)]
            have hW_n1 : adm.word ⟨n - 1, by omega0⟩ = c := by
              change w ⟨n - 1, by omega0⟩ = c; dsimp only [w]; rw [dite_eq_right (by omega0)]
            have hW_0 : adm.word ⟨0, hPos⟩ = c := by
              change w ⟨0, hPos⟩ = c; dsimp only [w]
              rw [dite_eq_left (by have := cyc.twoLe; omega0), cyc.start_eq]
            have hB0 : b0.val = c.val ∨ b0.val = c.val + 1 :=
              hInC b0 _ hEq0 (hW_n2 ▸ inRegion ⟨n - 2, by omega0⟩)
            have hB1 : b1.val = c.val ∨ b1.val = c.val + 1 :=
              hInC b1 _ hEq1 (hW_n1 ▸ inRegion ⟨n - 1, by omega0⟩)
            have hB2 : b2.val = c.val ∨ b2.val = c.val + 1 :=
              hInC b2 _ hEq2 (hW_0 ▸ inRegion ⟨0, hPos⟩)
            have hNe01 : b1 ≠ b0 := sc.perm_iterate_ne b0 1 (by decide) (by omega0)
            have hNe12 : b2 ≠ b1 := sc.perm_iterate_ne b1 1 (by decide) (by omega0)
            have hNe02 : b2 ≠ b0 := sc.perm_iterate_ne b0 2 (by decide) (by omega0)
            rcases hB0 with h0 | h0 <;> rcases hB1 with h1 | h1 <;> rcases hB2 with h2 | h2
            · exact hNe01 (Fin.ext (h1.trans h0.symm))
            · exact hNe01 (Fin.ext (h1.trans h0.symm))
            · exact hNe02 (Fin.ext (h2.trans h0.symm))
            · exact hNe12 (Fin.ext (h2.trans h1.symm))
            · exact hNe12 (Fin.ext (h2.trans h1.symm))
            · exact hNe02 (Fin.ext (h2.trans h0.symm))
            · exact hNe01 (Fin.ext (h1.trans h0.symm))
            · exact hNe01 (Fin.ext (h1.trans h0.symm))
          have bJ := inRegion j1
          have bJS := inRegion (shiftCyclic hPos j1 s)
          by_cases hAdj1 : w1.val + 1 = w2.val
          · have hB : w1.succ = w2.castSucc := Fin.ext hAdj1
            have hJS1 : Weak (sc.partition.points w2.castSucc)
                (iterateChannel input.polynomial (shiftCyclic hPos j1 s).val base) := bJS.1
            rw [← hB] at hJS1
            have hLo : Weak (sc.partition.points w1.succ) (iterateChannel input.polynomial 1 base) :=
              match hJS1 with
              | .inl lt => .inl (lt.replaceSecond hShiftEq.symm).2.val
              | .inr eq => .inr (eq.trans hShiftEq.symm)
            exact hNoVertex w1.succ hLo bJ.2
          · have hAdj2 : w2.val + 1 = w1.val := by omega0
            have hB : w2.succ = w1.castSucc := Fin.ext hAdj2
            have hJS2 : Weak (iterateChannel input.polynomial (shiftCyclic hPos j1 s).val base)
                (sc.partition.points w2.succ) := bJS.2
            rw [hB] at hJS2
            have hHi : Weak (iterateChannel input.polynomial 1 base) (sc.partition.points w1.castSucc) :=
              match hJS2 with
              | .inl lt => .inl (lt.replaceFirst hShiftEq.symm).2.val
              | .inr eq => .inr (hShiftEq.trans eq)
            exact hNoVertex w1.castSucc bJ.1 hHi)
  exact MinimalOrbit.ofMarkovOrbit (realizeCycleOfDegree sc.graph adm hDeg excl)

/-! ### Top-level odd-cycle Sharkovsky theorem (structural recursion on `fuel ≥ m`) -/

/-- Fuel-indexed odd-cycle Sharkovsky construction. -/
private def realizeOddCycleAux : (fuel : Nat) → {m : Nat} →
    (hm3 : 3 ≤ m) → (hOdd : m % 2 = 1) → (hLe : m ≤ fuel) →
    (input : CycleInput m) → (n : Nat) → (hGt : SharkovskyGt m n) →
    MinimalOrbit input.polynomial n
  | 0, _, hm3, _, hLe, _, _, _ => False.elim (by omega0)
  | fuel + 1, m, hm3, hOdd, hLe, input, n, hGt =>
    let sc := sortCycle (by omega0 : 2 ≤ m) input
    if hN1 : n = 1 then
      hN1 ▸ sc.realizeFixedPoint
    else
      have hSame := odd_has_sameSide (by omega0) hOdd sc.perm (fun _ _ => sc.perm_injective) sc.centerIndex.val
      (extractOddOrFull hm3 sc hSame).casesOn
        (fun w =>
          have hM'GtM : SharkovskyGt w.period m :=
            sharkovskyGt_of_odd w.odd w.geThree (by omega0) (Or.inr (Or.inr ⟨hOdd, w.ltBound⟩))
          CycleInput.ofMinimalOrbit_polynomial w.orbit ▸
            realizeOddCycleAux fuel w.geThree w.odd (by have := w.ltBound; omega0)
              (CycleInput.ofMinimalOrbit w.orbit) n (hM'GtM.trans hGt))
        (fun ⟨cyc, hFull⟩ =>
          if hGtM : m < n then
            realizeLongPeriod hm3 sc cyc hFull hGtM
          else
            have hCases := (odd_sharkovskyGt_cases hOdd hGt).2
            have hEvenN : n % 2 = 0 := by
              rcases hCases with h1 | hEv | ⟨_, hMLt⟩
              · exact False.elim (hN1 h1)
              · exact hEv
              · exact False.elim (hGtM hMLt)
            have hnPos : 2 ≤ n := by
              have hPos := hGt.2.1
              omega0
            have hnLe : n ≤ m - 1 := by omega0
            realizeStefanEven hm3 hOdd sc cyc hFull hEvenN hnPos hnLe)

/-- **Theorem B (Odd-cycle Sharkovsky forcing):**
For any minimal odd `m`-cycle (`m ≥ 3`) of a rational polynomial `P` and any positive
period `n` with `m ▷ n` (`n = 1`, any even `n ≥ 2`, or any odd `n > m`), constructs
a certified exact-period `MinimalOrbit P n`. -/
def realizeOddCycle {m : Nat} (hm3 : 3 ≤ m) (hOdd : m % 2 = 1)
    (input : CycleInput m) (n : Nat) (hGt : SharkovskyGt m n) :
    MinimalOrbit input.polynomial n :=
  realizeOddCycleAux m hm3 hOdd (Nat.le_refl m) input n hGt

end Purelib.Dynamics.Interval.Sharkovsky
end
