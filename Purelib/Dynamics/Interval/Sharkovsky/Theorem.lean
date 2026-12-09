module

public import Purelib.Dynamics.Interval.Sharkovsky.Order
public import Purelib.Dynamics.Interval.Sharkovsky.CycleInput
import Purelib.Dynamics.Interval.Sharkovsky.OddCycle
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Dynamics.Interval.Sharkovsky.PermGraph

/-!
# Full constructive Sharkovsky theorem

Completes the constructive proof of Sharkovsky's theorem for arbitrary rational
polynomials `P` and minimal `m`-cycles `input : CycleInput m`:

```text
3 ▷ 5 ▷ 7 ▷ 9 ▷ ... ▷ 2·3 ▷ 2·5 ▷ ... ▷ 2^r·(2k+1) ▷ ... ▷ 8 ▷ 4 ▷ 2 ▷ 1.
```

1. `realizePeriodTwoOfEven`: every minimal even `m`-cycle (`m ≥ 4`) forces an
   exact period-2 orbit (either via a clean `Left ↔ Right` swap producing two
   strictly disjoint intervals `J → K → J`, or via a same-side vertex producing
   an odd cycle `3 ≤ m' < m` and invoking `realizeOddCycle`).
2. `liftFromSquare`: lifts an exact period-`n'` orbit of `P^[2]` (`n' ≥ 2`) to
   an exact period-`2 * n'` orbit of `P` (deciding `P^[n'](z) ≃ z` via
   `Sidecar.compareOrder`; if it halves to odd period `n' ≥ 3`, `realizeOddCycle`
   directly produces period `2 * n'`).
3. `Sharkovsky.construct`: total constructive realization of `MinimalOrbit P n`
   for every `input : CycleInput m` and `n` with `SharkovskyGt m n`, recovering
   period-three forcing at `m = 3` (`constructOfThreeCycle`).
-/

public section
namespace Purelib.Dynamics.Interval.Sharkovsky

open Purelib.Data
open Purelib.Data.Function (iterateMap)
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration (iterate iterateChannel)
open Purelib.Polynomial.Dense.Rational
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Dynamics.Interval
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.Dynamics.Interval.Itinerary
open Purelib.Dynamics.Interval.Markov

/-! ### Helper: constructive finite scan for even-cycle classification -/

private def anyFinT : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p ⟨n, Nat.lt_succ_self n⟩ || anyFinT n (fun i => p i.castSucc)

private def findFinT : (n : Nat) → (p : Fin n → Bool) → anyFinT n p = true →
    { i : Fin n // p i = true }
  | 0, _, h => nomatch h
  | n + 1, p, h =>
    match hTop : p ⟨n, Nat.lt_succ_self n⟩ with
    | true => ⟨⟨n, Nat.lt_succ_self n⟩, hTop⟩
    | false =>
      have hRest : anyFinT n (fun i => p i.castSucc) = true := by
        dsimp only [anyFinT] at h
        rw [hTop] at h
        exact h
      let ⟨i, hi⟩ := findFinT n (fun i => p i.castSucc) hRest
      ⟨i.castSucc, hi⟩

private theorem anyFinT_of_true : {n : Nat} → {p : Fin n → Bool} →
    (i : Fin n) → p i = true → anyFinT n p = true
  | 0, _, i, _ => nomatch i
  | n + 1, p, i, hi => by
    dsimp only [anyFinT]
    by_cases hEq : i.val = n
    · have hI : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hEq
      rw [hI] at hi
      rw [hi]; rfl
    · have hLt : i.val < n := by omega0
      have hI : i = (⟨i.val, hLt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hI] at hi
      have hRec := anyFinT_of_true (p := fun j : Fin n => p j.castSucc) ⟨i.val, hLt⟩ hi
      rw [hRec, Bool.or_true]

private theorem eq_false_of_anyFinT_false {n : Nat} {p : Fin n → Bool}
    (hFalse : anyFinT n p = false) (i : Fin n) : p i = false := by
  cases h : p i with
  | false => rfl
  | true =>
    have hT := anyFinT_of_true i h
    rw [hFalse] at hT
    nomatch hT

/-- Transport a weak comparison across an operational equivalence on the left channel. -/
private def weakReplaceL {a a' b : CoherentNamed} (w : Weak a b)
    (eq : NamedEquivalent a.name a'.name) : Weak a' b :=
  match w with
  | .inl lt => .inl (lt.replaceFirst eq).2.val
  | .inr same => .inr (eq.symm.trans same)

/-- Transport a weak comparison across an operational equivalence on the right channel. -/
private def weakReplaceR {a b b' : CoherentNamed} (w : Weak a b)
    (eq : NamedEquivalent b.name b'.name) : Weak a b' :=
  match w with
  | .inl lt => .inl (lt.replaceSecond eq).2.val
  | .inr same => .inr (same.trans eq)

/-- Scan downward in `{0, ..., c - 1}` for an index `a` with `a + 1 ≤ f a` and `f (a + 1) ≤ a`. -/
private def scanLeftCenter (f : Nat → Nat) (c : Nat) (h0 : 0 < f 0) :
    (k : Nat) → k < c → f (k + 1) ≤ k → (∀ u ≤ c, f u ≠ u) →
    { a : Nat // a < c ∧ a + 1 ≤ f a ∧ f (a + 1) ≤ a }
  | 0, hk, hNext, _ => ⟨0, hk, by omega0, hNext⟩
  | k + 1, hk, hNext, hNoFix =>
    if hGt : k + 1 < f (k + 1) then
      ⟨k + 1, hk, by omega0, hNext⟩
    else
      have hNe := hNoFix (k + 1) (by omega0)
      scanLeftCenter f c h0 k (by omega0) (by omega0) hNoFix

/-- **Even-forces-2 theorem:** Every minimal even `m`-cycle (`m ≥ 4`) forces an exact period-2 orbit. -/
def realizePeriodTwoOfEven {m : Nat} (hm4 : 4 ≤ m) (hEven : m % 2 = 0)
    (input : CycleInput m) : MinimalOrbit input.polynomial 2 := by
  let sc := sortCycle (by omega0 : 2 ≤ m) input
  let c := sc.centerIndex.val
  have hcLt : c.val < m - 1 := c.isLt
  -- Decide constructively whether `sc.perm` has a same-side vertex relative to `{0, ..., c} | {c+1, ..., m-1}`.
  let leftSamePred : Fin (c.val + 1) → Bool := fun i =>
    decide ((sc.perm ⟨i.val, by omega0⟩).val ≤ c.val)
  let rightSamePred : Fin (m - (c.val + 1)) → Bool := fun i =>
    decide (c.val + 1 ≤ (sc.perm ⟨c.val + 1 + i.val, by omega0⟩).val)
  if hL : anyFinT (c.val + 1) leftSamePred = true then
    let ⟨i, hi⟩ := findFinT (c.val + 1) leftSamePred hL
    have hSame : ∃ z : Fin ((m - 1) + 1),
        (z.val ≤ c.val ∧ (sc.perm z).val ≤ c.val) ∨
        (c.val + 1 ≤ z.val ∧ c.val + 1 ≤ (sc.perm z).val) :=
      ⟨⟨i.val, by omega0⟩, Or.inl ⟨Nat.le_of_lt_succ i.isLt, of_decide_eq_true hi⟩⟩
    let w := extractOddOfEvenSameSide hm4 hEven sc hSame
    exact CycleInput.ofMinimalOrbit_polynomial w.orbit ▸
      realizeOddCycle w.geThree w.odd (CycleInput.ofMinimalOrbit w.orbit) 2
        (sharkovskyGt_of_odd w.odd w.geThree (by decide) (Or.inr (Or.inl rfl)))
  else if hR : anyFinT (m - (c.val + 1)) rightSamePred = true then
    let ⟨i, hi⟩ := findFinT (m - (c.val + 1)) rightSamePred hR
    have hSame : ∃ z : Fin ((m - 1) + 1),
        (z.val ≤ c.val ∧ (sc.perm z).val ≤ c.val) ∨
        (c.val + 1 ≤ z.val ∧ c.val + 1 ≤ (sc.perm z).val) :=
      ⟨⟨c.val + 1 + i.val, by omega0⟩, Or.inr ⟨Nat.le_add_right (c.val + 1) i.val, of_decide_eq_true hi⟩⟩
    let w := extractOddOfEvenSameSide hm4 hEven sc hSame
    exact CycleInput.ofMinimalOrbit_polynomial w.orbit ▸
      realizeOddCycle w.geThree w.odd (CycleInput.ofMinimalOrbit w.orbit) 2
        (sharkovskyGt_of_odd w.odd w.geThree (by decide) (Or.inr (Or.inl rfl)))
  else
    -- Clean `Left ↔ Right` swap: `π` maps `Left = {0, ..., c}` into `Right = {c+1, ..., m-1}` and back!
    have hLF : anyFinT (c.val + 1) leftSamePred = false := by
      cases hB : anyFinT (c.val + 1) leftSamePred
      · rfl
      · exact False.elim (hL hB)
    have hRF : anyFinT (m - (c.val + 1)) rightSamePred = false := by
      cases hB : anyFinT (m - (c.val + 1)) rightSamePred
      · rfl
      · exact False.elim (hR hB)
    have hLtoR : ∀ r : Fin ((m - 1) + 1), r.val ≤ c.val → c.val + 1 ≤ (sc.perm r).val := fun r hr => by
      have hF := eq_false_of_anyFinT_false hLF ⟨r.val, by omega0⟩
      dsimp only [leftSamePred] at hF
      have hEqR : (⟨r.val, by omega0⟩ : Fin ((m - 1) + 1)) = r := Fin.ext rfl
      rw [hEqR] at hF
      by_cases hLe : (sc.perm r).val ≤ c.val
      · rw [decide_eq_true hLe] at hF; nomatch hF
      · omega0
    have hRtoL : ∀ r : Fin ((m - 1) + 1), c.val + 1 ≤ r.val → (sc.perm r).val ≤ c.val := fun r hr => by
      have hF := eq_false_of_anyFinT_false hRF ⟨r.val - (c.val + 1), by omega0⟩
      dsimp only [rightSamePred] at hF
      have hEqR : (⟨c.val + 1 + (r.val - (c.val + 1)), by omega0⟩ : Fin ((m - 1) + 1)) = r :=
        Fin.ext (by change c.val + 1 + (r.val - (c.val + 1)) = r.val; omega0)
      rw [hEqR] at hF
      by_cases hGe : c.val + 1 ≤ (sc.perm r).val
      · rw [decide_eq_true hGe] at hF; nomatch hF
      · omega0
    -- By pigeonhole, `c + 1 = m / 2 ≥ 2`, so `1 ≤ c`.
    let f1 : Fin (c.val + 1) → Fin (m - (c.val + 1)) := fun i =>
      ⟨(sc.perm ⟨i.val, by omega0⟩).val - (c.val + 1), by
        have := (sc.perm ⟨i.val, by omega0⟩).isLt; omega0⟩
    have h1Le : c.val + 1 ≤ m - (c.val + 1) := injective_fin_le f1 (fun i j hEq => by
      have hV : (sc.perm ⟨i.val, by omega0⟩).val - (c.val + 1) =
          (sc.perm ⟨j.val, by omega0⟩).val - (c.val + 1) := congrArg Fin.val hEq
      have hi := hLtoR ⟨i.val, by omega0⟩ (Nat.le_of_lt_succ i.isLt)
      have hj := hLtoR ⟨j.val, by omega0⟩ (Nat.le_of_lt_succ j.isLt)
      have hP := sc.perm_injective (Fin.ext (by omega0) : sc.perm ⟨i.val, by omega0⟩ = sc.perm ⟨j.val, by omega0⟩)
      have hIJ : i.val = j.val := congrArg (fun x : Fin ((m - 1) + 1) => x.val) hP
      exact Fin.ext hIJ)
    let f2 : Fin (m - (c.val + 1)) → Fin (c.val + 1) := fun i =>
      ⟨(sc.perm ⟨c.val + 1 + i.val, by omega0⟩).val, by
        have := hRtoL ⟨c.val + 1 + i.val, by omega0⟩ (Nat.le_add_right (c.val + 1) i.val); omega0⟩
    have h2Le : m - (c.val + 1) ≤ c.val + 1 := injective_fin_le f2 (fun i j hEq => by
      have hVal : (sc.perm ⟨c.val + 1 + i.val, by omega0⟩).val =
          (sc.perm ⟨c.val + 1 + j.val, by omega0⟩).val := congrArg (fun x : Fin (c.val + 1) => x.val) hEq
      have hP := sc.perm_injective (Fin.ext hVal)
      have hV : c.val + 1 + i.val = c.val + 1 + j.val := congrArg (fun x : Fin ((m - 1) + 1) => x.val) hP
      exact Fin.ext (by omega0))
    have hCPos : 1 ≤ c.val := by omega0
    -- Inspect `π²` on `Left = {0, ..., c}`: it maps `Left → Left` with no fixed points (`m ≥ 4`).
    let fSq : Nat → Nat := fun u =>
      if h : u < (m - 1) + 1 then (sc.perm (sc.perm ⟨u, h⟩)).val else 0
    have hSqNoFix : ∀ u ≤ c.val, fSq u ≠ u := fun u hu hEq => by
      dsimp only [fSq] at hEq
      rw [dite_eq_left (by omega0)] at hEq
      have hFix : iterateMap sc.perm 2 ⟨u, by omega0⟩ = ⟨u, by omega0⟩ := Fin.ext hEq
      exact sc.perm_iterate_ne ⟨u, by omega0⟩ 2 (by decide) (by omega0) hFix
    have hSq0 : 0 < fSq 0 := by
      have hNe := hSqNoFix 0 (Nat.zero_le c.val)
      omega0
    have hSqC : fSq c.val ≤ c.val - 1 := by
      have hLe : fSq c.val ≤ c.val := by
        dsimp only [fSq]; rw [dite_eq_left (by omega0)]
        exact hRtoL (sc.perm ⟨c.val, by omega0⟩) (hLtoR ⟨c.val, by omega0⟩ (Nat.le_refl _))
      have hNe := hSqNoFix c.val (Nat.le_refl _)
      omega0
    have hSqLast : fSq ((c.val - 1) + 1) ≤ c.val - 1 := by
      have hEq : (c.val - 1) + 1 = c.val := by omega0
      rw [hEq]; exact hSqC
    let ⟨a, haLt, haUp, haDown⟩ := scanLeftCenter fSq c.val hSq0 (c.val - 1) (by omega0) hSqLast hSqNoFix
    let rA : Fin ((m - 1) + 1) := ⟨a, by omega0⟩
    let rA1 : Fin ((m - 1) + 1) := ⟨a + 1, by omega0⟩
    let b1 : Fin ((m - 1) + 1) := sc.perm rA
    let b2 : Fin ((m - 1) + 1) := sc.perm rA1
    have hb1Ge : c.val + 1 ≤ b1.val := hLtoR rA (by change a ≤ c.val; omega0)
    have hb2Ge : c.val + 1 ≤ b2.val := hLtoR rA1 (by change a + 1 ≤ c.val; omega0)
    have hbNe : b1 ≠ b2 := fun hEq => by
      have hR := sc.perm_injective hEq
      have hV : a = a + 1 := congrArg Fin.val hR
      omega0
    have hbNeVal : b1.val ≠ b2.val := fun h => hbNe (Fin.ext h)
    have hPb1Ge : a + 1 ≤ (sc.perm b1).val := by
      dsimp only [fSq] at haUp; rw [dite_eq_left (by omega0)] at haUp; exact haUp
    have hPb2Le : (sc.perm b2).val ≤ a := by
      dsimp only [fSq] at haDown; rw [dite_eq_left (by omega0)] at haDown; exact haDown
    -- Order `b1, b2` as `loR < hiR` in `Right`, forming 4 strictly ordered channels:
    -- `p_a < p_{a+1} < p_{loR} < p_{hiR}` (3-region partition with non-adjacent `0 = J` and `2 = K`!).
    let loR : Fin ((m - 1) + 1) := if b1.val < b2.val then b1 else b2
    let hiR : Fin ((m - 1) + 1) := if b1.val < b2.val then b2 else b1
    have hLoLtHi : loR.val < hiR.val := by
      dsimp only [loR, hiR]; split <;> omega0
    have hA1LtLo : rA1.val < loR.val := by
      dsimp only [rA1, loR]; split <;> omega0
    let pts : Fin 4 → CoherentNamed := fun i =>
      match i with
      | ⟨0, _⟩ => sc.partition.points rA
      | ⟨1, _⟩ => sc.partition.points rA1
      | ⟨2, _⟩ => sc.partition.points loR
      | ⟨3, _⟩ => sc.partition.points hiR
    let part3 : OrderedPartition 3 :=
      { points := pts
        owners := fun i => match i with
          | ⟨0, _⟩ => sc.partition.owners rA
          | ⟨1, _⟩ => sc.partition.owners rA1
          | ⟨2, _⟩ => sc.partition.owners loR
          | ⟨3, _⟩ => sc.partition.owners hiR
        reals := fun i => match i with
          | ⟨0, _⟩ => sc.partition.reals rA
          | ⟨1, _⟩ => sc.partition.reals rA1
          | ⟨2, _⟩ => sc.partition.reals loR
          | ⟨3, _⟩ => sc.partition.reals hiR
        stepOrder := fun i => match i with
          | ⟨0, _⟩ => sc.partition.orderOfLt (i := rA) (j := rA1) (by dsimp only [rA, rA1]; omega0)
          | ⟨1, _⟩ => sc.partition.orderOfLt (i := rA1) (j := loR) hA1LtLo
          | ⟨2, _⟩ => sc.partition.orderOfLt (i := loR) (j := hiR) hLoLtHi }
    -- Covering edges `0 → 2` (`J → K`) and `2 → 0` (`K → J`)!
    have hCov02 : CoverEdge input.polynomial part3 ⟨0, by decide⟩ ⟨2, by decide⟩ := by
      by_cases hOrd : b1.val < b2.val
      · have hLo : loR = b1 := ite_eq_left hOrd
        have hHi : hiR = b2 := ite_eq_left hOrd
        have wL : Weak (output input.polynomial (sc.partition.points rA)) (sc.partition.points loR) :=
          .inr (hLo ▸ sc.perm_image rA)
        have wR : Weak (sc.partition.points hiR) (output input.polynomial (sc.partition.points rA1)) :=
          .inr (hHi ▸ (sc.perm_image rA1).symm)
        exact .inl ⟨wL, wR⟩
      · have hLo : loR = b2 := ite_eq_right hOrd
        have hHi : hiR = b1 := ite_eq_right hOrd
        have wL : Weak (output input.polynomial (sc.partition.points rA1)) (sc.partition.points loR) :=
          .inr (hLo ▸ sc.perm_image rA1)
        have wR : Weak (sc.partition.points hiR) (output input.polynomial (sc.partition.points rA)) :=
          .inr (hHi ▸ (sc.perm_image rA).symm)
        exact .inr ⟨wL, wR⟩
    have hCov20 : CoverEdge input.polynomial part3 ⟨2, by decide⟩ ⟨0, by decide⟩ := by
      by_cases hOrd : b1.val < b2.val
      · have hLo : loR = b1 := ite_eq_left hOrd
        have hHi : hiR = b2 := ite_eq_left hOrd
        have wL : Weak (output input.polynomial (sc.partition.points hiR)) (sc.partition.points rA) :=
          weakReplaceL (sc.partition.weakOfLe (i := sc.perm b2) (j := rA) hPb2Le)
            (hHi ▸ (sc.perm_image b2).symm)
        have wR : Weak (sc.partition.points rA1) (output input.polynomial (sc.partition.points loR)) :=
          weakReplaceR (sc.partition.weakOfLe (i := rA1) (j := sc.perm b1) hPb1Ge)
            (hLo ▸ (sc.perm_image b1).symm)
        exact .inr ⟨wL, wR⟩
      · have hLo : loR = b2 := ite_eq_right hOrd
        have hHi : hiR = b1 := ite_eq_right hOrd
        have wL : Weak (output input.polynomial (sc.partition.points loR)) (sc.partition.points rA) :=
          weakReplaceL (sc.partition.weakOfLe (i := sc.perm b2) (j := rA) hPb2Le)
            (hLo ▸ (sc.perm_image b2).symm)
        have wR : Weak (sc.partition.points rA1) (output input.polynomial (sc.partition.points hiR)) :=
          weakReplaceR (sc.partition.weakOfLe (i := rA1) (j := sc.perm b1) hPb1Ge)
            (hHi ▸ (sc.perm_image b1).symm)
        exact .inl ⟨wL, wR⟩
    let graph3 : MarkovGraph input.polynomial part3 :=
      { adj := fun i j => (i.val == 0 && j.val == 2) || (i.val == 2 && j.val == 0)
        cover := fun i j hAdj => by
          match i, j with
          | ⟨0, _⟩, ⟨2, _⟩ => exact hCov02
          | ⟨2, _⟩, ⟨0, _⟩ => exact hCov20
          | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩
          | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
          | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => nomatch hAdj }
    let cyc2 : AdmissibleCycle graph3 2 (by decide) :=
      { word := fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
        stepValid := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl }
    have hDeg : 2 ≤ (Ascending.ofAscending input.polynomial).natDegree :=
      sc.degree_ge_two_of_ge_three (by omega0)
    let excl : (s : Nat) → 1 ≤ s → s < 2 → ShiftExclusion cyc2 s := fun s sPos sLt => by
      have hs1 : s = 1 := by omega0
      subst hs1
      exact .nonAdjacent ⟨0, by decide⟩ (Or.inl (by change 0 + 1 < 2; decide))
    exact MinimalOrbit.ofMarkovOrbit (realizeCycleOfDegree graph3 cyc2 hDeg excl)

/-! ### Lifting a period-`n'` orbit of `P^[2]` to period `2 * n'` of `P` -/

/-- Lift an exact period-`n'` orbit (`n' ≥ 2`) of `P^[2]` to an exact period-`2 * n'` orbit of `P`. -/
def liftFromSquare {polynomial : CoefficientPolynomial} {n' : Nat} (hn'2 : 2 ≤ n')
    (orbSq : MinimalOrbit (iterate polynomial 2) n') :
    MinimalOrbit polynomial (2 * n') := by
  let z := orbSq.base
  let zOwner := orbSq.baseOwner
  let zReal := orbSq.baseReal
  let zn := iterateChannel polynomial n' z
  let znOwner := iterateSidecar polynomial n' zOwner
  let znReal := iterateReal polynomial n' zReal
  have hRet2n : NamedEquivalent (iterateChannel polynomial (2 * n') z).name z.name := by
    have hComm : n' * 2 = 2 * n' := Nat.mul_comm n' 2
    have hEq := iterateChannel_iterate_eq polynomial 2 n' z
    rw [hComm] at hEq
    exact hEq.symm.trans orbSq.returns
  match (Sidecar.compareOrder zOwner znOwner zReal znReal).order with
  | .inl zEqZn =>
    -- `z ≃ P^[n'](z)`: `n'` must be odd (`≥ 3`), giving an odd minimal `n'`-cycle of `P`,
    -- from which `realizeOddCycle` constructs an exact period-`2 * n'` orbit!
    have hOddN' : n' % 2 = 1 := by
      by_cases hEven : n' % 2 = 0
      · exfalso
        have hHalf : 2 * (n' / 2) = n' := by
          have h := Data.Nat.Division.mod_add_div n' 2
          rw [hEven, Nat.zero_add] at h; exact h
        have hKPos : 0 < n' / 2 := by
          cases hQ : n' / 2 with
          | zero => rw [hQ] at hHalf; omega0
          | succ _ => exact Nat.zero_lt_succ _
        have hKLt : n' / 2 < n' := by
          generalize n' / 2 = q at hHalf
          omega0
        have hSqK : NamedEquivalent (iterateChannel (iterate polynomial 2) (n' / 2) z).name z.name := by
          have hIt := iterateChannel_iterate_eq polynomial 2 (n' / 2) z
          have hComm : (n' / 2) * 2 = n' := by rw [Nat.mul_comm]; exact hHalf
          rw [hComm] at hIt
          exact hIt.trans zEqZn.symm
        exact orbSq.distinctFromBase (n' / 2) hKPos hKLt ⟨hSqK.symm⟩
      · have hLt := Nat.mod_lt n' (by decide : 0 < 2)
        omega0
    have hn'3 : 3 ≤ n' := by omega0
    let orbOdd : MinimalOrbit polynomial n' :=
      { positive := by omega0
        base := z
        baseOwner := zOwner
        baseReal := zReal
        returns := zEqZn.symm
        distinctFromBase := fun t tPos tLt ⟨hEqT⟩ => by
          have hSqT : NamedEquivalent (iterateChannel (iterate polynomial 2) t z).name z.name := by
            have hIt := iterateChannel_iterate_eq polynomial 2 t z
            have hTwo : t * 2 = t + t := by omega0
            rw [hTwo, iterateChannel_add] at hIt
            have hStep : NamedEquivalent (iterateChannel polynomial t (iterateChannel polynomial t z)).name z.name :=
              (Itinerary.iterate_congr polynomial t hEqT.symm).trans hEqT.symm
            exact hIt.trans hStep
          exact orbSq.distinctFromBase t tPos tLt ⟨hSqT.symm⟩ }
    exact CycleInput.ofMinimalOrbit_polynomial orbOdd ▸
      realizeOddCycle hn'3 hOddN' (CycleInput.ofMinimalOrbit orbOdd) (2 * n')
        (sharkovskyGt_of_odd hOddN' hn'3 (by omega0) (Or.inr (Or.inl (Nat.mul_mod_right 2 n'))))
  | .inr hStrict =>
    -- `z ≠ P^[n'](z)`: `z` itself has exact period `2 * n'` under `P`!
    have hNeZn : ¬ Nonempty (NamedEquivalent z.name zn.name) := fun ⟨hEq⟩ =>
      match hStrict with
      | .inl lt => (lt.replaceSecond hEq.symm).2.val.false_of_self
      | .inr gt => (gt.replaceFirst hEq.symm).2.val.false_of_self
    exact
      { positive := by omega0
        base := z
        baseOwner := zOwner
        baseReal := zReal
        returns := hRet2n
        distinctFromBase := fun t tPos tLt ⟨hEqT⟩ => by
          have hSqT : NamedEquivalent (iterateChannel (iterate polynomial 2) t z).name z.name := by
            have hIt := iterateChannel_iterate_eq polynomial 2 t z
            have hTwo : t * 2 = t + t := by omega0
            rw [hTwo, iterateChannel_add] at hIt
            have hStep : NamedEquivalent (iterateChannel polynomial t (iterateChannel polynomial t z)).name z.name :=
              (Itinerary.iterate_congr polynomial t hEqT.symm).trans hEqT.symm
            exact hIt.trans hStep
          have hDvd : n' ∣ t := orbSq.period_dvd_of_returns hSqT
          rcases hDvd with ⟨q, hq⟩
          have hQ1 : q = 1 := by
            cases q with
            | zero => rw [Nat.mul_zero] at hq; omega0
            | succ q' =>
              cases q' with
              | zero => rfl
              | succ q'' =>
                have hBig : 2 * n' ≤ n' * (q'' + 1 + 1) := by
                  rw [Nat.mul_comm n' (q'' + 1 + 1)]
                  exact Nat.mul_le_mul_right n' (by omega0)
                omega0
          have hTEq : t = n' := by rw [hq, hQ1, Nat.mul_one]
          rw [hTEq] at hEqT
          exact hNeZn ⟨hEqT⟩ }

/-! ### Full constructive Sharkovsky theorem (structural recursion on `fuel ≥ m`) -/

/-- Transporting a `CycleInput` across an equality of period indices preserves `polynomial`. -/
private theorem cycleInput_cast_polynomial {a b : Nat} (h : a = b) (inp : CycleInput a) :
    (h ▸ inp).polynomial = inp.polynomial := by
  subst h; rfl

/-- Fuel-indexed full Sharkovsky construction by structural recursion on `fuel ≥ m`. -/
private def constructAux : (fuel : Nat) → {m : Nat} → (hLe : m ≤ fuel) →
    (input : CycleInput m) → (n : Nat) → (hGt : SharkovskyGt m n) →
    MinimalOrbit input.polynomial n
  | 0, m, hLe, input, _, _ => False.elim (by have := input.pos; omega0)
  | fuel + 1, m, hLe, input, n, hGt =>
    if hm1 : m = 1 then
      False.elim (not_sharkovskyGt_one n (hm1 ▸ hGt))
    else if hn1 : n = 1 then
      hn1 ▸ (sortCycle (by have := input.pos; omega0 : 2 ≤ m) input).realizeFixedPoint
    else if hOddM : m % 2 = 1 then
      realizeOddCycle (by have := input.pos; omega0) hOddM input n hGt
    else
      have hEvenM : m % 2 = 0 := by
        have hLt := Nat.mod_lt m (by decide : 0 < 2)
        omega0
      if hn2 : n = 2 then
        have hm4 : 4 ≤ m := by
          by_cases hm2 : m = 2
          · have h22 : SharkovskyGt 2 2 := by rw [hm2, hn2] at hGt; exact hGt
            exact False.elim (SharkovskyGt.irrefl 2 h22)
          · have := input.pos; omega0
        hn2 ▸ realizePeriodTwoOfEven hm4 hEvenM input
      else if hOddN : n % 2 = 1 then
        have hn3 : 3 ≤ n := by have := hGt.2.1; omega0
        False.elim (not_sharkovskyGt_even_odd hEvenM hOddN hn3 hGt)
      else
        have hEvenN : n % 2 = 0 := by
          have hLt := Nat.mod_lt n (by decide : 0 < 2)
          omega0
        let m' := m / 2
        let n' := n / 2
        have hM2 : 2 * m' = m := by
          have h := Data.Nat.Division.mod_add_div m 2
          rw [hEvenM, Nat.zero_add] at h; exact h
        have hN2 : 2 * n' = n := by
          have h := Data.Nat.Division.mod_add_div n 2
          rw [hEvenN, Nat.zero_add] at h; exact h
        have hm'Pos : 0 < m' := by
          cases hQ : m' with
          | zero => rw [hQ] at hM2; have := input.pos; omega0
          | succ _ => exact Nat.zero_lt_succ _
        have hn'Pos : 0 < n' := by
          cases hQ : n' with
          | zero => rw [hQ] at hN2; have := hGt.2.1; omega0
          | succ _ => exact Nat.zero_lt_succ _
        have hn'2 : 2 ≤ n' := by
          by_cases h1 : n' = 1
          · rw [h1] at hN2; exact False.elim (hn2 hN2.symm)
          · omega0
        have hGtHalf : SharkovskyGt m' n' :=
          (sharkovskyGt_double hm'Pos hn'Pos).mpr (by rw [hM2, hN2]; exact hGt)
        let hInput2 : CycleInput (2 * m') := hM2.symm ▸ input
        have hPolyEq : hInput2.polynomial = input.polynomial :=
          cycleInput_cast_polynomial hM2.symm input
        have hRec : MinimalOrbit (iterate input.polynomial 2) n' := by
          have orbSq := constructAux fuel (by omega0 : m' ≤ fuel) (hInput2.halfOfSquare hm'Pos) n' hGtHalf
          have hP : (hInput2.halfOfSquare hm'Pos).polynomial = iterate input.polynomial 2 :=
            (CycleInput.halfOfSquare_polynomial hm'Pos hInput2).trans (congrArg (fun p => iterate p 2) hPolyEq)
          exact hP ▸ orbSq
        hN2 ▸ liftFromSquare hn'2 hRec

/-- **Full Constructive Sharkovsky Theorem:**
For any rational polynomial `P`, any admitted minimal `m`-cycle `input : CycleInput m`,
and any positive period `n` strictly dominated by `m` in the Sharkovsky order (`m ▷ n`),
constructs a certified exact-period `MinimalOrbit P n` (with exact return identity,
minimal-period divisibility, all-time periodicity, and full pairwise separation). -/
def construct {m : Nat} (input : CycleInput m) (n : Nat) (hGt : SharkovskyGt m n) :
    MinimalOrbit input.polynomial n :=
  constructAux m (Nat.le_refl m) input n hGt

/-- Reflexive Sharkovsky forcing: any admitted minimal `m`-cycle and any `n` with `m ▷= n`
yield a certified exact-period `MinimalOrbit P n` (reusing `input` directly when `m = n`). -/
def constructGe {m : Nat} (input : CycleInput m) (n : Nat) (hGe : SharkovskyGe m n) :
    MinimalOrbit input.polynomial n :=
  if hEq : m = n then
    hEq ▸ input.toMinimalOrbit
  else
    have hGt : SharkovskyGt m n := by
      rcases hGe with ⟨_, h⟩ | hGt
      · exact False.elim (hEq h)
      · exact hGt
    construct input n hGt

/-- Recovery of period-three forcing: any validated three-cycle `Input` produces a
certified `MinimalOrbit input.polynomial n` for every positive `n` (via `construct`
for `n ≠ 3` and direct reuse for `n = 3`). -/
def constructOfThreeCycle (input : Input) (n : Nat) (pos : 0 < n) :
    MinimalOrbit input.polynomial n :=
  if h3 : n = 3 then
    h3 ▸ (CycleInput.ofThreeCycle_polynomial input ▸ (CycleInput.ofThreeCycle input).toMinimalOrbit)
  else
    CycleInput.ofThreeCycle_polynomial input ▸
      construct (CycleInput.ofThreeCycle input) n (sharkovskyGt_of_three pos h3)

end Purelib.Dynamics.Interval.Sharkovsky
end
