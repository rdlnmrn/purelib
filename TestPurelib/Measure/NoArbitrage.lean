module

import Purelib.Measure.Filtration.NoArbitrage.Theorem
import Purelib.Measure.Distribution.Empirical.Basic
import Purelib.Data.List.Filter
import Purelib.Data.List.Membership
meta import Purelib.Measure.Filtration.NoArbitrage.Theorem
meta import Purelib.Measure.Distribution.Empirical.Basic

/-! One- and two-period binomial and trinomial markets, including earlier and localized final-step arbitrages. -/

namespace TestPurelib.Measure.NoArbitrage

open Purelib.Measure
open Purelib.Measure.Filtration.NoArbitrage
open Purelib.Data.Rat.Fraction (Rational)

private abbrev Event (n : Nat) := Fin n → Bool

private def separate {n : Nat} (x : Fin n) : List (Event n) → Bool
  | [] => true
  | e :: es => if e x && unionEvents es x then false else separate x es

private theorem disjoint_of_separate {n : Nat} {D : Distribution (Fin n)} :
    ∀ {es : List (Event n)}, (∀ x, separate x es = true) → MutuallyDisjointOn D.atoms es
  | [], _ => trivial
  | e :: es, h => by
    refine ⟨?_, disjoint_of_separate (fun x => ?_)⟩
    · intro w _ both
      have no := h w.item
      rw [separate, both.1, both.2] at no
      exact Bool.noConfusion no
    · have yes := h x
      cases pair : e x && unionEvents es x <;> rw [separate, pair] at yes
      · exact yes
      · exact Bool.noConfusion yes

private def partition {n : Nat} (D : Distribution (Fin n)) (es : List (Event n))
    (sep : ∀ x, separate x es = true) (cover : ∀ x, unionEvents es x = true)
    (pos : ∀ i : Fin es.length, 0 < D.probability (es[i.val]'i.isLt)) : PositiveEventPartition D where
  events := es
  disjoint := disjoint_of_separate sep
  covers w _ := cover w.item
  positive e m := by
    obtain ⟨i, hi, eq⟩ := Purelib.Data.List.Membership.getElem_of_mem m
    exact eq ▸ pos ⟨i, hi⟩

private def points (n : Nat) := List.ofFn (fun i : Fin n => i)

private def first {n : Nat} (e : Event n) := (points n).find? e

private def children {n : Nat} (es : List (Event n)) (e : Event n) :=
  es.filter fun f => (first f).any e

private def refineCells {n : Nat} {D : Distribution (Fin n)} (P Q : PositiveEventPartition D)
    (sep : ∀ (i : Fin P.events.length) x, separate x (children Q.events (P.events[i.val]'i.isLt)) = true)
    (agree : ∀ (i : Fin P.events.length) x, unionEvents (children Q.events (P.events[i.val]'i.isLt)) x =
      (P.events[i.val]'i.isLt) x) : PositivePartitionRefinement Q P where
  cellsFor := children Q.events
  cells_mem _ _ _ mem := (Purelib.Data.List.Filter.mem_filter.mp mem).1
  cells_disjoint e m := by
    obtain ⟨i, hi, eq⟩ := Purelib.Data.List.Membership.getElem_of_mem m
    exact eq ▸ disjoint_of_separate (sep ⟨i, hi⟩)
  agrees_on_atoms e m w _ := by
    obtain ⟨i, hi, eq⟩ := Purelib.Data.List.Membership.getElem_of_mem m
    exact eq ▸ agree ⟨i, hi⟩ w.item

private def rows (n b : Nat) := List.ofFn fun i : Fin b => fun x : Fin n => x.val / b == i.val
private def leaves (n : Nat) := List.ofFn fun i : Fin n => fun x : Fin n => x.val == i.val

set_option genInjectivity false in
private structure Tree (n : Nat) where
  law : Distribution (Fin n)
  root : PositiveEventPartition law
  middle : PositiveEventPartition law
  last : PositiveEventPartition law
  firstStep : PositivePartitionRefinement middle root
  secondStep : PositivePartitionRefinement last middle

private def binary : Tree 4 := by
  let D := empiricalDistribution (points 4) (by decide +kernel)
  let P := partition D [fun _ => true] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let Q := partition D (rows 4 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let R := partition D (leaves 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨D, P, Q, R, refineCells P Q (by decide +kernel) (by decide +kernel),
    refineCells Q R (by decide +kernel) (by decide +kernel)⟩

private def ternary : Tree 9 := by
  let D := empiricalDistribution (points 9) (by decide +kernel)
  let P := partition D [fun _ => true] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let Q := partition D (rows 9 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let R := partition D (leaves 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨D, P, Q, R, refineCells P Q (by decide +kernel) (by decide +kernel),
    refineCells Q R (by decide +kernel) (by decide +kernel)⟩

private def position {n : Nat} (e : Event n) := ((first e).map Fin.val).getD 0

private def intermediate {n : Nat} (b : Nat) (e : Event n) : Rational := 2 + ((3 * (position e / b) : Nat) : Rational)

private def oneStep {n : Nat} (t : Tree n) (b : Nat) (initial : Rational) :=
  (FiniteMarket.base t.root (d := 1) (fun _ _ => initial)).extend t.middle t.firstStep (fun _ => intermediate b)

private def twoStep {n : Nat} (t : Tree n) (b : Nat) (initial : Rational) (misprice : Bool) :=
  (oneStep t b initial).extend t.last t.secondStep fun _ e =>
    intermediate b e + ((position e % b : Nat) : Rational) - 1/2 +
      (if misprice && position e / b == 1 then 10 else 0)

private def fair {n : Nat} {D : Distribution (Fin n)} {P : PositiveEventPartition D} {F : Filtration D P}
    (M : FiniteMarket D 1 F) (depth : Nat) (initial : Rational) : Bool :=
  match fundamental_theorem_of_asset_pricing M with
  | .inl _ => false
  | .inr E => (E.assetMartingale 0).values.length == depth &&
      decide (E.qDist.expectation (M.price 0) = initial) && (points n).all fun x => decide (0 < E.density x)

private def profits {n : Nat} {D : Distribution (Fin n)} {P : PositiveEventPartition D} {F : Filtration D P}
    (M : FiniteMarket D 1 F) (localized : Bool) : Bool :=
  match fundamental_theorem_of_asset_pricing M with
  | .inr _ => false
  | .inl A =>
    let gain := M.terminalGain A.strategy
    decide (0 < A.witness.weight) && decide (0 < gain A.witness.item) &&
      (points n).all (fun x => decide (0 ≤ gain x)) &&
      (!localized || (points n).any (fun x => decide (gain x = 0)))

#guard fair (oneStep binary 2 3) 2 3
#guard fair (oneStep ternary 3 3) 2 3
#guard fair (twoStep binary 2 3 false) 3 3
#guard fair (twoStep ternary 3 3 false) 3 3
#guard profits (oneStep binary 2 0) false
#guard profits (oneStep ternary 3 0) false
#guard profits (twoStep binary 2 0 false) false
#guard profits (twoStep ternary 3 3 true) true

example : Nonempty (oneStep binary 2 0).Arbitrage ↔ IsEmpty (EquivalentMartingaleMeasure (oneStep binary 2 0)) :=
  arbitrage_iff (oneStep binary 2 0)

example (E : EquivalentMartingaleMeasure (oneStep binary 2 3)) (s : (oneStep binary 2 3).TradingStrategy) :
    E.qDist.expectation ((oneStep binary 2 3).terminalGain s) = 0 :=
  E.expectation_gain_eq_zero s

end TestPurelib.Measure.NoArbitrage
