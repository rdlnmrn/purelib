module

public import Purelib.Measure.Filtration.NoArbitrage.Market
public import Purelib.GameTheory.SimplexVector
import Purelib.LinearAlgebra.LinearProgramming.Stiemke
import Purelib.Measure.Distribution.Conditioning.Density
import Purelib.Measure.Distribution.Indexed
import Purelib.Measure.Distribution.Partition.Expectation
import Purelib.Measure.Distribution.Partition.Indexed
import Purelib.Measure.Event.Selection
import Purelib.Measure.Weighted.PositiveOccurrence
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Algebra.Group.Basic
import Purelib.Data.Fin.Check
import Purelib.Data.List.Membership

/-! One-step Stiemke pricing alternative, single-step arbitrage realization, and pricing-density extension. -/

public section

namespace Purelib.Measure.Filtration.NoArbitrage

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra.LinearProgramming
open Purelib.GameTheory

variable {α : Type} {D : Distribution α} {d : Nat} {P Q : PositiveEventPartition D}
    {F : Filtration D P}

set_option genInjectivity false in
/-- A displayed coarse cell in a single refinement step of a discounted market. -/
structure TradingCell (M : FiniteMarket D d F) (ref : PositivePartitionRefinement Q P) (prices : CellPrices α d) where
  /-- Bounded position of the coarse event in the original list. -/ index : Fin P.events.length

namespace TradingCell

variable {M : FiniteMarket D d F} {ref : PositivePartitionRefinement Q P} {prices : CellPrices α d}
    (C : TradingCell M ref prices)

/-- The original event at the retained coarse position. -/
abbrev event := P.events[C.index.val]'C.index.isLt

/-- The actual list of fine cells assigned to this coarse event. -/
abbrev children := ref.cellsFor C.event

/-- Read the original child event at its retained position. -/
abbrev child (j : Fin C.children.length) := C.children[j.val]'j.isLt

private theorem member : C.event ∈ P.events := List.getElem_mem C.index.isLt

private theorem child_member (j : Fin C.children.length) : C.child j ∈ Q.events :=
  ref.cells_mem C.event C.member _ (List.getElem_mem j.isLt)

private theorem child_at {a : Weighted α} (retained : a ∈ D.atoms) (inside : C.event a.item = true) :
    ∃ j, C.child j a.item = true := by
  have selected := (ref.agrees_on_atoms C.event C.member a retained).trans inside
  obtain ⟨e, mem, yes⟩ := exists_mem_of_unionEvents_eq_true C.children a.item selected
  obtain ⟨j, hj, eq⟩ := Data.List.Membership.getElem_of_mem mem
  exact ⟨⟨j, hj⟩, (congrFun eq a.item).trans yes⟩

private theorem parent_at (j : Fin C.children.length) {a : Weighted α} (retained : a ∈ D.atoms)
    (inside : C.child j a.item = true) : C.event a.item = true :=
  (ref.agrees_on_atoms C.event C.member a retained).symm.trans
    (unionEvents_eq_true_of_mem C.children (C.child j) (List.getElem_mem j.isLt) _ inside)

private def increments (a : Fin d) (j : Fin C.children.length) : Rational :=
  prices a (C.child j) - M.quotes a C.event

set_option genInjectivity false in
/-- Positive conditional probabilities on the exact child list reproducing every parent quote. -/
structure RiskNeutral where
  /-- Normalized weights of the listed children. -/ weights : SimplexVector C.children.length
  /-- Every original child remains possible. -/ positive : ∀ j, 0 < weights.weight j
  /-- Child-weighted fine prices reproduce the parent price for each asset. -/
  fair : ∀ a, dot (fun j => prices a (C.child j)) weights.weight = M.quotes a C.event

private def normalize (q : PositiveKernel C.increments) : C.RiskNeutral := by
  have pos : 0 < sumFin q.point := by
    let w := positiveOccurrence C.event D.atoms (P.positive C.event C.member)
    obtain ⟨j, _⟩ := C.child_at w.property.1 w.property.2.1
    exact (q.positive j).trans_le
      (Purelib.Algebra.FiniteSum.Rational.Order.weight_le_sum _ (fun k => (q.positive k).le) j)
  let p := SimplexVector.normalize q.point (fun j => (q.positive j).le) pos
  refine ⟨p, fun j => Order.Arithmetic.mul_pos_direct (q.positive j) (Order.Field.inv_pos_direct pos), fun a => ?_⟩
  have eq := q.kernel a
  have zero : dot (C.increments a) p.weight = 0 :=
    (SimplexVector.mean_normalize _ _ _ _).trans ((congrArg (· * (sumFin q.point)⁻¹) eq).trans
      (Field.zero_mul_direct _))
  have sub := dot_sub (fun j => prices a (C.child j)) (fun _ => M.quotes a C.event) p.weight
  rw [show dot (fun _ => M.quotes a C.event) p.weight = M.quotes a C.event from p.mean_const _] at sub
  exact Purelib.Algebra.Group.eq_of_sub_eq_zero (sub.symm.trans zero)

private def stake (c : Rational) : P.PredictableStake :=
  ⟨fun x => Distribution.indicator C.event x * c, (P.indicatorOfMember C.event C.member).map (· * c)⟩

private def holdings (q : RowSeparation C.increments) : (M.extend Q ref prices).TradingStrategy :=
  (M.zeroStrategy, fun a => C.stake (q.multiplier a))

private theorem gain_on_child (q : RowSeparation C.increments) (k : Fin C.children.length)
    {w : Weighted α} (mem : w ∈ D.atoms) (fine : C.child k w.item = true) :
    (M.extend Q ref prices).terminalGain (C.holdings q) w.item = dot q.multiplier (fun a => C.increments a k) := by
  have coarse := C.parent_at k mem fine
  change M.terminalGain M.zeroStrategy w.item + sumFin _ = _
  rw [M.zero_gain, zero_add]
  apply sumFin_congr
  intro a
  change (Distribution.indicator C.event w.item * q.multiplier a) *
    (Q.readCells (prices a) w.item - P.readCells (M.quotes a) w.item) = _
  rw [Distribution.indicator, coarse, Field.one_mul,
    Q.readCells_selected _ mem (C.child_member k) fine,
    P.readCells_selected (M.quotes a) mem C.member coarse]
  rfl

private theorem gain_outside (q : RowSeparation C.increments) (x : α) (out : C.event x ≠ true) :
    (M.extend Q ref prices).terminalGain (C.holdings q) x = 0 := by
  change M.terminalGain M.zeroStrategy x + sumFin _ = _
  rw [M.zero_gain, zero_add]
  refine Eq.trans ?_ (sumFin_zero (n := d))
  apply sumFin_congr
  intro a
  change (Distribution.indicator C.event x * q.multiplier a) * _ = 0
  cases selected : C.event x with
  | true => exact (out selected).elim
  | false => rw [Distribution.indicator, selected, Field.zero_mul_direct, Field.zero_mul_direct]

private def arbitrage (q : RowSeparation C.increments) : (M.extend Q ref prices).Arbitrage :=
  let witness := positiveOccurrence (C.child q.index) D.atoms (Q.positive _ (C.child_member q.index))
  { strategy := C.holdings q
    nonnegative := fun w mem _ => by
      by_cases yes : C.event w.item = true
      · obtain ⟨k, fine⟩ := C.child_at mem yes
        exact (q.nonnegative k).trans_eq (C.gain_on_child q k mem fine).symm
      · exact (C.gain_outside q w.item yes).symm ▸ le_refl 0
    witness := witness.val, retained := witness.property.1, possible := witness.property.2.2
    profitable := q.positive.trans_eq (C.gain_on_child q q.index witness.property.1 witness.property.2.1).symm }

/-- Each original coarse cell yields either strictly positive conditional prices or an actual one-step arbitrage. -/
def singleStep : Sum C.RiskNeutral (M.extend Q ref prices).Arbitrage :=
  match stiemke_decide C.increments with
  | .inl q => .inl (C.normalize q)
  | .inr portfolio => .inr (C.arbitrage portfolio)

end TradingCell

/-- All certified conditional probabilities for one whole trading step, indexed by the original coarse cells. -/
abbrev ConditionalPrices (M : FiniteMarket D d F) (ref : PositivePartitionRefinement Q P) (prices : CellPrices α d) :=
  (i : Fin P.events.length) → (TradingCell.mk (M := M) (ref := ref) (prices := prices) i).RiskNeutral

/-- Compute all conditional price systems for a refinement or return the first witnessed predictable arbitrage. -/
def priceStep (M : FiniteMarket D d F) (ref : PositivePartitionRefinement Q P) (prices : CellPrices α d) :
    Sum (ConditionalPrices M ref prices) (M.extend Q ref prices).Arbitrage :=
  Data.Fin.collect _ (fun i => (TradingCell.mk (M := M) (ref := ref) (prices := prices) i).singleStep)

namespace ConditionalPrices

variable {M : FiniteMarket D d F} {ref : PositivePartitionRefinement Q P} {prices : CellPrices α d}

private abbrev cellAt (M : FiniteMarket D d F) (ref : PositivePartitionRefinement Q P) (prices : CellPrices α d)
    (i : Fin P.events.length) : TradingCell M ref prices := ⟨i⟩

local notation "cell" => cellAt M ref prices

private abbrev childDensity (C : TradingCell M ref prices) (j : Fin C.children.length) :=
  D.conditioningDensity (C.child j) (Q.positive _ (C.child_member j))

variable (p : ConditionalPrices M ref prices) (E : D.EquivalentDensity)

private def mixture (f : (i : Fin P.events.length) → Fin (cell i).children.length → Rational) :=
  (E.partition P).probabilities.mean fun i => (p i).weights.mean (f i)

private def density (x : α) : Rational := mixture p E fun i j => childDensity (cell i) j x

private theorem childNN (C : TradingCell M ref prices) (j : Fin C.children.length) (x : α) :
    0 ≤ childDensity C j x := D.conditioningDensity_nonnegative _ _ x

private theorem densityNN (x : α) : 0 ≤ density p E x :=
  (E.partition P).probabilities.le_mean fun i => (p i).weights.le_mean fun j => childNN (cell i) j x

private theorem densityPos (a : Weighted α) (kept : a ∈ D.atoms) : 0 < density p E a.item := by
  obtain ⟨e, mem, inside⟩ := P.toEventPartition.exists_selected_event a kept
  obtain ⟨k, hk, he⟩ := Data.List.Membership.getElem_of_mem mem
  let i : Fin P.events.length := ⟨k, hk⟩
  let C : TradingCell M ref prices := cell i
  obtain ⟨j, selected⟩ := C.child_at kept ((congrFun he a.item).trans inside)
  change 0 < (E.partition P).probabilities.mean (fun t => (p t).weights.mean (fun u => childDensity (cell t) u a.item))
  apply (E.partition P).probabilities.mean_pos_of (fun t => (p t).weights.le_mean fun u => childNN (cell t) u a.item) i
  · apply (p i).weights.mean_pos_of (fun u => childNN C u a.item) j _ ((p i).positive j)
    exact (Order.Field.inv_pos_direct (Q.positive _ (C.child_member j))).trans_eq
      (D.conditioningDensity_eq_inverse_of_selected _ _ _ selected).symm
  · exact ((E.partition P).positive _ (List.getElem_mem i.isLt)).trans_eq ((E.partition P).probabilities_weight i).symm

private theorem integrate (f : α → Rational) :
    D.expectation (fun x => density p E x * f x) =
      mixture p E (fun i j => D.conditionalMean ((cell i).child j) f) := by
  unfold density mixture
  refine (D.expectation_mean_mul _ _ _).trans ((E.partition P).probabilities.mean_congr fun i => ?_)
  refine (D.expectation_mean_mul _ _ _).trans ((p i).weights.mean_congr fun j => ?_)
  let C : TradingCell M ref prices := cell i
  exact (D.conditioned_expectation (C.child j) (Q.positive _ (C.child_member j)) f).symm.trans
    (D.conditioned_expectation_eq_conditionalMean _ _ f)

private theorem normalizes : D.expectation (density p E) = 1 := by
  calc
    _ = D.expectation (fun x => density p E x * 1) :=
      D.expectation_congr _ _ fun x => (Field.mul_one_direct _).symm
    _ = _ := (integrate p E (fun _ => 1)).trans
      (((E.partition P).probabilities.mean_congr fun i => ((p i).weights.mean_congr fun j =>
        D.conditionalMean_constant _ (Q.positive _ ((cell i).child_member j)) 1).trans
        ((p i).weights.mean_const 1)).trans ((E.partition P).probabilities.mean_const 1))

/-- Extend an earlier pricing law by the risk-neutral child probabilities, retaining positive mass on its support. -/
def extendLaw : D.EquivalentDensity :=
  .ofNormalized D (density p E) (densityNN p E) (fun a mem _ => densityPos p E a mem) (normalizes p E)

private theorem expectation (f : α → Rational) : (extendLaw p E).law.expectation f =
    (E.partition P).probabilities.mean (fun i => (p i).weights.mean fun j =>
      D.conditionalMean ((cell i).child j) f) :=
  ((extendLaw p E).expectation f).trans (integrate p E f)

private theorem mean_on_children (f : α → Rational)
    (v : (i : Fin P.events.length) → Fin (cell i).children.length → Rational)
    (agree : ∀ i j a, a ∈ D.atoms → (cell i).child j a.item = true → f a.item = v i j) :
    (extendLaw p E).law.expectation f = mixture p E v :=
  (expectation p E f).trans ((E.partition P).probabilities.mean_congr fun i =>
    (p i).weights.mean_congr fun j => D.conditionalMean_of_constant_on _ (Q.positive _ ((cell i).child_member j))
      f (v i j) (agree i j))

/-- Reassigning child masses preserves the expectation of every observable known at the preceding date. -/
theorem preserves {h : α → Rational} (H : P.CellwiseObservable h) :
    (extendLaw p E).law.expectation h = E.law.expectation h := by
  calc
    _ = mixture p E (fun i _ => H.cellValue (cell i).event) :=
      mean_on_children p E h _ fun i j a mem inside => H.agrees _ (cell i).member a mem
        ((cell i).parent_at j mem inside)
    _ = _ := ((E.partition P).probabilities.mean_congr fun i => (p i).weights.mean_const _).trans
      ((E.partition P).mean_cellValues (E.cellwise H))

/-- The updated law prices the next asset correctly against every holding known at the preceding date. -/
theorem prices_asset {h : α → Rational} (H : P.CellwiseObservable h) (a : Fin d) :
    (extendLaw p E).law.expectation (fun x => h x * Q.readCells (prices a) x) =
      E.law.expectation (fun x => h x * M.price a x) := by
  calc
    _ = mixture p E (fun i j => H.cellValue (cell i).event * prices a ((cell i).child j)) := by
      apply mean_on_children
      intro i j w mem inside
      rw [H.agrees _ (cell i).member w mem ((cell i).parent_at j mem inside),
        Q.readCells_selected _ mem ((cell i).child_member j) inside]
    _ = (E.partition P).probabilities.mean (fun i => H.cellValue (cell i).event * M.quotes a (cell i).event) := by
      apply (E.partition P).probabilities.mean_congr
      intro i
      exact ((p i).weights.mean_scale _ _).trans (congrArg (H.cellValue (cell i).event * ·) ((p i).fair a))
    _ = _ := (E.partition P).mean_cellValues (E.cellwise (H.mul (M.adapted a)))

end ConditionalPrices

end Purelib.Measure.Filtration.NoArbitrage

end
