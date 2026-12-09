module

public import Purelib.Measure.Filtration.Martingale.Predictable
public import Purelib.Measure.Filtration.Density
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Measure.Distribution.Partition.ConditionalExpectation
import Purelib.Measure.Distribution.Partition.Refinement.Cellwise
import Purelib.Measure.Distribution.Partition.Characterization
import Purelib.Measure.Distribution.Indexed
import Purelib.Measure.Distribution.Stability
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-! Discounted cell prices, predictable strategies, pricing identities, and zero expected gains. -/

public section

namespace Purelib.Measure.Filtration.NoArbitrage

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin

variable {α : Type} {D : Distribution α} {d : Nat}

/-- Discounted prices of the displayed risky assets evaluated at the retained cells of a trading stage. -/
abbrev CellPrices (α : Type) (d : Nat) := Fin d → (α → Bool) → Rational

set_option genInjectivity false in
/-- A discounted market records one price table at each partition of the original finite filtration. -/
inductive FiniteMarket (D : Distribution α) (d : Nat) : {P : PositiveEventPartition D} → Filtration D P → Type
  /-- Initial prices at the coarsest partition. -/
  | base (P : PositiveEventPartition D) (prices : CellPrices α d) : FiniteMarket D d (.base P)
  /-- One more trading date with prices on the exact retained finer partition. -/
  | extend {P : PositiveEventPartition D} {F : Filtration D P} (past : FiniteMarket D d F)
      (Q : PositiveEventPartition D) (refinement : PositivePartitionRefinement Q P) (prices : CellPrices α d) :
      FiniteMarket D d (.extend F Q refinement)

namespace FiniteMarket

variable {P : PositiveEventPartition D} {F : Filtration D P}

/-- The quoted cell values at the last date. -/
@[expose] def quotes : FiniteMarket D d F → CellPrices α d
  | .base _ prices | .extend _ _ _ prices => prices

/-- The observable asset price at the last date, using the original partition's finite indicator sum. -/
@[expose] def price (M : FiniteMarket D d F) (a : Fin d) := P.readCells (M.quotes a)

/-- At each original cell a price is exactly the quoted value. -/
@[expose] def adapted (M : FiniteMarket D d F) (a : Fin d) : P.CellwiseObservable (M.price a) :=
  ⟨M.quotes a, fun _ cell _ member selected => P.readCells_selected _ member cell selected⟩

/-- Holdings are predictable stakes on the previous partition, one per asset and trading step. -/
@[expose] def TradingStrategy : {P : PositiveEventPartition D} → {F : Filtration D P} → FiniteMarket D d F → Type
  | _, _, .base .. => Unit
  | _, _, .extend (P := coarse) past _ _ _ => past.TradingStrategy × (Fin d → coarse.PredictableStake)

/-- Total discounted strategy gain is the finite sum of past holdings times successive price increments. -/
@[expose] def terminalGain : {P : PositiveEventPartition D} → {F : Filtration D P} →
    (M : FiniteMarket D d F) → M.TradingStrategy → α → Rational
  | _, _, .base .., _, _ => 0
  | _, _, .extend past fine _ prices, strategy, x =>
    past.terminalGain strategy.1 x + sumFin (fun a => (strategy.2 a).value x *
      (fine.readCells (prices a) x - past.price a x))

/-- Take the zero predictable stake in every asset at every trading date. -/
def zeroStrategy : {P : PositiveEventPartition D} → {F : Filtration D P} →
    (M : FiniteMarket D d F) → M.TradingStrategy
  | _, _, .base .. => ()
  | _, _, .extend (P := coarse) past _ _ _ => (past.zeroStrategy, fun _ => .constant coarse 0)

/-- Holding nothing throughout has zero gain at every payload. -/
theorem zero_gain (M : FiniteMarket D d F) (x : α) : M.terminalGain M.zeroStrategy x = 0 := by
  induction M with
  | base => rfl
  | extend past fine ref prices ih =>
    change past.terminalGain past.zeroStrategy x +
      sumFin (fun a => 0 * (fine.readCells (prices a) x - past.price a x)) = 0
    rw [ih, (sumFin_congr fun a => Purelib.Data.Rat.Fraction.Field.zero_mul_direct _).trans sumFin_zero, zero_add]

set_option genInjectivity false in
/-- An executable predictable strategy has no negative gain on positive-mass occurrences and a strict gain on one. -/
structure Arbitrage (M : FiniteMarket D d F) where
  /-- The actual holdings at every date. -/ strategy : M.TradingStrategy
  /-- All originally possible outcomes have nonnegative terminal gain. -/
  nonnegative : ∀ atom ∈ D.atoms, 0 < atom.weight → 0 ≤ M.terminalGain strategy atom.item
  /-- An original occurrence witnessing a profit. -/ witness : Weighted α
  /-- The occurrence belongs to the original distribution. -/ retained : witness ∈ D.atoms
  /-- The profitable outcome has positive mass. -/ possible : 0 < witness.weight
  /-- The terminal gain at this same occurrence is positive. -/ profitable : 0 < M.terminalGain strategy witness.item

/-- Every adjacent date prices each asset against every holding known at the earlier date. -/
@[expose] def Priced (E : D.EquivalentDensity) : {P : PositiveEventPartition D} → {F : Filtration D P} →
    FiniteMarket D d F → Prop
  | _, _, .base .. => True
  | _, _, .extend (P := P) past Q _ prices => Priced E past ∧
      ∀ (a : Fin d) {h : α → Rational}, P.CellwiseObservable h →
        E.law.expectation (fun x => h x * Q.readCells (prices a) x) =
          E.law.expectation (fun x => h x * past.price a x)

/-- Agreement on observables of the last partition preserves all earlier pricing identities. -/
theorem transfer {E G : D.EquivalentDensity} (M : FiniteMarket D d F) (priced : M.Priced E)
    (same : ∀ {h : α → Rational}, P.CellwiseObservable h → G.law.expectation h = E.law.expectation h) :
    M.Priced G := by
  induction M with
  | base => trivial
  | extend past fine ref prices ih =>
    refine ⟨ih priced.1 (fun H => same (ref.liftCellwiseObservable H)), ?_⟩
    intro a h H
    have represented := (past.extend fine ref prices).adapted a
    exact (same ((ref.liftCellwiseObservable H).mul represented)).trans
      ((priced.2 a H).trans (same (ref.liftCellwiseObservable (H.mul (past.adapted a)))).symm)

/-- Realize the market's exact sequence of asset prices as martingales on the transported filtration. -/
def martingale (E : D.EquivalentDensity) : {P : PositiveEventPartition D} → {F : Filtration D P} →
    (M : FiniteMarket D d F) → M.Priced E → (a : Fin d) → Filtration.Martingale E.law (E.filtration F) (M.price a)
  | _, _, .base P prices, _, a => .base (E.partition P) (P.readCells (prices a))
  | _, _, .extend (P := P) past Q ref prices, priced, a => by
    refine .extend (martingale E past priced.1 a) (E.partition Q) (E.refinement ref) (Q.readCells (prices a)) ?_
    intro x
    apply congrArg List.sum
    apply Data.List.Map.map_congr_left
    intro e mem
    apply congrArg (Distribution.indicator e x * ·)
    have integral := priced.2 a (P.indicatorOfMember e mem)
    have mean : E.law.conditionalMean e (Q.readCells (prices a)) = E.law.conditionalMean e (past.price a) :=
      congrArg (· / E.law.probability e) integral
    exact mean.trans ((E.partition P).conditionalMean_cellwise _ (E.cellwise (past.adapted a)) e mem)

/-- Every original predictable self-financing strategy has zero total expected gain under a pricing law. -/
theorem expectation_gain (E : D.EquivalentDensity) (M : FiniteMarket D d F) (priced : M.Priced E)
    (strategy : M.TradingStrategy) : E.law.expectation (M.terminalGain strategy) = 0 := by
  induction M with
  | base => exact E.law.expectation_constant 0
  | extend past fine ref prices ih =>
    change E.law.expectation (fun x => past.terminalGain strategy.1 x + sumFin _) = 0
    rw [E.law.expectation_add, ih priced.1 strategy.1, Purelib.Data.Rat.Fraction.zero_add]
    refine (E.law.expectation_sumFin _).trans ((sumFin_congr fun a => ?_).trans sumFin_zero)
    let s := strategy.2 a
    calc
      _ = E.law.expectation (fun x => s.value x * fine.readCells (prices a) x - s.value x * past.price a x) :=
        E.law.expectation_congr _ _ fun x => by ring1
      _ = _ := (E.law.expectation_sub _ _).trans (by rw [priced.2 a s.cellwise, sub_self])

end FiniteMarket

end Purelib.Measure.Filtration.NoArbitrage

end
