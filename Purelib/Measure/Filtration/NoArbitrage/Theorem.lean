module

public import Purelib.Measure.Filtration.NoArbitrage.Market
import Purelib.Measure.Filtration.NoArbitrage.SingleStep
import Purelib.Measure.Distribution.Indexed
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.List.Membership

/-! The finite fundamental theorem of asset pricing, with either an original trading strategy or a pricing law. -/

public section

namespace Purelib.Measure.Filtration.NoArbitrage

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin

variable {α : Type} {D : Distribution α} {d : Nat} {P : PositiveEventPartition D} {F : Filtration D P}

set_option genInjectivity false in
/-- A strictly positive change of measure prices the original discounted assets at every date. -/
structure EquivalentMartingaleMeasure (M : FiniteMarket D d F) extends D.EquivalentDensity where
  /-- Pricing holds at every adjacent pair of market dates, against all predictable holdings. -/
  priced : M.Priced toEquivalentDensity

namespace EquivalentMartingaleMeasure

variable {M : FiniteMarket D d F} (E : EquivalentMartingaleMeasure M)

/-- The pricing distribution on the exact original occurrence list with the displayed change of weights. -/
abbrev qDist := E.law

/-- Transport each original partition and each of its displayed refinement lists to the pricing law. -/
abbrev qFiltration := E.toEquivalentDensity.filtration F

/-- The actual market prices form a martingale for each asset on the pricing filtration. -/
def assetMartingale (a : Fin d) : Filtration.Martingale E.qDist E.qFiltration (M.price a) :=
  M.martingale E.toEquivalentDensity E.priced a

/-- Every predictable self-financing strategy has zero expected terminal gain under an equivalent martingale measure. -/
theorem expectation_gain_eq_zero (strategy : M.TradingStrategy) :
    E.qDist.expectation (M.terminalGain strategy) = 0 :=
  M.expectation_gain E.toEquivalentDensity E.priced strategy

end EquivalentMartingaleMeasure

/-- Any observable that is nonnegative on positive-mass atoms and strictly positive on one positive-mass atom has
strictly positive expectation under every equivalent positive density. -/
theorem expectation_pos_of_witness (E : D.EquivalentDensity) (f : α → Rational)
    (nonnegative : ∀ atom ∈ D.atoms, 0 < atom.weight → 0 ≤ f atom.item)
    {witness : Weighted α} (retained : witness ∈ D.atoms) (possible : 0 < witness.weight)
    (positive : 0 < f witness.item) : 0 < E.law.expectation f := by
  rw [E.expectation, D.indexed_expectation]
  let term := fun i : Fin D.atoms.length =>
    D.simplex.weight i * (E.density (D.indexedAtom i).item * f (D.indexedAtom i).item)
  have nn (i : Fin D.atoms.length) : 0 ≤ term i := by
    have mem : D.indexedAtom i ∈ D.atoms := List.getElem_mem i.isLt
    by_cases pos : 0 < (D.indexedAtom i).weight
    · exact Order.Arithmetic.mul_nonneg_direct (D.simplex.nonneg i)
        (Order.Arithmetic.mul_nonneg_direct (E.nonnegative _) (nonnegative _ mem pos))
    · have zero := le_antisymm (le_of_not_gt pos) (D.indexedAtom i).nonnegative
      unfold term
      rewrite [D.simplex_weight, zero, Field.zero_mul_direct]
      exact le_rfl
  obtain ⟨k, hk, eq⟩ := Data.List.Membership.getElem_of_mem retained
  let i : Fin D.atoms.length := ⟨k, hk⟩
  have same : D.indexedAtom i = witness := eq
  have pos : 0 < term i := by
    unfold term
    rw [D.simplex_weight, same]
    exact Order.Arithmetic.mul_pos_direct possible
      (Order.Arithmetic.mul_pos_direct (E.positive _ retained possible) positive)
  exact pos.trans_le (Algebra.FiniteSum.Rational.Order.weight_le_sum term nn i)

namespace FiniteMarket.Arbitrage

variable {M : FiniteMarket D d F} (A : M.Arbitrage) {Q : PositiveEventPartition D}
    (ref : PositivePartitionRefinement Q P) (prices : CellPrices α d)

private theorem extend_gain (x : α) :
    (M.extend Q ref prices).terminalGain (A.strategy, fun _ => .constant P 0) x = M.terminalGain A.strategy x := by
  change M.terminalGain A.strategy x + sumFin (fun a => 0 * (_ - M.price a x)) = _
  rw [(sumFin_congr fun a => Field.zero_mul_direct _).trans sumFin_zero, _root_.add_zero]

/-- Keep the witnessed earlier arbitrage and take zero positions throughout the final trading step. -/
def extendZero : (M.extend Q ref prices).Arbitrage where
  strategy := (A.strategy, fun _ => .constant P 0)
  nonnegative w mem pos := (A.nonnegative w mem pos).trans_eq (A.extend_gain ref prices _).symm
  witness := A.witness
  retained := A.retained
  possible := A.possible
  profitable := A.profitable.trans_eq (A.extend_gain ref prices _).symm

/-- Under any equivalent positive density a witnessed arbitrage has strictly positive expected gain. -/
theorem positive_gain (E : D.EquivalentDensity) : 0 < E.law.expectation (M.terminalGain A.strategy) :=
  expectation_pos_of_witness E (M.terminalGain A.strategy) A.nonnegative A.retained A.possible A.profitable

end FiniteMarket.Arbitrage

/-- Decide the finite fundamental theorem of asset pricing along the original discounted market and filtration. -/
def fundamental_theorem_of_asset_pricing : {P : PositiveEventPartition D} → {F : Filtration D P} →
    (M : FiniteMarket D d F) → Sum M.Arbitrage (EquivalentMartingaleMeasure M)
  | _, _, .base P prices => .inr ⟨.unit D, trivial⟩
  | _, _, .extend past Q ref prices => by
    match priceStep past ref prices with
    | .inr arb => exact .inl arb
    | .inl p =>
      match fundamental_theorem_of_asset_pricing past with
      | .inl arb => exact .inl (arb.extendZero ref prices)
      | .inr earlier =>
        let E := earlier.toEquivalentDensity
        let G := ConditionalPrices.extendLaw p E
        refine .inr ⟨G, past.transfer earlier.priced (fun H => ConditionalPrices.preserves p E H), ?_⟩
        intro a h H
        exact (ConditionalPrices.prices_asset p E H a).trans
          (ConditionalPrices.preserves p E (H.mul (past.adapted a))).symm

/-- A witnessed arbitrage and an equivalent martingale measure for the same market are mutually exclusive. -/
theorem no_arbitrage_and_emm {M : FiniteMarket D d F} (A : M.Arbitrage) (E : EquivalentMartingaleMeasure M) : False :=
  lt_irrefl _ ((A.positive_gain E.toEquivalentDensity).trans_eq (E.expectation_gain_eq_zero A.strategy))

/-- Absence of arbitrage is equivalent to existence of an equivalent martingale measure on the displayed market. -/
theorem ftap_iff (M : FiniteMarket D d F) : Nonempty (EquivalentMartingaleMeasure M) ↔ IsEmpty M.Arbitrage := by
  constructor
  · exact fun ⟨E⟩ => ⟨fun A => no_arbitrage_and_emm A E⟩
  · intro empty
    cases fundamental_theorem_of_asset_pricing M with
    | inl A => exact (empty.false A).elim
    | inr E => exact ⟨E⟩

/-- Existence of an arbitrage strategy is equivalent to absence of any equivalent martingale measure. -/
theorem arbitrage_iff (M : FiniteMarket D d F) : Nonempty M.Arbitrage ↔ IsEmpty (EquivalentMartingaleMeasure M) := by
  constructor
  · exact fun ⟨A⟩ => ⟨fun E => no_arbitrage_and_emm A E⟩
  · intro empty
    cases fundamental_theorem_of_asset_pricing M with
    | inl A => exact ⟨A⟩
    | inr E => exact (empty.false E).elim

end Purelib.Measure.Filtration.NoArbitrage

end
