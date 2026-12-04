module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Collar.Exchange
public import Purelib.Geometry.Rational.Box.Rotation.Rank
public import Purelib.Topology.Knot.Braid.Word.Basic
import Purelib.Data.Fin.Product.Code
import Purelib.Tactic.QuotientFreeOmega

/-! # Signed ordinal generator of a singleton collar

Both endpoint ranks count the original projected owner labels. The
single active pair is adjacent in the lower chart, and its original
sign determines the Artin generator on those ordinal positions.
-/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Block.SingletonExchange

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Product
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation (rank rankBijection rankBijection_forward rank_adjacent rank_transport
  interpolate)
open Purelib.Topology.Knot.Braid

variable {count : Nat} {boxes : Fin count → Box} {first last : Rational}
  {events : Events boxes first last} {block : Block events} {pair : Fin (count * count)}

set_option genInjectivity false in
/-- The two actual ordinal chart bijections and one signed generator of the original singleton exchange. -/
public structure Ranked (exchange : block.SingletonExchange pair) where
  /-- The original lower chart's label-to-rank bijection. -/
  lower : Bijection count count
  /-- Its forward map reads the actual lower-chart predecessor counts. -/
  lower_eq : ∀ label, lower.forward label = rank (interpolate first last block.interval.lower) boxes label
  /-- The original upper chart's label-to-rank bijection. -/
  upper : Bijection count count
  /-- Its forward map reads the actual upper-chart predecessor counts. -/
  upper_eq : ∀ label, upper.forward label = rank (interpolate first last block.interval.upper) boxes label
  /-- The actual signed adjacent generator in the lower ordinal chart. -/
  generator : Generator count
  /-- The lower ordinal position is that of the original initially left label. -/
  left_eq : generator.left = lower.forward (Code.left pair)
  /-- The adjacent ordinal position is that of the original initially right label. -/
  right_eq : generator.right = lower.forward (Code.right pair)
  /-- The generator retains the sign of the original pair occurrence. -/
  sign_eq : generator.sign = exchange.crossing.val.sign
  /-- Its exact ordinal action reads the same original label in the upper chart. -/
  action : ∀ label, generator.permutation.forward (lower.forward label) = upper.forward label

/-- An injective finite coordinate map sends a label transposition to the transposition of the two ranks. -/
private theorem map_swap (coordinates : Bijection count count) (left right label : Fin count) :
    coordinates.forward (Transposition.swapIndices left right label) =
      Transposition.swapIndices (coordinates.forward left) (coordinates.forward right) (coordinates.forward label) := by
  by_cases atLeft : label = left
  · subst label
    rw [Transposition.swapIndices_left, Transposition.swapIndices_left]
  · by_cases atRight : label = right
    · subst label
      rw [Transposition.swapIndices_right, Transposition.swapIndices_right]
    · rw [Transposition.swapIndices_of_ne atLeft atRight,
        Transposition.swapIndices_of_ne (fun same => atLeft (coordinates.forward_injective same))
          (fun same => atRight (coordinates.forward_injective same))]

/-- Construct the single signed generator and both ordinal maps from the exact original exchange. -/
public def ranked (exchange : block.SingletonExchange pair) (orders : Orders boxes first last) :
    exchange.Ranked := by
  let left := Code.left pair
  let right := Code.right pair
  let start := interpolate first last block.interval.lower
  let finish := interpolate first last block.interval.upper
  let cutOrders := block.orders orders
  let lower := rankBijection start boxes cutOrders.firstOrder
  let upper := rankBijection finish boxes cutOrders.lastOrder
  have lower_eq (label : Fin count) : lower.forward label = rank start boxes label :=
    rankBijection_forward start boxes cutOrders.firstOrder label
  have upper_eq (label : Fin count) : upper.forward label = rank finish boxes label :=
    rankBijection_forward finish boxes cutOrders.lastOrder label
  have active : pair ∈ block.indices := exchange.only ▸ List.Mem.head []
  have endpoints := block.crossing_endpoints exchange.crossing.property active
  have adjacent : (rank start boxes right).val = (rank start boxes left).val + 1 :=
    rank_adjacent cutOrders.firstOrder endpoints.1 exchange.adjacent
  have bounded : (lower.forward left).val < count - 1 := by
    rw [lower_eq]
    have rightBound := (rank start boxes right).isLt
    omega0
  let generator : Generator count := ⟨⟨(lower.forward left).val, bounded⟩, exchange.crossing.val.sign⟩
  have firstRank : generator.left = lower.forward left := Fin.ext rfl
  have nextRank : generator.right = lower.forward right :=
    Fin.ext ((congrArg (fun rank => rank.val + 1) (lower_eq left)).trans
      (adjacent.symm.trans (congrArg Fin.val (lower_eq right).symm)))
  let swap := Transposition.transposition left right
  have transported (label : Fin count) :
      rank finish boxes (Transposition.swapIndices left right label) = rank start boxes label :=
    rank_transport swap exchange.order label
  refine ⟨lower, lower_eq, upper, upper_eq, generator, firstRank, nextRank, rfl, ?_⟩
  intro label
  have exactUpper : upper.forward label = lower.forward (Transposition.swapIndices left right label) := by
    rw [upper_eq, lower_eq, ← transported (Transposition.swapIndices left right label),
      Transposition.swapIndices_involutive]
  change Transposition.swapIndices generator.left generator.right (lower.forward label) = upper.forward label
  rw [firstRank, nextRank, exactUpper]
  exact (map_swap lower left right label).symm

namespace Ranked

variable {exchange : block.SingletonExchange pair}

/-- The generator index itself is the original lower projected rank of the first owner. -/
public theorem index_eq (ranked : exchange.Ranked) :
    ranked.generator.index.val = (ranked.lower.forward (Code.left pair)).val :=
  congrArg Fin.val ranked.left_eq

/-- The original singleton crossing contributes its one existing signed Artin letter. -/
@[expose] public def word (ranked : exchange.Ranked) : Word count := [ranked.generator]

/-- In ordinal coordinates, the word transports each position through its same original owner label. -/
public theorem word_action (ranked : exchange.Ranked) (ordinal : Fin count) :
    ranked.word.permutation.forward ordinal = ranked.upper.forward (ranked.lower.backward ordinal) := by
  unfold word
  rw [Word.permutation_cons, Word.permutation_nil, Bijection.comp_forward, Bijection.identity_forward]
  have owner := ranked.action (ranked.lower.backward ordinal)
  rw [ranked.lower.forward_backward] at owner
  exact owner

end Ranked

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Block.SingletonExchange
