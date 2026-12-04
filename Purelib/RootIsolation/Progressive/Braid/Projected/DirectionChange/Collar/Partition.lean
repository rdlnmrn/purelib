module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Collar
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Sample

/-! # Ordered blocks of all original affine projection windows

The same exact quiet-cut list bounds consecutive interpolation blocks.
Each original signed occurrence belongs to one block, even when its
window coincides with other occurrences in that block.
-/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

open Purelib.Data.Fin.Product
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)

variable {count : Nat} {boxes : Fin count → Box} {first last : Rational}

/-- Read consecutive intervals of an original quiet-cut sublist. -/
private def Events.blocksFrom (events : Events boxes first last) : (cuts : List Rational) →
    (∀ cut ∈ cuts, cut ∈ events.quietCuts) → cuts.Pairwise (· < ·) → List (Block events)
  | start :: stop :: tail, members, ordered =>
    let gap := (List.pairwise_cons.mp ordered).1 stop (List.Mem.head tail)
    ⟨⟨start, stop, gap.le⟩, ⟨members start (List.Mem.head _), members stop (List.Mem.tail _ (List.Mem.head _))⟩,
      gap⟩ :: events.blocksFrom (stop :: tail) (fun cut member => members cut (List.Mem.tail _ member))
        (List.pairwise_cons.mp ordered).2
  | _, _, _ => []

/-- Prepare the sorted interpolation blocks from every consecutive pair of computed quiet cuts. -/
public def Events.blocks (events : Events boxes first last) : List (Block events) :=
  events.blocksFrom events.quietCuts (fun _ member => member) events.quietCuts_ordered

/-- No block obtained from this sublist starts before its first cut. -/
private theorem Events.blocksFrom_lower (events : Events boxes first last) :
    (head : Rational) → (tail : List Rational) →
    (members : ∀ cut ∈ head :: tail, cut ∈ events.quietCuts) →
    (ordered : (head :: tail).Pairwise (· < ·)) →
    ∀ {block}, block ∈ events.blocksFrom (head :: tail) members ordered →
      head ≤ block.interval.lower
  | _, [], _, _, _, member => by cases member
  | head, next :: tail, members, ordered, block, member => by
    have first := (List.pairwise_cons.mp ordered).1 next (List.Mem.head _)
    cases member with
    | head => exact le_rfl
    | tail _ later =>
        exact first.le.trans (events.blocksFrom_lower next tail _ _ later)

/-- The original cut order places each earlier block entirely before each later block. -/
private theorem Events.blocksFrom_ordered (events : Events boxes first last) :
    (cuts : List Rational) → (members : ∀ cut ∈ cuts, cut ∈ events.quietCuts) →
    (ordered : cuts.Pairwise (· < ·)) →
    (events.blocksFrom cuts members ordered).Pairwise
      (fun earlier later => earlier.interval.upper ≤ later.interval.lower)
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.Pairwise.nil
  | _ :: next :: tail, members, ordered => by
    apply List.Pairwise.cons _ (events.blocksFrom_ordered (next :: tail) _ _)
    intro _ later
    exact events.blocksFrom_lower next tail _ _ later

/-- Distinct reported blocks are listed in interpolation order, with shared endpoints allowed. -/
public theorem Events.blocks_ordered (events : Events boxes first last) :
    events.blocks.Pairwise (fun earlier later => earlier.interval.upper ≤ later.interval.lower) :=
  events.blocksFrom_ordered _ _ _

/-- A parameter strictly between the initial cut and a later cut belongs to an intervening block. -/
private theorem Events.blocksFrom_cover (events : Events boxes first last) (parameter : Rational) :
    (head : Rational) → (tail : List Rational) →
    (members : ∀ cut ∈ head :: tail, cut ∈ events.quietCuts) →
    (ordered : (head :: tail).Pairwise (· < ·)) →
    head < parameter → (∀ cut ∈ head :: tail, parameter ≠ cut) →
    ∀ {upper}, upper ∈ head :: tail → parameter < upper →
      ∃ block, block ∈ events.blocksFrom (head :: tail) members ordered ∧ block.interval.Contains parameter
  | head, [], _, _, lower, _, _, upperMem, upper => by
    rw [Membership.mem_singleton.mp upperMem] at upper
    exact (lower.2 upper.le).elim
  | head, next :: tail, members, ordered, lower, away, upper, upperMem, bounded => by
    by_cases before : parameter < next
    · exact ⟨_, List.Mem.head _, lower.le, before.le⟩
    · have after : next < parameter :=
        ⟨Arithmetic.le_of_not_gt_direct before,
          fun reverse => away next (List.Mem.tail _ (List.Mem.head _)) (Basic.le_antisymm _ _ reverse
            (Arithmetic.le_of_not_gt_direct before))⟩
      have laterMem : upper ∈ next :: tail := by
        rcases Membership.mem_cons.mp upperMem with same | later
        · rw [same] at bounded
          exact (lower.2 bounded.le).elim
        · exact later
      obtain ⟨block, present, inside⟩ :=
        events.blocksFrom_cover parameter next tail _ _ after (fun cut member => away cut (List.Mem.tail _ member))
          laterMem bounded
      exact ⟨block, List.Mem.tail _ present, inside⟩

/-- A view equal to the full cut list gives the same original blocks. -/
private theorem Events.blocksFrom_eq (events : Events boxes first last) {cuts : List Rational}
    (same : cuts = events.quietCuts) (members : ∀ cut ∈ cuts, cut ∈ events.quietCuts)
    (ordered : cuts.Pairwise (· < ·)) :
    events.blocksFrom cuts members ordered = events.blocks := by
  subst cuts
  rfl

/-- Every original crossing occurrence keeps its full window in one of the sorted blocks. -/
public theorem Events.blocks_crossing (events : Events boxes first last) {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) :
    ∃ block, block ∈ events.blocks ∧ pair ∈ block.indices := by
  have inside := crossing.contains_tie (boxes (Code.left pair)).contains_anchor
    (boxes (Code.right pair)).contains_anchor crossing.anchor_tie
  have after : 0 < crossing.anchorTime := crossing.window_inside.1.trans_le inside.1
  have before : crossing.anchorTime < 1 := inside.2.trans_lt crossing.window_inside.2
  obtain ⟨interior, cuts⟩ := events.quietCuts_eq
  have contained (value : Rational) (member : value ∈ (0 : Rational) :: (interior ++ [1])) :
      value ∈ events.quietCuts := cuts ▸ member
  have ordered : ((0 : Rational) :: (interior ++ [1])).Pairwise (· < ·) := cuts ▸ events.quietCuts_ordered
  have apart (cut : Rational) (member : cut ∈ (0 : Rational) :: (interior ++ [1])) :
      crossing.anchorTime ≠ cut := by
    intro same
    have checked := (events.quietCut_spec (contained cut member)).2 pair
    rw [found, ← same] at checked
    rcases checked with earlier | later
    · exact earlier.2 inside.2
    · exact later.2 inside.1
  have final : (1 : Rational) ∈ (0 : Rational) :: (interior ++ [1]) :=
    List.Mem.tail _ (Membership.mem_append.mpr (Or.inr (List.Mem.head [])))
  obtain ⟨block, blockMem, pointInside⟩ :=
    events.blocksFrom_cover crossing.anchorTime 0 (interior ++ [1]) contained ordered after apart final before
  have original : block ∈ events.blocks :=
    (events.blocksFrom_eq cuts.symm contained ordered) ▸ blockMem
  rcases block.window_side found with earlier | bounded | later
  · exact (earlier.2 (pointInside.1.trans inside.2)).elim
  · exact ⟨block, original, (block.mem_indices found).mpr bounded⟩
  · exact (later.2 (inside.1.trans pointInside.2)).elim

/-- A crossing shared by two sequential blocks would have incompatible window bounds. -/
private theorem Block.cannot_share {events : Events boxes first last} {earlier later : Block events}
    (ordered : earlier.interval.upper ≤ later.interval.lower) {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) (earlierMem : pair ∈ earlier.indices)
    (laterMem : pair ∈ later.indices) : False :=
  ((earlier.mem_indices found).mp earlierMem).2.2
    (ordered.trans (((later.mem_indices found).mp laterMem).1.le.trans crossing.window.valid))

/-- Within any ordered sublist of blocks, a retained crossing picks one common block. -/
private theorem Block.eq_of_ordered_mem {events : Events boxes first last}
    {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) {a b : Block events}
    (atA : pair ∈ a.indices) (atB : pair ∈ b.indices) {blocks : List (Block events)}
    (ordered : blocks.Pairwise (fun earlier later => earlier.interval.upper ≤ later.interval.lower))
    (memA : a ∈ blocks) (memB : b ∈ blocks) : a = b := by
  induction blocks with
  | nil => cases memA
  | cons head tail recurse =>
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp ordered
    rcases Membership.mem_cons.mp memA with first | next
    · rcases Membership.mem_cons.mp memB with second | later
      · exact first.trans second.symm
      · exact (Block.cannot_share (first ▸ before b later) found atA atB).elim
    · rcases Membership.mem_cons.mp memB with first | later
      · exact (Block.cannot_share (first ▸ before a next) found atB atA).elim
      · exact recurse rest next later

/-- The original indexed crossing occurs in a unique sorted block. -/
public theorem Events.blocks_crossing_unique (events : Events boxes first last) {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) {a b : Block events}
    (aBlock : a ∈ events.blocks) (bBlock : b ∈ events.blocks) (aPair : pair ∈ a.indices) (bPair : pair ∈ b.indices) :
    a = b :=
  Block.eq_of_ordered_mem found aPair bPair events.blocks_ordered aBlock bBlock

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
