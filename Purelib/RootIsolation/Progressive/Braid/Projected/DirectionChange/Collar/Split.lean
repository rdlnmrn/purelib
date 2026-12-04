module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Collar.Order
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.Search

/-! # Split an original crossing collar at a paid quiet cut -/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Block

open Purelib.Data.Fin.Product
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation (Before interpolate)

variable {count : Nat} {boxes : Fin count → Box} {first last : Rational} {events : Events boxes first last}

set_option genInjectivity false in
/-- A split retains an interior cut from the original collar's own event table. -/
public structure Split (block : Block events) where
  /-- The actual shared rational endpoint of the two new collars. -/
  cut : Rational
  /-- The original event table verifies this exact cut. -/
  quiet : cut ∈ events.quietCuts
  /-- The cut is strictly inside the parent collar. -/
  interior : block.interval.lower < cut ∧ cut < block.interval.upper

/-- The left collar retains the original lower endpoint and ends at the paid cut. -/
@[expose] public def Split.left {block : Block events} (split : block.Split) : Block events :=
  ⟨⟨block.interval.lower, split.cut, split.interior.1.le⟩, ⟨block.cuts.1, split.quiet⟩, split.interior.1⟩

/-- The right collar starts at the same paid cut and retains the original upper endpoint. -/
@[expose] public def Split.right {block : Block events} (split : block.Split) : Block events :=
  ⟨⟨split.cut, block.interval.upper, split.interior.2.le⟩, ⟨split.quiet, block.cuts.2⟩, split.interior.2⟩

/-- The middle collar uses two verified cuts of the same original frame. -/
@[expose] public def Split.between {block : Block events} (left right : block.Split)
    (ordered : left.cut < right.cut) : Block events :=
  ⟨⟨left.cut, right.cut, ordered.le⟩, ⟨left.quiet, right.quiet⟩, ordered⟩

/-- A crossing belongs to the middle collar exactly when it is active on both facing sides. -/
public theorem Split.mem_between {block : Block events} (left right : block.Split)
    (ordered : left.cut < right.cut) {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) :
    pair ∈ (left.between right ordered).indices ↔ pair ∈ left.right.indices ∧ pair ∈ right.left.indices := by
  constructor
  · intro inside
    have window := ((left.between right ordered).mem_indices found).mp inside
    exact ⟨(left.right.mem_indices found).mpr ⟨window.1, window.2.trans right.interior.2⟩,
      (right.left.mem_indices found).mpr ⟨left.interior.1.trans window.1, window.2⟩⟩
  · intro both
    exact ((left.between right ordered).mem_indices found).mpr
      ⟨((left.right.mem_indices found).mp both.1).1, ((right.left.mem_indices found).mp both.2).2⟩

/-- A literal crossing cannot occur on both sides of the same quiet split. -/
public theorem Split.disjoint {block : Block events} (split : block.Split) {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) (left : pair ∈ split.left.indices)
    (right : pair ∈ split.right.indices) : False :=
  let before := ((split.left.mem_indices found).mp left).2
  let after := ((split.right.mem_indices found).mp right).1
  after.2 (crossing.window.valid.trans before.le)

/-- A shared original crossing strictly orders two paid cuts.

The first cut is before the shared window and the second follows it. Both
bounds read back the same indexed crossing from the original event table. -/
public theorem Split.lt_of_common {block : Block events} (before after : block.Split) {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) (firstRight : pair ∈ before.right.indices)
    (lastLeft : pair ∈ after.left.indices) : before.cut < after.cut :=
  ((before.right.mem_indices found).mp firstRight).1.trans_le
    (crossing.window.valid.trans ((after.left.mem_indices found).mp lastLeft).2.le)

/-- The shared cut strictly orders every distinct pair of the unchanged original owner frame. -/
public theorem Split.order {block : Block events} (split : block.Split) (orders : Orders boxes first last)
    (a b : Fin count) (different : a ≠ b) :
    Before (interpolate first last split.cut) (boxes a) (boxes b) ∨
      Before (interpolate first last split.cut) (boxes b) (boxes a) :=
  events.orderAt orders split.quiet a b different

/-- An original crossing sample before the cut belongs to the left collar with its original index. -/
public theorem Split.mem_left {block : Block events} (split : block.Split)
    {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) (active : pair ∈ block.indices)
    {sample : Rational} (contained : crossing.window.Contains sample) (before : sample < split.cut) :
    pair ∈ split.left.indices := by
  have away := (events.quietCut_spec split.quiet).2 pair
  rw [found] at away
  rcases away with past | future
  · exact (split.left.mem_indices found).mpr ⟨((block.mem_indices found).mp active).1, past⟩
  · exact (before.2 (future.le.trans contained.1)).elim

/-- An original crossing sample after the cut belongs to the right collar with its original index. -/
public theorem Split.mem_right {block : Block events} (split : block.Split)
    {pair : Fin (count * count)}
    {crossing : Crossing first last (boxes (Code.left pair)) (boxes (Code.right pair))}
    (found : events.get pair = .crossing crossing) (active : pair ∈ block.indices)
    {sample : Rational} (contained : crossing.window.Contains sample) (after : split.cut < sample) :
    pair ∈ split.right.indices := by
  have away := (events.quietCut_spec split.quiet).2 pair
  rw [found] at away
  rcases away with past | future
  · exact (after.2 (contained.2.trans past.le)).elim
  · exact (split.right.mem_indices found).mpr ⟨future, ((block.mem_indices found).mp active).2⟩

set_option genInjectivity false in
/-- Search the original finite quiet cuts within a specified open gap of a collar. -/
public inductive CutSearch (block : Block events) (lower upper : Rational) where
  /-- The displayed original split also lies strictly inside the specified gap. -/
  | paid (split : block.Split) (bounds : lower < split.cut ∧ split.cut < upper)
  /-- Every cut of the original table fails the specified interior and gap tests. -/
  | unresolved (excluded : ∀ cut ∈ events.quietCuts, block.interval.lower < cut → cut < block.interval.upper →
      ¬ (lower < cut ∧ cut < upper))

/-- Find a quiet original split between the two named rational bounds.

The finite search uses the parent event table's own cut list. An unresolved
result describes those exact candidates and their tests. -/
public def locate (block : Block events) (lower upper : Rational) : block.CutSearch lower upper := by
  let candidates := events.quietCuts
  let accepts := fun cut =>
    decide ((block.interval.lower < cut ∧ cut < block.interval.upper) ∧ (lower < cut ∧ cut < upper))
  match result : candidates.find? accepts with
  | some cut =>
    have accepted : accepts cut = true := Search.find?_eq_some_accepts_certificate result
    have bounds : (block.interval.lower < cut ∧ cut < block.interval.upper) ∧ (lower < cut ∧ cut < upper) :=
      of_decide_eq_true accepted
    exact .paid ⟨cut, Search.find?_eq_some_mem_certificate result, bounds.1⟩ bounds.2
  | none =>
    apply CutSearch.unresolved
    intro cut listed first last inside
    have rejected := Search.find?_eq_none.mp result cut listed
    have accepted : accepts cut = true := decide_eq_true ⟨⟨first, last⟩, inside⟩
    rw [accepted] at rejected
    exact Bool.noConfusion rejected

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Block
