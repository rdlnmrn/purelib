module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Polynomial.Geometry.Grid.AxisWalks
public import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Data.List.Membership
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Order.Basic

/-! Exact spans of nonempty sorted coordinate axes. -/

namespace Purelib.Polynomial.Geometry.Grid.CellBoundary.Interval

universe u
variable {Alpha : Type u}

/-- Read the last entry of a list with a supplied first entry.

The first entry is returned when the remaining list is empty. -/
@[expose] public def lastFrom (first : Alpha) : List Alpha → Alpha
  | [] => first
  | next :: rest => lastFrom next rest

end Purelib.Polynomial.Geometry.Grid.CellBoundary.Interval

namespace Purelib.Polynomial.Geometry.Grid.Axis.Full

open Purelib.Data.Rat
open Purelib.Data.List

namespace Interval

universe u
variable {Alpha : Type u} {key : Alpha → Fraction.Rational}

/-- The final payload read from a nonempty axis belongs to that axis. -/
public theorem lastFrom_mem (first : Alpha) (rest : List Alpha) : CellBoundary.Interval.lastFrom first
  rest ∈ first :: rest := by
  induction rest generalizing first with
  | nil => exact List.mem_cons_self
  | cons next rest ih => exact List.mem_cons_of_mem _ (ih next)

/-- The first key bounds every key in a strictly ordered nonempty axis from below.

The selected key is either the retained first payload or a later occurrence. Strict pairwise ordering supplies the
latter bound without changing the selected entry. -/
public theorem first_le_key (first : Alpha) (rest : List Alpha)
    (ordered : (first :: rest).Pairwise (fun left right => key left < key right))
    {coordinate : Fraction.Rational} (member : coordinate ∈ (first :: rest).map key) : key first ≤ coordinate := by
  obtain ⟨entry, member, equal⟩ := Map.mem_map.mp member
  rw [← equal]
  rcases Membership.mem_cons.mp member with same | member
  · rewrite [same]
    exact Fraction.Order.Basic.le_refl _
  · exact ((List.pairwise_cons.mp ordered).1 entry member).le

/-- The last key bounds every key in a strictly ordered nonempty axis from above.

Structural induction follows the retained axis tail to its final payload. Strict pairwise ordering bounds earlier
occurrences by that same final key. -/
public theorem key_le_last (first : Alpha) (rest : List Alpha)
    (ordered : (first :: rest).Pairwise (fun left right => key left < key right))
    {coordinate : Fraction.Rational} (member : coordinate ∈ (first :: rest).map key) : coordinate ≤ key
      (CellBoundary.Interval.lastFrom first rest) := by
  induction rest generalizing first coordinate with
  | nil => exact (Membership.mem_singleton.mp member).le
  | cons next rest ih =>
      rcases Membership.mem_cons.mp member with same | member
      · rw [same]
        exact ((List.pairwise_cons.mp ordered).1 next List.mem_cons_self).le.trans
          (ih next (List.pairwise_cons.mp ordered).2 List.mem_cons_self)
      · exact ih next (List.pairwise_cons.mp ordered).2 member

/-- Construct an increasing walk through every adjacent interval of a nonempty ordered axis.

The supplied inclusion places each original interval in the retained ambient interval list. -/
@[expose] public def fullIn (intervals : List (ClearGrid.Interval key)) (first : Alpha) (rest : List
  Alpha)
    (ordered : (first :: rest).Pairwise (fun left right => key left < key right))
    (included : ∀ interval ∈ ClearGrid.Interval.adjacent (first :: rest) ordered, interval ∈ intervals) :
    AxisWalks.IncreasingWalk intervals (key first) (key (CellBoundary.Interval.lastFrom
      first rest)) :=
  match rest with
  | [] => .nil (key first)
  | next :: tail =>
      .cons ⟨first, next, (List.pairwise_cons.mp ordered).1 next List.mem_cons_self⟩ (included _ List.mem_cons_self)
        (Interval.fullIn intervals next tail (List.pairwise_cons.mp
          ordered).2 (fun interval member =>
          included interval (List.mem_cons_of_mem _ member)))

/-- The complete axis walk retains exactly the original adjacent-interval list. -/
public theorem fullIn_edges (intervals : List (ClearGrid.Interval key)) (first : Alpha) (rest : List
  Alpha)
    (ordered : (first :: rest).Pairwise (fun left right => key left < key right))
    (included : ∀ interval ∈ ClearGrid.Interval.adjacent (first :: rest) ordered, interval ∈ intervals) :
    (fullIn intervals first rest ordered included).edges =
      ClearGrid.Interval.adjacent (first :: rest) ordered := by
  induction rest generalizing first with
  | nil => rfl
  | cons next rest ih => exact congrArg (List.cons _) (ih next _ _)

set_option genInjectivity false in
/-- Cached first/last payloads are read from the actual ordered axis.

The record retains its exact nonempty list decomposition and the two requested endpoint equalities. Complete axis
traversal consumes those original adjacent intervals. -/
public structure Span (entries : List Alpha) (lower upper : Fraction.Rational) where
  /-- The first payload of the original nonempty axis. -/ first : Alpha
  /-- The remaining payloads of the original axis. -/ rest : List Alpha
  /-- The original axis is exactly the retained first payload followed by the retained tail. -/ entries_eq : entries =
    first :: rest
  /-- The first payload's key is the requested lower endpoint. -/ lower_eq : key first = lower
  /-- The final payload's key is the requested upper endpoint. -/ upper_eq : key
    (CellBoundary.Interval.lastFrom first rest) = upper

constructive_injectivity Span

namespace Span

variable {entries : List Alpha} {lower upper : Fraction.Rational}

/-- Identify the first and last payloads of an ordered axis containing both bounds.

All keys lie between those bounds; the constructor retains the original nonempty list decomposition. -/
@[expose] public def ofBounds (entries : List Alpha) (ordered : entries.Pairwise (fun left right => key left < key
  right))
    (inside : ∀ entry ∈ entries, lower ≤ key entry ∧ key entry ≤ upper)
    (lowerMember : lower ∈ entries.map key) (upperMember : upper ∈ entries.map key) :
      Span (key := key) entries lower upper :=
  match entries with
  | [] => (List.not_mem_nil lowerMember).elim
  | first :: rest =>
      ⟨first, rest, rfl,
        le_antisymm (first_le_key first rest ordered lowerMember) (inside first
          List.mem_cons_self).1,
        le_antisymm (inside _ (lastFrom_mem first rest)).2
          (key_le_last first rest ordered upperMember)⟩

/-- Build the complete increasing walk between a span's certified endpoint coordinates. -/
@[expose] public def walk (span : Span (key := key) entries lower upper)
    (ordered : entries.Pairwise (fun left right => key left < key right)) : AxisWalks.IncreasingWalk
      (ClearGrid.Interval.adjacent entries ordered) lower upper := by
  rcases span with ⟨first, rest, rfl, lowerEq, upperEq⟩
  exact ((fullIn _ first rest ordered (fun _ member => member)).castStart
    lowerEq).castFinish upperEq

/-- The span walk consumes exactly the adjacent intervals of its original ordered axis. -/
public theorem walk_edges (span : Span (key := key) entries lower upper)
    (ordered : entries.Pairwise (fun left right => key left < key right)) :
    (span.walk ordered).edges = ClearGrid.Interval.adjacent entries ordered := by
  rcases span with ⟨first, rest, rfl, rfl, rfl⟩
  exact fullIn_edges _ first rest ordered (fun _ member => member)

end Span
end Interval

end Purelib.Polynomial.Geometry.Grid.Axis.Full
