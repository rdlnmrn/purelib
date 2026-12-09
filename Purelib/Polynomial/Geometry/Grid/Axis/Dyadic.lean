module

public import Purelib.Polynomial.Geometry.Grid.ClearGrid
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.AxisCuts
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Dyadic refinement of an original ordered grid axis

Each original interval contributes its lower end and strict midpoint
cuts. The final line contributes its original upper end once.
-/

public section

namespace Purelib.Polynomial.Geometry.Grid.ClearGrid.Interval

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

variable {Line : Type}

/-- Enumerate the refined coordinates of the displayed original axis in order. -/
def dyadicCoordinates (depth : Nat) (key : Line → Rational) : List Line → List Rational
  | [] => []
  | [last] => [key last]
  | first :: next :: rest =>
      (key first :: interiorAxis depth (key first) (key next)) ++ dyadicCoordinates depth key (next :: rest)

/-- The first original line is also the first coordinate of its refined axis. -/
private theorem dyadicCoordinates_head (depth : Nat) (key : Line → Rational) (first : Line) (rest : List Line) :
    key first ∈ dyadicCoordinates depth key (first :: rest) := by
  cases rest with
  | nil => exact List.mem_cons_self
  | cons next rest => exact Membership.mem_append.mpr (.inl List.mem_cons_self)

/-- A nonempty ordered refined axis never goes below its original first line. -/
private theorem dyadicCoordinates_lower (depth : Nat) (key : Line → Rational) (point : Rational) :
    ∀ (rest : List Line) (first : Line) (_ordered : (first :: rest).Pairwise (fun a b => key a < key b)),
      point ∈ dyadicCoordinates depth key (first :: rest) → key first ≤ point
  | [], first, _, member =>
      (Membership.mem_singleton.mp member).symm.le
  | next :: rest, first, ordered, member => by
      have strict := (List.pairwise_cons.mp ordered).1 next List.mem_cons_self
      rcases Membership.mem_append.mp member with present | tail
      · rcases Membership.mem_cons.mp present with same | inside
        · exact same.symm.le
        · exact (interiorAxis_strict depth strict inside).1.le
      · exact strict.le.trans (dyadicCoordinates_lower depth key point rest next
          (List.pairwise_cons.mp ordered).2 tail)

/-- A strictly ordered original axis retains distinct coordinates after exact dyadic refinement. -/
theorem dyadicCoordinates_nodup (depth : Nat) (key : Line → Rational) (entries : List Line)
    (ordered : entries.Pairwise (fun a b => key a < key b)) :
    (dyadicCoordinates depth key entries).Nodup := by
  induction entries with
  | nil => exact .nil
  | cons first rest previous =>
      cases rest with
      | nil => exact Nodup.nodup_singleton _
      | cons next tail =>
          have strict := (List.pairwise_cons.mp ordered).1 next List.mem_cons_self
          have orderedTail := (List.pairwise_cons.mp ordered).2
          refine Nodup.nodup_append ?_ (previous orderedTail) ?_
          · exact .cons (fun other present same => (interiorAxis_strict depth strict present).1.2 same.symm.le)
              (interiorAxis_nodup depth strict)
          · intro left inLeft right inRight same
            have rightBound := dyadicCoordinates_lower depth key right tail next orderedTail inRight
            have leftBound : left < key next := by
              rcases Membership.mem_cons.mp inLeft with atFirst | inside
              · exact atFirst.trans_lt strict
              · exact (interiorAxis_strict depth strict inside).2
            exact leftBound.2 (rightBound.trans_eq same.symm)

/-- A nonempty refined axis has one more point than the original number of dyadic intervals. -/
theorem dyadicCoordinates_length (depth : Nat) (key : Line → Rational) (entries : List Line)
    (ordered : entries.Pairwise (fun a b => key a < key b)) (nonempty : entries ≠ []) :
    (dyadicCoordinates depth key entries).length = (Interval.adjacent entries ordered).length * 2 ^ depth + 1 := by
  induction entries with
  | nil => exact (nonempty rfl).elim
  | cons first rest previous =>
      cases rest with
      | nil =>
          change 1 = 0 * 2 ^ depth + 1
          exact (congrArg (· + 1) (Nat.zero_mul _)).symm
      | cons next tail =>
          let orderedTail := (List.pairwise_cons.mp ordered).2
          have tailLength := previous orderedTail (by intro empty; cases empty)
          change ((key first :: interiorAxis depth (key first) (key next)) ++
            dyadicCoordinates depth key (next :: tail)).length =
            ((Interval.adjacent (next :: tail) orderedTail).length + 1) * 2 ^ depth + 1
          rewrite [Append.length_append, List.length_cons, interiorAxis_length, tailLength, Nat.succ_mul]
          have positive : 0 < 2 ^ depth := Nat.pow_pos (by decide)
          omega0

/-- The refined axis points are precisely the closed dyadic points of an actual original adjacent interval.

At a shared original line either adjacent interval witnesses membership.
The positivity condition ensures that an isolated line cannot be retained
without an original adjacent interval.
-/
theorem mem_dyadicCoordinates_iff (depth : Nat) (key : Line → Rational) (entries : List Line)
    (ordered : entries.Pairwise (fun a b => key a < key b))
    (intervals : 0 < (Interval.adjacent entries ordered).length) (point : Rational) :
    point ∈ dyadicCoordinates depth key entries ↔
      ∃ interval ∈ Interval.adjacent entries ordered,
        point ∈ closedAxis depth (key interval.lower) (key interval.upper) := by
  induction entries with
  | nil => exact (Nat.not_lt_zero 0 intervals).elim
  | cons first rest previous =>
      cases rest with
      | nil => exact (Nat.not_lt_zero 0 intervals).elim
      | cons next tail =>
          let strict := (List.pairwise_cons.mp ordered).1 next List.mem_cons_self
          let orderedTail := (List.pairwise_cons.mp ordered).2
          let initial : Interval key := ⟨first, next, strict⟩
          let restIntervals := Interval.adjacent (next :: tail) orderedTail
          let initialPoints := key first :: interiorAxis depth (key first) (key next)
          let followingPoints := dyadicCoordinates depth key (next :: tail)
          have initialRead := mem_closedAxis_iff depth (key first) (key next) point
          have fromPrefix (member : point ∈ initialPoints) :
              point ∈ closedAxis depth (key initial.lower) (key initial.upper) := by
            rcases Membership.mem_cons.mp member with firstPoint | inside
            · exact initialRead.mpr (.inl firstPoint)
            · exact initialRead.mpr (.inr (.inl inside))
          have fromInitial (member : point ∈ closedAxis depth (key initial.lower) (key initial.upper)) :
              point ∈ initialPoints ++ followingPoints := by
            rcases initialRead.mp member with atFirst | inside | atNext
            · exact Membership.mem_append.mpr (.inl (Membership.mem_cons.mpr (.inl atFirst)))
            · exact Membership.mem_append.mpr (.inl (Membership.mem_cons.mpr (.inr inside)))
            · have nextPoint := dyadicCoordinates_head depth key next tail
              exact Membership.mem_append.mpr (.inr (atNext.symm ▸ nextPoint))
          change point ∈ initialPoints ++ followingPoints ↔ ∃ interval ∈ initial :: restIntervals,
            point ∈ closedAxis depth (key interval.lower) (key interval.upper)
          constructor
          · intro member
            rcases Membership.mem_append.mp member with firstMember | tailMember
            · exact ⟨initial, List.mem_cons_self, fromPrefix firstMember⟩
            · cases tail with
              | nil =>
                  have atNext : point = key next := Membership.mem_singleton.mp tailMember
                  exact ⟨initial, List.mem_cons_self, initialRead.mpr (.inr (.inr atNext))⟩
              | cons final rest =>
                  have positive : 0 < restIntervals.length := Nat.zero_lt_succ _
                  obtain ⟨interval, retained, within⟩ := (previous orderedTail positive).mp tailMember
                  exact ⟨interval, List.mem_cons_of_mem _ retained, within⟩
          · rintro ⟨interval, original, within⟩
            rcases Membership.mem_cons.mp original with same | later
            · exact fromInitial (same ▸ within)
            · cases tail with
              | nil => exact (List.not_mem_nil later).elim
              | cons final rest =>
                  have positive : 0 < restIntervals.length := Nat.zero_lt_succ _
                  exact Membership.mem_append.mpr (.inr ((previous orderedTail positive).mpr
                    ⟨interval, later, within⟩))

end Purelib.Polynomial.Geometry.Grid.ClearGrid.Interval
