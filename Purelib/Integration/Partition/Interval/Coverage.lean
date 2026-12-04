module

public import Purelib.Integration.Partition.Interval.Chain
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Bounded time locations in original finite interval chains

A location retains its original data list, interval projection, time and
finite occurrence bound. Executable rational comparison scans that same
list and stops at the first finishing endpoint at or beyond the time. Exact
chain evidence derives actual interval membership without a mapped cache.
-/

public section

namespace Purelib.Integration.Partition.Interval

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

universe u

/-- An actual bounded original occurrence whose projected interval contains the supplied physical time. -/
@[expose] def Location {Alpha : Type u} (entries : List Alpha) (interval : Alpha → Interval) (time : Rational) :
    Type :=
  { index : Fin entries.length //
    (interval (entries[index.val]'index.isLt)).start ≤ time ∧
      time ≤ (interval (entries[index.val]'index.isLt)).finish }

namespace Location

variable {Alpha : Type u} {entries : List Alpha} {interval : Alpha → Interval} {time : Rational}

/-- Adopt an actual original finite occurrence and its genuine time bounds without rebuilding the original entries. -/
@[expose] def ofIndex (index : Fin entries.length)
    (lower : (interval (entries[index.val]'index.isLt)).start ≤ time)
    (upper : time ≤ (interval (entries[index.val]'index.isLt)).finish) : Location entries interval time :=
  ⟨index, lower, upper⟩

/-- Read the retained original bounded occurrence index. -/
@[expose] def index (location : Location entries interval time) : Fin entries.length := location.val

/-- Read that same original entry pointer with its actual original finite bound. -/
@[expose] def entry (location : Location entries interval time) : Alpha :=
  entries[location.index.val]'location.index.isLt

/-- The retained location's original interval begins at or before its actual physical time. -/
theorem lower (location : Location entries interval time) : (interval location.entry).start ≤ time :=
  location.property.1

/-- The retained location's original interval finishes at or after its actual physical time. -/
theorem upper (location : Location entries interval time) : time ≤ (interval location.entry).finish :=
  location.property.2

/-- Retain an actual tail location under its same original head, with the exact successor occurrence bound. -/
@[expose] def succ (head : Alpha) {remaining : List Alpha}
    (location : Location remaining interval time) : Location (head :: remaining) interval time :=
  ofIndex location.index.succ location.lower location.upper

/-- Tail-location adoption increments only the original natural occurrence coordinate. -/
theorem succ_index (head : Alpha) {remaining : List Alpha}
    (location : Location remaining interval time) : (location.succ head).index.val = location.index.val + 1 := rfl

/-- An actual location is earliest when no preceding original bounded occurrence finishes at or beyond its time. -/
@[expose] def Earliest (location : Location entries interval time) : Prop :=
  ∀ (previous : Nat) (bound : previous < entries.length), previous < location.index.val →
    ¬time ≤ (interval (entries[previous]'bound)).finish

/-- Two earliest original containing occurrences have the identical retained bounded coordinate. -/
theorem index_eq_of_earliest {first second : Location entries interval time}
    (firstEarliest : first.Earliest) (secondEarliest : second.Earliest) : first.index = second.index := by
  apply Fin.ext
  by_cases before : first.index.val < second.index.val
  · exact False.elim (secondEarliest first.index.val first.index.isLt before first.upper)
  · by_cases after : second.index.val < first.index.val
    · exact False.elim (firstEarliest second.index.val second.index.isLt after second.upper)
    · omega0

end Location

namespace Chain

/-- Locate an admitted physical time by scanning the same original retained occurrence list.

The executable cross-product rational order selects the first occurrence
whose finish is at or beyond the time, so a shared endpoint belongs to the
earlier occurrence in this supplied order. Only the false branch recurses
on the unchanged original tail. Chain and global time bounds derive the
selected interval's actual membership; they are erased at execution.
-/
def locate {Alpha : Type u} (interval : Alpha → Interval) (time : Rational) :
    (entries : List Alpha) → (start finish : Rational) →
      Chain start finish (entries.map interval) → 0 < entries.length → start ≤ time → time ≤ finish →
        Location entries interval time
  | [], _start, _finish, _chain, nonempty, _lower, _upper => by nomatch nonempty
  | head :: remaining, start, finish, chain, _nonempty, lower, upper =>
      match Basic.instDecidableLE time (interval head).finish with
      | isTrue inside =>
          have first : (interval head).start = start := chain.first_start (Nat.zero_lt_succ _)
          Location.ofIndex ⟨0, Nat.zero_lt_succ _⟩ (first.symm ▸ lower) inside
      | isFalse outside =>
          have tailChain : Chain (interval head).finish finish (remaining.map interval) := chain.tail
          have middleLower : (interval head).finish ≤ time :=
            (Basic.le_total time (interval head).finish).resolve_left outside
          have nonempty : 0 < remaining.length := by
            cases remaining with
            | nil =>
                have endpoint := chain.last_finish 0 (Nat.zero_lt_succ _) rfl
                change (interval head).finish = finish at endpoint
                exact False.elim (outside (endpoint.symm ▸ upper))
            | cons next rest => exact Nat.zero_lt_succ _
          let location := locate interval time remaining (interval head).finish finish tailChain
            nonempty middleLower upper
          location.succ head

/-- The actual head is selected whenever its original finishing coordinate contains the supplied admitted time. -/
theorem locate_head {Alpha : Type u} (interval : Alpha → Interval) (time : Rational)
    (entries : List Alpha) (head : Alpha) (remaining : List Alpha)
    (original : entries = head :: remaining) (start finish : Rational)
    (chain : Chain start finish (entries.map interval))
    (nonempty : 0 < entries.length) (lower : start ≤ time) (upper : time ≤ finish)
    (inside : time ≤ (interval head).finish) :
    (locate interval time entries start finish chain nonempty lower upper).index.val = 0 := by
  cases original
  cases comparison : Basic.instDecidableLE time (interval head).finish with
  | isTrue actual =>
      dsimp only [locate]
      rewrite [comparison]
      rfl
  | isFalse actual => exact False.elim (actual inside)

/-- The actual executable chain scan returns the earliest original containing occurrence.

Every false head comparison is retained in the recursion. The successful
head branch has no preceding occurrence, and the recursive branch preserves
all earlier failed comparisons without rerunning a second selector.
-/
theorem locate_earliest {Alpha : Type u} (interval : Alpha → Interval) (time : Rational)
    (entries : List Alpha) (start finish : Rational)
    (chain : Chain start finish (entries.map interval))
    (nonempty : 0 < entries.length) (lower : start ≤ time) (upper : time ≤ finish) :
    (locate interval time entries start finish chain nonempty lower upper).Earliest := by
  induction entries generalizing start with
  | nil => nomatch nonempty
  | cons head remaining retained =>
      cases comparison : Basic.instDecidableLE time (interval head).finish with
      | isTrue inside =>
          intro previous bounded before
          have original := locate_head interval time (head :: remaining) head remaining rfl
            start finish chain nonempty lower upper inside
          rewrite [original] at before
          nomatch before
      | isFalse outside =>
          have tailChain : Chain (interval head).finish finish (remaining.map interval) := chain.tail
          have middleLower : (interval head).finish ≤ time :=
            (Basic.le_total time (interval head).finish).resolve_left outside
          have tailNonempty : 0 < remaining.length := by
            cases remaining with
            | nil =>
                have endpoint := chain.last_finish 0 (Nat.zero_lt_succ _) rfl
                change (interval head).finish = finish at endpoint
                exact False.elim (outside (endpoint.symm ▸ upper))
            | cons next rest => exact Nat.zero_lt_succ _
          let tailLocation := locate interval time remaining (interval head).finish finish tailChain
            tailNonempty middleLower upper
          have original :
              (locate interval time (head :: remaining) start finish chain nonempty lower upper).index.val =
                tailLocation.index.val + 1 := by
            dsimp only [locate]
            rewrite [comparison]
            rfl
          have tailEarliest := retained (interval head).finish tailChain tailNonempty middleLower
          intro previous bounded before
          cases previous with
          | zero => exact outside
          | succ previous =>
              have tailBefore : previous < tailLocation.index.val := by
                rewrite [original] at before
                omega0
              exact tailEarliest previous (Nat.lt_of_succ_lt_succ bounded) tailBefore

end Chain

end Purelib.Integration.Partition.Interval
