module

public import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Data.List.Membership
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Ordered ordinary faces and branch holes of a clear-line grid

The partition retains the complete original cell spine. Its regular and
hole payloads can carry different analytic certificates while keeping their
original owners. Readback preserves order and multiplicity, and every
original cell belongs to one retained side of the partition.
-/

public section

namespace Purelib.Polynomial.Geometry.Grid.Punctures

open Purelib.Data.List
open Purelib.Polynomial

variable {Cell Regular Hole : Type}
  {regularCell : Regular → Cell} {holeCell : Hole → Cell}

set_option genInjectivity false in
/-- An ordered ordinary-or-hole partition indexed by the exact original grid-cell list.

Each retained payload projects to its original complete cell. The indexed
spine preserves those cells, their line-clearance data and every original
occurrence without replacement owners or equality-based deduplication.
-/
inductive Split (regularCell : Regular → Cell)
    (holeCell : Hole → Cell) : List (Cell) → Type where
  /-- The empty cell list has an empty partition. -/
  | nil : Split regularCell holeCell []
  /-- Retain one ordinary-face payload before its same original cell tail. -/
  | regular {cells : List (Cell)}
      (face : Regular) (tail : Split regularCell holeCell cells) :
      Split regularCell holeCell (regularCell face :: cells)
  /-- Retain one branch-hole payload before its same original cell tail. -/
  | hole {cells : List (Cell)}
      (face : Hole) (tail : Split regularCell holeCell cells) :
      Split regularCell holeCell (holeCell face :: cells)

constructive_injectivity Split

namespace Split

/-- Read the retained ordinary faces in their original cell order. -/
@[expose] def regulars : {cells : List (Cell)} →
    Split regularCell holeCell cells → List Regular
  | _, .nil => []
  | _, .regular face tail => face :: tail.regulars
  | _, .hole _ tail => tail.regulars

/-- Read the retained branch holes in their original cell order. -/
@[expose] def holes : {cells : List (Cell)} →
    Split regularCell holeCell cells → List Hole
  | _, .nil => []
  | _, .regular _ tail => tail.holes
  | _, .hole face tail => face :: tail.holes

/-- The ordinary-face and hole counts account for every original cell occurrence. -/
theorem length_eq : ∀ {cells : List (Cell)}
    (split : Split regularCell holeCell cells), split.regulars.length + split.holes.length = cells.length
  | _, .nil => rfl
  | _, .regular _ tail => by
      change (tail.regulars.length + 1) + tail.holes.length = _ + 1
      have count := tail.length_eq
      omega0
  | _, .hole _ tail => by
      change tail.regulars.length + (tail.holes.length + 1) = _ + 1
      have count := tail.length_eq
      omega0

/-- Every retained ordinary face projects to a cell in the exact indexed spine. -/
theorem regular_member : ∀ {cells : List (Cell)}
    (split : Split regularCell holeCell cells) {face : Regular},
    face ∈ split.regulars → regularCell face ∈ cells
  | _, .nil, _, member => (List.not_mem_nil member).elim
  | _, .regular head tail, face, member => by
      rcases Membership.mem_cons.mp member with equal | member
      · exact Membership.mem_cons.mpr (Or.inl (congrArg regularCell equal))
      · exact List.mem_cons_of_mem _ (tail.regular_member member)
  | _, .hole _ tail, _, member => List.mem_cons_of_mem _ (tail.regular_member member)

/-- Every retained branch hole projects to a cell in the exact indexed spine. -/
theorem hole_member : ∀ {cells : List (Cell)}
    (split : Split regularCell holeCell cells) {face : Hole}, face ∈ split.holes → holeCell face ∈ cells
  | _, .nil, _, member => (List.not_mem_nil member).elim
  | _, .regular _ tail, _, member => List.mem_cons_of_mem _ (tail.hole_member member)
  | _, .hole head tail, face, member => by
      rcases Membership.mem_cons.mp member with equal | member
      · exact Membership.mem_cons.mpr (Or.inl (congrArg holeCell equal))
      · exact List.mem_cons_of_mem _ (tail.hole_member member)

/-- Every original cell retains an ordinary-face or branch-hole occurrence in its ordered partition. -/
theorem covers : ∀ {cells : List (Cell)}
    (split : Split regularCell holeCell cells) {cell : Cell}, cell ∈ cells →
    (∃ face ∈ split.regulars, regularCell face = cell) ∨ (∃ hole ∈ split.holes, holeCell hole = cell)
  | _, .nil, _, member => (List.not_mem_nil member).elim
  | _, .regular face tail, cell, member => by
      rcases Membership.mem_cons.mp member with equal | member
      · exact Or.inl ⟨face, List.mem_cons_self, equal.symm⟩
      · rcases tail.covers member with ⟨other, belongs, equal⟩ | found
        · exact Or.inl ⟨other, List.mem_cons_of_mem _ belongs, equal⟩
        · exact Or.inr found
  | _, .hole face tail, cell, member => by
      rcases Membership.mem_cons.mp member with equal | member
      · exact Or.inr ⟨face, List.mem_cons_self, equal.symm⟩
      · rcases tail.covers member with found | ⟨other, belongs, equal⟩
        · exact Or.inl found
        · exact Or.inr ⟨other, List.mem_cons_of_mem _ belongs, equal⟩

/-- Every ordered relation between original cells holds between the retained ordinary-face occurrences. -/
theorem regulars_related (relation : Cell → Cell → Prop) :
    ∀ {cells : List (Cell)} (split : Split regularCell holeCell cells),
    cells.Pairwise relation →
      split.regulars.Pairwise (fun first second => relation (regularCell first) (regularCell second))
  | _, .nil, _ => .nil
  | _, .regular head tail, related =>
      .cons (fun other member => (List.pairwise_cons.mp related).1 (regularCell other) (tail.regular_member member))
        (tail.regulars_related relation (List.pairwise_cons.mp related).2)
  | _, .hole _ tail, related => tail.regulars_related relation (List.pairwise_cons.mp related).2

/-- A symmetric relation on the original ordered cells also relates every regular occurrence to every hole occurrence.

The two retained spines preserve their original interleaving. Structural
recursion uses the original head relation in its stored order and reverses
it only when the hole precedes the regular occurrence.
-/
theorem regular_hole_related (relation : Cell → Cell → Prop)
    (symmetric : ∀ first last, relation first last → relation last first) :
    ∀ {cells : List Cell} (split : Split regularCell holeCell cells), cells.Pairwise relation →
      ∀ regular ∈ split.regulars, ∀ hole ∈ split.holes, relation (regularCell regular) (holeCell hole)
  | _, .nil, _, _, member, _, _ => by cases member
  | _, .regular head tail, related, ordinary, regularMember, removed, holeMember => by
      rcases Membership.mem_cons.mp regularMember with same | regularMember
      · subst ordinary
        exact (List.pairwise_cons.mp related).1 (holeCell removed) (tail.hole_member holeMember)
      · exact tail.regular_hole_related relation symmetric (List.pairwise_cons.mp related).2
          ordinary regularMember removed holeMember
  | _, .hole head tail, related, ordinary, regularMember, removed, holeMember => by
      rcases Membership.mem_cons.mp holeMember with same | holeMember
      · subst removed
        exact symmetric _ _ ((List.pairwise_cons.mp related).1 (regularCell ordinary)
          (tail.regular_member regularMember))
      · exact tail.regular_hole_related relation symmetric (List.pairwise_cons.mp related).2
          ordinary regularMember removed holeMember

/-- Every ordered relation between original cells holds between the retained branch-hole occurrences. -/
theorem holes_related (relation : Cell → Cell → Prop) :
    ∀ {cells : List (Cell)} (split : Split regularCell holeCell cells),
    cells.Pairwise relation → split.holes.Pairwise (fun first second => relation (holeCell first) (holeCell second))
  | _, .nil, _ => .nil
  | _, .regular _ tail, related => tail.holes_related relation (List.pairwise_cons.mp related).2
  | _, .hole head tail, related =>
      .cons (fun other member => (List.pairwise_cons.mp related).1 (holeCell other) (tail.hole_member member))
        (tail.holes_related relation (List.pairwise_cons.mp related).2)

end Split

end Purelib.Polynomial.Geometry.Grid.Punctures
