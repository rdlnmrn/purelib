module

public import Purelib.Data.List.Permutation
public import Purelib.Data.List.Adjacent
import Purelib.Data.List.Membership
import Purelib.Data.List.Append
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Data.List.Adjacent.FirstChange

/-!
# Finite insertion sorting with retained comparisons

Each comparison stores the exact supplied operands, result and branch choice.
Insertion and sorting retain every input occurrence, including equal values,
and certify weak pairwise order from the supplied comparison laws.
-/

public section
namespace Purelib.Data.List.Sort.Insertion

open Purelib.Data.List

universe u v

variable {Alpha : Type u} {Evidence : Alpha → Alpha → Type v}
variable (compare : (first second : Alpha) → Evidence first second)
variable (choose : (first second : Alpha) → Evidence first second → Bool)

set_option genInjectivity false in
/-- One actual comparison and its branch choice on the original payloads. -/
structure Compared where
  /-- The original first payload. -/
  first : Alpha
  /-- The original second payload. -/
  second : Alpha
  /-- The exact computed comparison result. -/
  evidence : Evidence first second
  /-- The result uses the supplied comparison operation. -/
  evidence_eq : evidence = compare first second
  /-- The actual branch chosen from that same result. -/
  before : Bool
  /-- The choice reads the retained comparison result. -/
  before_eq : before = choose first second evidence

constructive_injectivity Compared

set_option genInjectivity false in
/-- An adjacent pair read from one exact retained comparison occurrence.

The index reads the original comparison cache. The direction records whether
that comparison's original operands coincide with the displayed pair in the
same or opposite order.
-/
structure Edge (comparisons : List (Compared compare choose)) (left right : Alpha) where
  /-- The exact original comparison occurrence. -/
  index : Fin comparisons.length
  /-- Whether the retained comparison's operands are reversed. -/
  reverse : Bool
  /-- The first retained operand is the corresponding displayed endpoint. -/
  first_eq : (comparisons[index.val]'index.isLt).first = if reverse then right else left
  /-- The second retained operand is the corresponding displayed endpoint. -/
  second_eq : (comparisons[index.val]'index.isLt).second = if reverse then left else right

constructive_injectivity Edge

/-- Read the actual comparison at an edge's original cache index. -/
@[expose] def Edge.comparison {comparisons : List (Compared compare choose)} {left right : Alpha}
    (edge : Edge compare choose comparisons left right) : Compared compare choose :=
  comparisons[edge.index.val]'edge.index.isLt

/-- Read a comparison at the start of its cache in its original operand order. -/
def Edge.first (comparison : Compared compare choose) (tail : List (Compared compare choose)) :
    Edge compare choose (comparison :: tail) comparison.first comparison.second :=
  ⟨⟨0, Nat.zero_lt_succ _⟩, false, rfl, rfl⟩

/-- Read a comparison at the start of its cache in reverse operand order. -/
def Edge.firstReverse (comparison : Compared compare choose) (tail : List (Compared compare choose)) :
    Edge compare choose (comparison :: tail) comparison.second comparison.first :=
  ⟨⟨0, Nat.zero_lt_succ _⟩, true, rfl, rfl⟩

/-- Extend an edge's cache on the left without changing its original comparison. -/
def Edge.prepend (comparison : Compared compare choose)
    {comparisons : List (Compared compare choose)} {left right : Alpha}
    (edge : Edge compare choose comparisons left right) : Edge compare choose (comparison :: comparisons) left right :=
  ⟨⟨edge.index.val + 1, Nat.succ_lt_succ edge.index.isLt⟩, edge.reverse, edge.first_eq, edge.second_eq⟩

/-- Lift an edge into a cache extended on the right, reading the same original occurrence. -/
def Edge.appendLeft {comparisons : List (Compared compare choose)} {left right : Alpha}
    (edge : Edge compare choose comparisons left right) (suffix : List (Compared compare choose)) :
    Edge compare choose (comparisons ++ suffix) left right := by
  have bound : edge.index.val < (comparisons ++ suffix).length := by
    rewrite [List.length_append]
    exact Nat.lt_of_lt_of_le edge.index.isLt (Nat.le_add_right comparisons.length suffix.length)
  let index : Fin (comparisons ++ suffix).length := ⟨edge.index.val, bound⟩
  have same := Append.getElem_append_left comparisons suffix edge.index.val edge.index.isLt bound
  refine ⟨index, edge.reverse, ?_, ?_⟩
  · change ((comparisons ++ suffix)[edge.index.val]'bound).first = _
    rewrite [same]
    exact edge.first_eq
  · change ((comparisons ++ suffix)[edge.index.val]'bound).second = _
    rewrite [same]
    exact edge.second_eq

/-- Lift an edge into a cache extended on the left, reading the same original occurrence. -/
def Edge.appendRight {comparisons : List (Compared compare choose)} {left right : Alpha}
    (prior : List (Compared compare choose)) (edge : Edge compare choose comparisons left right) :
    Edge compare choose (prior ++ comparisons) left right := by
  have bound : prior.length + edge.index.val < (prior ++ comparisons).length := by
    rewrite [List.length_append]
    exact Nat.add_lt_add_left edge.index.isLt prior.length
  let index : Fin (prior ++ comparisons).length := ⟨prior.length + edge.index.val, bound⟩
  have same := Append.getElem_append_right prior comparisons edge.index.val edge.index.isLt bound
  refine ⟨index, edge.reverse, ?_, ?_⟩
  · change ((prior ++ comparisons)[prior.length + edge.index.val]'bound).first = _
    rewrite [same]
    exact edge.first_eq
  · change ((prior ++ comparisons)[prior.length + edge.index.val]'bound).second = _
    rewrite [same]
    exact edge.second_eq

set_option genInjectivity false in
/-- A comparison-backed edge for every neighboring pair of one retained list. -/
inductive Edges (comparisons : List (Compared compare choose)) : List Alpha → Type (max u v) where
  /-- The empty list has no neighboring pair. -/
  | nil : Edges comparisons []
  /-- A singleton list has no neighboring pair. -/
  | singleton (value : Alpha) : Edges comparisons [value]
  /-- The first original pair and all pairs in its original tail. -/
  | cons {first second : Alpha} {tail : List Alpha}
      (head : Edge compare choose comparisons first second)
      (rest : Edges comparisons (second :: tail)) : Edges comparisons (first :: second :: tail)

constructive_injectivity Edges

/-- Lift every retained edge into a comparison cache extended on the right. -/
def Edges.appendLeft {comparisons : List (Compared compare choose)}
    (suffix : List (Compared compare choose)) :
    {values : List Alpha} → Edges compare choose comparisons values →
      Edges compare choose (comparisons ++ suffix) values
  | _, .nil => .nil
  | _, .singleton value => .singleton value
  | _, .cons head rest => .cons (Edge.appendLeft compare choose head suffix) (Edges.appendLeft suffix rest)

/-- Lift every retained edge into a comparison cache extended on the left. -/
def Edges.appendRight {comparisons : List (Compared compare choose)}
    (prior : List (Compared compare choose)) :
    {values : List Alpha} → Edges compare choose comparisons values →
      Edges compare choose (prior ++ comparisons) values
  | _, .nil => .nil
  | _, .singleton value => .singleton value
  | _, .cons head rest => .cons (Edge.appendRight compare choose prior head) (Edges.appendRight prior rest)

/-- Read the original cached comparison at an explicitly retained adjacent split. -/
def Edges.atSplit {comparisons : List (Compared compare choose)} (left right : Alpha) (after : List Alpha) :
    (before : List Alpha) → Edges compare choose comparisons (before ++ left :: right :: after) →
      Edge compare choose comparisons left right
  | [], .cons head _ => head
  | _ :: before, edges => by
    cases before with
    | nil =>
      cases edges with
      | cons _ rest => exact Edges.atSplit left right after [] rest
    | cons next remaining =>
      cases edges with
      | cons _ rest => exact Edges.atSplit left right after (next :: remaining) rest

/-- Read a selected transition's exact cached adjacent comparison without comparing again. -/
def Edges.transition {comparisons : List (Compared compare choose)} {values : List Alpha} {label : Alpha → Bool}
    (edges : Edges compare choose comparisons values) (selected : Adjacent.Transition label values) :
    Edge compare choose comparisons selected.left selected.right := by
  have split : Edges compare choose comparisons
      (selected.before ++ selected.left :: selected.right :: selected.after) := selected.split ▸ edges
  exact Edges.atSplit compare choose selected.left selected.right selected.after selected.before split

set_option genInjectivity false in
/-- An insertion prefix records its last original entry when it is nonempty. -/
inductive Prefix where
  /-- No entry precedes the inserted entry. -/
  | empty
  /-- The supplied earlier entries precede this last original entry. -/
  | nonempty (earlier : List Alpha) (last : Alpha)

constructive_injectivity Prefix

/-- Read the exact original entries in an insertion prefix. -/
@[expose] def Prefix.values : Prefix (Alpha := Alpha) → List Alpha
  | .empty => []
  | .nonempty earlier last => earlier ++ [last]

/-- Read the last original entry of an insertion prefix, when it exists. -/
@[expose] def Prefix.last : Prefix (Alpha := Alpha) → Option Alpha
  | .empty => none
  | .nonempty _ last => some last

set_option genInjectivity false in
/-- The original insertion split and both available cached boundary comparisons.

The prefix and suffix are the exact input occurrences. Boundary operations
read the original comparison cache and require only the corresponding
displayed predecessor or successor equation.
-/
structure Placement (entry : Alpha) (entries values : List Alpha)
    (comparisons : List (Compared compare choose)) where
  /-- The original entries preceding the inserted entry. -/
  before : Prefix (Alpha := Alpha)
  /-- The original entries following the inserted entry. -/
  suffix : List Alpha
  /-- The split preserves the exact input occurrence list. -/
  entries_eq : entries = before.values ++ suffix
  /-- The output inserts the original entry into that same split. -/
  values_eq : values = before.values ++ entry :: suffix
  /-- The last prefix entry and inserted entry share an actual cached comparison. -/
  predecessor : (last : Alpha) → before.last = some last → Edge compare choose comparisons last entry
  /-- The inserted entry and first suffix entry share an actual cached comparison. -/
  successor : (first : Alpha) → suffix.head? = some first → Edge compare choose comparisons entry first

constructive_injectivity Placement

namespace Placement

/-- The empty input places its only output entry without comparisons. -/
def empty (entry : Alpha) : Placement compare choose entry [] [entry] [] :=
  ⟨.empty, [], rfl, rfl, (fun _ impossible => nomatch impossible), (fun _ impossible => nomatch impossible)⟩

/-- Insert immediately before an input head using its original retained comparison. -/
def first (entry head : Alpha) (tail : List Alpha) (comparison : Compared compare choose)
    (first_eq : comparison.first = entry) (second_eq : comparison.second = head) :
    Placement compare choose entry (head :: tail) (entry :: head :: tail) [comparison] := by
  refine ⟨.empty, head :: tail, rfl, rfl, (fun _ impossible => nomatch impossible), ?_⟩
  intro first same
  change some head = some first at same
  have firstSame : head = first := Option.some.inj same
  cases firstSame
  exact first_eq ▸ second_eq ▸ Edge.first compare choose comparison []

/-- Prepend a skipped input head, retaining the same insertion and comparison records. -/
def prepend (entry head : Alpha) {tail values : List Alpha}
    {comparisons : List (Compared compare choose)} (comparison : Compared compare choose)
    (first_eq : comparison.first = entry) (second_eq : comparison.second = head)
    (rest : Placement compare choose entry tail values comparisons) :
    Placement compare choose entry (head :: tail) (head :: values) (comparison :: comparisons) := by
  cases prefixSame : rest.before with
  | empty =>
    refine ⟨.nonempty [] head, rest.suffix, ?_, ?_, ?_, ?_⟩
    · have same := rest.entries_eq
      rewrite [prefixSame] at same
      exact congrArg (List.cons head) same
    · have same := rest.values_eq
      rewrite [prefixSame] at same
      exact congrArg (List.cons head) same
    · intro last same
      change some head = some last at same
      have lastSame : head = last := Option.some.inj same
      cases lastSame
      exact second_eq ▸ first_eq ▸ Edge.firstReverse compare choose comparison comparisons
    · intro first same
      exact Edge.prepend compare choose comparison (rest.successor first same)
  | nonempty earlier last =>
    refine ⟨.nonempty (head :: earlier) last, rest.suffix, ?_, ?_, ?_, ?_⟩
    · have same := rest.entries_eq
      rewrite [prefixSame] at same
      exact congrArg (List.cons head) same
    · have same := rest.values_eq
      rewrite [prefixSame] at same
      exact congrArg (List.cons head) same
    · intro value same
      apply Edge.prepend compare choose comparison
      apply rest.predecessor value
      rewrite [prefixSame]
      exact same
    · intro first same
      exact Edge.prepend compare choose comparison (rest.successor first same)

end Placement

/-- Insert after one retained entry, replacing only its former successor edge. -/
private def Edges.insertAfter {comparisons : List (Compared compare choose)} (last entry : Alpha)
    (suffix : List Alpha) (predecessor : Edge compare choose comparisons last entry)
    (successor : (first : Alpha) → suffix.head? = some first → Edge compare choose comparisons entry first)
    (old : Edges compare choose comparisons (last :: suffix)) :
    Edges compare choose comparisons (last :: entry :: suffix) := by
  cases suffix with
  | nil => exact .cons predecessor (.singleton entry)
  | cons first tail =>
    cases old with
    | cons _ rest => exact .cons predecessor (.cons (successor first rfl) rest)

/-- Preserve all earlier edges while inserting after the displayed last prefix entry. -/
private def Edges.insertBeforeLast {comparisons : List (Compared compare choose)} (last entry : Alpha)
    (suffix : List Alpha) (predecessor : Edge compare choose comparisons last entry)
    (successor : (first : Alpha) → suffix.head? = some first → Edge compare choose comparisons entry first) :
    (prior : List Alpha) → Edges compare choose comparisons (prior ++ last :: suffix) →
      Edges compare choose comparisons (prior ++ last :: entry :: suffix)
  | [], old => Edges.insertAfter compare choose last entry suffix predecessor successor old
  | first :: prior, old => by
    cases prior with
    | nil =>
      cases old with
      | cons head rest =>
        exact .cons head (Edges.insertBeforeLast last entry suffix predecessor successor [] rest)
    | cons next remaining =>
      cases old with
      | cons head rest =>
        exact .cons head (Edges.insertBeforeLast last entry suffix predecessor successor (next :: remaining) rest)

/-- Splice cached insertion boundaries into the original neighboring comparison chain. -/
def Placement.splice {entry : Alpha} {entries values : List Alpha}
    {comparisons : List (Compared compare choose)}
    (placement : Placement compare choose entry entries values comparisons)
    {oldComparisons : List (Compared compare choose)} (old : Edges compare choose oldComparisons entries) :
    Edges compare choose (oldComparisons ++ comparisons) values := by
  let lifted := Edges.appendLeft compare choose comparisons old
  have input : Edges compare choose (oldComparisons ++ comparisons) (placement.before.values ++ placement.suffix) :=
    placement.entries_eq ▸ lifted
  have successor : (first : Alpha) → placement.suffix.head? = some first →
      Edge compare choose (oldComparisons ++ comparisons) entry first := fun first same =>
    Edge.appendRight compare choose oldComparisons (placement.successor first same)
  have inserted : Edges compare choose (oldComparisons ++ comparisons)
      (placement.before.values ++ entry :: placement.suffix) := by
    cases beforeSame : placement.before with
    | empty =>
      rewrite [beforeSame] at input
      change Edges compare choose (oldComparisons ++ comparisons) placement.suffix at input
      change Edges compare choose (oldComparisons ++ comparisons) (entry :: placement.suffix)
      cases suffixSame : placement.suffix with
      | nil => exact .singleton entry
      | cons first tail =>
        have firstEdge := successor first (by rewrite [suffixSame]; rfl)
        rewrite [suffixSame] at input
        exact .cons firstEdge input
    | nonempty prior last =>
      rewrite [beforeSame] at input
      change Edges compare choose (oldComparisons ++ comparisons) ((prior ++ [last]) ++ placement.suffix) at input
      change Edges compare choose (oldComparisons ++ comparisons) ((prior ++ [last]) ++ entry :: placement.suffix)
      have predecessor := Edge.appendRight compare choose oldComparisons
        (placement.predecessor last (by rewrite [beforeSame]; rfl))
      rewrite [Append.append_assoc] at input ⊢
      change Edges compare choose (oldComparisons ++ comparisons) (prior ++ last :: placement.suffix) at input
      change Edges compare choose (oldComparisons ++ comparisons) (prior ++ last :: entry :: placement.suffix)
      exact Edges.insertBeforeLast compare choose last entry placement.suffix predecessor successor prior input
  exact placement.values_eq.symm ▸ inserted

variable (weak : Alpha → Alpha → Prop)

set_option genInjectivity false in
/-- The output and actual comparison trace of one finite insertion.

The permutation preserves every input occurrence. If the input is weakly
ordered, the same output is weakly ordered.
-/
structure Inserted (entry : Alpha) (entries : List Alpha) where
  /-- The original payloads in their inserted order. -/
  values : List Alpha
  /-- Every comparator result used to choose the insertion position. -/
  comparisons : List (Compared compare choose)
  /-- The complete output keeps the inserted entry and every input occurrence. -/
  permutation : List.Perm (entry :: entries) values
  /-- Insertion preserves the supplied weak pairwise order. -/
  ordered : entries.Pairwise weak → values.Pairwise weak
  /-- The exact input split and its retained boundary comparison occurrences. -/
  placement : Placement compare choose entry entries values comparisons

constructive_injectivity Inserted

/-- Insert one original entry, retaining the comparisons actually made.

The two branch laws certify the chosen direction of the same computed
evidence. Transitivity extends a chosen order through the retained ordered
tail. Equal values follow the supplied choice and remain separate entries.
-/
def insert
    (beforeLaw : ∀ first second (evidence : Evidence first second),
      choose first second evidence = true → weak first second)
    (afterLaw : ∀ first second (evidence : Evidence first second),
      choose first second evidence = false → weak second first)
    (transitive : ∀ {first second third}, weak first second → weak second third → weak first third)
    (entry : Alpha) : (entries : List Alpha) → Inserted compare choose weak entry entries
  | [] => ⟨[entry], [], Permutation.refl _, fun _ => List.Pairwise.cons (fun _ member => by nomatch member)
      List.Pairwise.nil, Placement.empty compare choose entry⟩
  | head :: tail => by
      let evidence := compare entry head
      let decision := choose entry head evidence
      let retained : Compared compare choose := ⟨entry, head, evidence, rfl, decision, rfl⟩
      cases selected : decision with
      | true =>
        have before : weak entry head := beforeLaw entry head evidence selected
        refine ⟨entry :: head :: tail, [retained], Permutation.refl _, ?_,
          Placement.first compare choose entry head tail retained rfl rfl⟩
        intro ordered
        apply List.Pairwise.cons _ ordered
        intro value member
        cases Membership.mem_cons.mp member with
        | inl equal => exact equal.symm ▸ before
        | inr inTail =>
          have headBefore := (List.pairwise_cons.mp ordered).1 value inTail
          exact transitive before headBefore
      | false =>
        let rest := insert beforeLaw afterLaw transitive entry tail
        have after : weak head entry := afterLaw entry head evidence selected
        refine ⟨head :: rest.values, retained :: rest.comparisons,
          (List.Perm.swap head entry tail).trans (List.Perm.cons head rest.permutation), ?_,
          Placement.prepend compare choose entry head retained rfl rfl rest.placement⟩
        intro ordered
        have original := List.pairwise_cons.mp ordered
        apply List.Pairwise.cons _ (rest.ordered original.2)
        intro value member
        have originalMember := (Permutation.mem_iff rest.permutation value).mpr member
        cases Membership.mem_cons.mp originalMember with
        | inl equal => exact equal.symm ▸ after
        | inr inTail => exact original.1 value inTail

set_option genInjectivity false in
/-- One sorted list with the original comparison trace and exact occurrence certificate. -/
structure Sorted (entries : List Alpha) where
  /-- The original payloads in weak pairwise order. -/
  values : List Alpha
  /-- The actual comparison decisions in their computation order. -/
  comparisons : List (Compared compare choose)
  /-- The output retains every original occurrence. -/
  permutation : List.Perm entries values
  /-- Every earlier output entry weakly precedes every later output entry. -/
  ordered : values.Pairwise weak
  /-- Each neighboring pair reads an actual original comparison from the retained trace. -/
  edges : Edges compare choose comparisons values

constructive_injectivity Sorted

/-- Sort a finite original list while retaining every actual comparison and occurrence. -/
def sort
    (beforeLaw : ∀ first second (evidence : Evidence first second),
      choose first second evidence = true → weak first second)
    (afterLaw : ∀ first second (evidence : Evidence first second),
      choose first second evidence = false → weak second first)
    (transitive : ∀ {first second third}, weak first second → weak second third → weak first third) :
    (entries : List Alpha) → Sorted compare choose weak entries
  | [] => ⟨[], [], .nil, List.Pairwise.nil, .nil⟩
  | head :: tail =>
      let sorted := sort beforeLaw afterLaw transitive tail
      let inserted := insert compare choose weak beforeLaw afterLaw transitive head sorted.values
      ⟨inserted.values, sorted.comparisons ++ inserted.comparisons,
        (List.Perm.cons head sorted.permutation).trans inserted.permutation, inserted.ordered sorted.ordered,
        Placement.splice compare choose inserted.placement sorted.edges⟩

/-- A sorted output contains exactly the original payload occurrences. -/
theorem Sorted.mem_iff {entries : List Alpha} (sorted : Sorted compare choose weak entries) (entry : Alpha) :
    entry ∈ entries ↔ entry ∈ sorted.values :=
  Permutation.mem_iff sorted.permutation entry

end Purelib.Data.List.Sort.Insertion

namespace Purelib.Data.List.Sort.Insertion

open Purelib.Data.List

universe u v
variable {Alpha : Type u} {Evidence : Alpha → Alpha → Type v}
variable (compare : (first second : Alpha) → Evidence first second)
variable (choose : (first second : Alpha) → Evidence first second → Bool)

/-- Read a first change's exact adjacent comparison from the retained cache. -/
def Edges.firstChange {comparisons : List (Compared compare choose)} {entries : List Alpha}
    {label : Alpha → Bool} (edges : Edges compare choose comparisons entries)
    (selected : Adjacent.FirstChange label entries) :
    Edge compare choose comparisons selected.left selected.right := by
  have split : Edges compare choose comparisons
      (selected.before ++ selected.left :: selected.right :: selected.after) := selected.split ▸ edges
  exact Edges.atSplit compare choose selected.left selected.right selected.after selected.before split

end Purelib.Data.List.Sort.Insertion

end
