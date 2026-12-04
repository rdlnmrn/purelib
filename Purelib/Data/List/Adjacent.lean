module

meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Adjacent transitions in a finite list

The scan retains the original list entries and their surrounding prefix and
suffix. Opposite endpoint labels force a transition without a separate search
success assumption. Pairwise order then excludes every listed entry strictly
between the adjacent entries.
-/

public section
namespace Purelib.Data.List.Adjacent

universe u
variable {Alpha : Type u}

set_option genInjectivity false in
/-- A pair of consecutive original entries with opposite Boolean labels.

The retained split identifies both entries as occurrences in the exact input
list. Payloads may contain cached comparisons and original dependent indices.
-/
structure Transition (label : Alpha → Bool) (entries : List Alpha) where
  /-- Entries before the selected pair. -/
  before : List Alpha
  /-- The original entry with the false label. -/
  left : Alpha
  /-- The immediately following entry with the true label. -/
  right : Alpha
  /-- Entries after the selected pair. -/
  after : List Alpha
  /-- The complete original list is this retained split. -/
  split : entries = before ++ left :: right :: after
  /-- The left entry has the false label. -/
  left_label : label left = false
  /-- The right entry has the true label. -/
  right_label : label right = true

constructive_injectivity Transition

/-- Select the first false-to-true transition between oppositely labelled endpoints.

The finite structural scan takes the displayed middle entries as data. It
preserves each selected payload and the exact split of the input list.
-/
def select (label : Alpha → Bool) (last : Alpha) (last_label : label last = true) :
    (middle : List Alpha) → (first : Alpha) → label first = false →
      Transition label (first :: middle ++ [last])
  | [], first, first_label =>
      ⟨[], first, last, [], rfl, first_label, last_label⟩
  | next :: middle, first, first_label =>
      match next_label : label next with
      | true => ⟨[], first, next, middle ++ [last], rfl, first_label, next_label⟩
      | false =>
          let selected := select label last last_label middle next next_label
          ⟨first :: selected.before, selected.left, selected.right, selected.after,
            congrArg (List.cons first) selected.split, selected.left_label, selected.right_label⟩

/-- The displayed left entry occurs after its retained prefix. -/
private theorem left_mem : ∀ (before : List Alpha) (left right : Alpha) (after : List Alpha),
    left ∈ before ++ left :: right :: after
  | [], _, _, _ => List.Mem.head _
  | head :: before, left, right, after => List.Mem.tail head (left_mem before left right after)

/-- No entry of a pairwise ordered finite list lies strictly between adjacent entries.

The relation need only forbid opposing pairs. This conclusion concerns the
retained list; external points require a separate coverage theorem.
-/
theorem no_between (relation : Alpha → Alpha → Prop)
    (opposed : ∀ {left right}, relation left right → relation right left → False) :
    ∀ (before : List Alpha) (left right : Alpha) (after : List Alpha),
      (before ++ left :: right :: after).Pairwise relation →
      ∀ entry, entry ∈ before ++ left :: right :: after →
        relation left entry → relation entry right → False
  | [], left, right, after, ordered, entry, member, first, second => by
      cases member with
      | head => exact opposed first first
      | tail _ member =>
          cases member with
          | head => exact opposed second second
          | tail _ member =>
              cases ordered with
              | cons _ tailOrdered =>
                  cases tailOrdered with
                  | cons rightBefore _ => exact opposed (rightBefore entry member) second
  | head :: before, left, right, after, ordered, entry, member, first, second => by
      cases ordered with
      | cons headBefore tailOrdered =>
          cases member with
          | head => exact opposed (headBefore left (left_mem before left right after)) first
          | tail _ member =>
              exact no_between relation opposed before left right after tailOrdered entry member first second

/-- A selected adjacent transition excludes every strictly intermediate retained entry. -/
theorem Transition.no_between {label : Alpha → Bool} {entries : List Alpha}
    (selected : Transition label entries) (relation : Alpha → Alpha → Prop)
    (opposed : ∀ {left right}, relation left right → relation right left → False)
    (ordered : entries.Pairwise relation) (entry : Alpha) (member : entry ∈ entries)
    (first : relation selected.left entry) (second : relation entry selected.right) : False := by
  have splitOrdered : (selected.before ++ selected.left :: selected.right :: selected.after).Pairwise relation :=
    selected.split ▸ ordered
  have splitMember : entry ∈ selected.before ++ selected.left :: selected.right :: selected.after :=
    selected.split ▸ member
  exact Adjacent.no_between relation opposed selected.before selected.left selected.right selected.after
    splitOrdered entry splitMember first second

/-- Weakly ordered adjacent entries have no strictly intermediate retained entry.

The weak relation may identify distinct entries or occurrences. The strict
relation is irreflexive and opposes the reverse weak relation; neither
condition removes equal entries from the original list.
-/
theorem no_between_weak (weak strict : Alpha → Alpha → Prop)
    (irreflexive : ∀ entry, strict entry entry → False)
    (opposed : ∀ {left right}, weak left right → strict right left → False) :
    ∀ (before : List Alpha) (left right : Alpha) (after : List Alpha),
      (before ++ left :: right :: after).Pairwise weak →
      ∀ entry, entry ∈ before ++ left :: right :: after →
        strict left entry → strict entry right → False
  | [], left, right, after, ordered, entry, member, first, second => by
      cases member with
      | head => exact irreflexive left first
      | tail _ member =>
          cases member with
          | head => exact irreflexive right second
          | tail _ member =>
              cases ordered with
              | cons _ tailOrdered =>
                  cases tailOrdered with
                  | cons rightBefore _ => exact opposed (rightBefore entry member) second
  | head :: before, left, right, after, ordered, entry, member, first, second => by
      cases ordered with
      | cons headBefore tailOrdered =>
          cases member with
          | head => exact opposed (headBefore left (left_mem before left right after)) first
          | tail _ member =>
              exact no_between_weak weak strict irreflexive opposed before left right after
                tailOrdered entry member first second

/-- A transition in a weakly ordered list excludes every strictly intermediate retained entry. -/
theorem Transition.no_between_weak {label : Alpha → Bool} {entries : List Alpha}
    (selected : Transition label entries) (weak strict : Alpha → Alpha → Prop)
    (irreflexive : ∀ entry, strict entry entry → False)
    (opposed : ∀ {left right}, weak left right → strict right left → False)
    (ordered : entries.Pairwise weak) (entry : Alpha) (member : entry ∈ entries)
    (first : strict selected.left entry) (second : strict entry selected.right) : False := by
  have splitOrdered : (selected.before ++ selected.left :: selected.right :: selected.after).Pairwise weak :=
    selected.split ▸ ordered
  have splitMember : entry ∈ selected.before ++ selected.left :: selected.right :: selected.after :=
    selected.split ▸ member
  exact Adjacent.no_between_weak weak strict irreflexive opposed selected.before selected.left selected.right
    selected.after splitOrdered entry splitMember first second

end Purelib.Data.List.Adjacent
end
