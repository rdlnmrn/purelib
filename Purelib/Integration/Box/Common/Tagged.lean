module
meta import Purelib.Elab.ConstructiveInjectivity

public import Purelib.Integration.Box.Common
import Purelib.Data.List.Filter
import Purelib.Tactic.Ring

/-!
# Original parent tags on Cartesian common children

The supplied tag for each indexed original left box is read using the two
owners retained by each actual common entry. The tag is contained in the
original parent; it need not lie in the common child.
-/

public section

namespace Purelib.Integration.Box.Common

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Partition
open Purelib.Geometry.Rational

set_option genInjectivity false in
/-- Tags supplied for the indexed original boxes of a Cartesian partition.

Containment is certified for every actual pair of original interval readings;
the natural-number indices outside those readings impose no requirement. -/
structure ParentTags (partition : ProductPartition) where
  /-- The original tag selected by its horizontal and vertical indices. -/
  tag : Nat → Nat → Canonical
  /-- Every original indexed tag belongs to its original parent box. -/
  inside : ∀ (i j : Nat) (x y : Interval)
    (hx : Purelib.Data.List.getElem? partition.horizontal.intervals i = some x)
    (hy : Purelib.Data.List.getElem? partition.vertical.intervals j = some y),
    (parentBox partition i j x y hx hy).Contains (tag i j)

constructive_injectivity ParentTags

/-- Select the supplied tag of a common entry's original left parent. -/
@[expose] def ParentTags.forEntry {left right : ProductPartition} (tags : ParentTags left)
    (entry : Entry left right) : Canonical :=
  tags.tag entry.horizontal.val.leftOwner.index entry.vertical.val.leftOwner.index

/-- The selected tag belongs to the entry's actual original left parent. -/
theorem ParentTags.forEntry_inside {left right : ProductPartition} (tags : ParentTags left)
    (entry : Entry left right) : entry.leftParent.Contains (tags.forEntry entry) :=
  tags.inside _ _ _ _ entry.horizontal.val.leftOwner.at_index entry.vertical.val.leftOwner.at_index

/-- The integrand reading at the original parent tag, weighted by the actual child content. -/
@[expose] def ParentTags.weighted {left right : ProductPartition} (tags : ParentTags left)
    (integrand : Canonical → Rational) (entry : Entry left right) : Rational :=
  Box.Content.boxContent entry.box * integrand (tags.forEntry entry)

/-- A list of children sharing an indexed owner pays the constant parent-tag reading. -/
private theorem weighted_sum {left right : ProductPartition} (tags : ParentTags left)
    (integrand : Canonical → Rational) (i j : Nat) : ∀ children : List (Entry left right),
    (∀ entry ∈ children, entry.horizontal.val.leftOwner.index = i ∧
      entry.vertical.val.leftOwner.index = j) →
    (children.map (tags.weighted integrand)).sum =
      (children.map (fun entry => Box.Content.boxContent entry.box)).sum * integrand (tags.tag i j)
  | [], _ => by change (0 : Rational) = 0 * _; ring1
  | head :: tail, owners => by
      have headOwner := owners head (List.Mem.head _)
      have rest := weighted_sum tags integrand i j tail
        (fun entry member => owners entry (List.Mem.tail head member))
      change Box.Content.boxContent head.box *
        integrand (tags.tag head.horizontal.val.leftOwner.index head.vertical.val.leftOwner.index) +
        (tail.map (tags.weighted integrand)).sum = _
      rw [headOwner.1, headOwner.2, rest]
      change _ = (Box.Content.boxContent head.box +
        (tail.map (fun entry => Box.Content.boxContent entry.box)).sum) * _
      ring1

/-- The actual common children of an indexed parent exactly pay its tagged reading.

The summands use the retained common boxes and the supplied tag selected by
each child's own owners. Content conservation supplies the parent payment. -/
theorem ParentTags.leftChildren_weighted {left right : ProductPartition} (tags : ParentTags left)
    (integrand : Canonical → Rational) (i j : Nat) (x y : Interval)
    (hx : Purelib.Data.List.getElem? left.horizontal.intervals i = some x)
    (hy : Purelib.Data.List.getElem? left.vertical.intervals j = some y) :
    ((leftChildren left right i j).map (tags.weighted integrand)).sum =
      Box.Content.boxContent (parentBox left i j x y hx hy) * integrand (tags.tag i j) := by
  have grouped := weighted_sum tags integrand i j (leftChildren left right i j) (by
    intro entry member
    exact of_decide_eq_true (Purelib.Data.List.Filter.mem_filter.mp member).2)
  rw [leftChildren_parentContent left right i j x y hx hy] at grouped
  exact grouped

end Purelib.Integration.Box.Common

end
