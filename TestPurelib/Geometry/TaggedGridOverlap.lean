module

import Purelib.Geometry.Rational.Box.Polynomial.Tagged.GridOverlap
import Purelib.Geometry.Rational.Box.Sample

/-! # Original nested cut-tree overlap conservation -/

namespace TestPurelib.Geometry.TaggedGridOverlap

open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap
open Purelib.Geometry.Rectangle.Partition
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Box.Common (ProductPartition ParentTags)
open Purelib.Integration.Partition.Unit (Normalized)

/-- A leaf keeps the displayed box and its own original anchor. -/
def leaf (box : Box) : Mesh box := .leaf ⟨box.anchor, box.contains_anchor⟩

/-- A vertical third followed by different horizontal cuts in its two children. -/
def nested : Mesh Box.unit :=
  .vertical (1 / 3) (by constructor <;> decide)
    (.horizontal (2 / 5) (by constructor <;> decide) (leaf _) (leaf _))
    (.horizontal (2 / 3) (by constructor <;> decide) (leaf _) (leaf _))

/-- A box cutting across both independently nested branches. -/
def crossing : Box := ⟨1 / 4, 3 / 4, 1 / 5, 4 / 5, by decide, by decide⟩

/-- The original four leaf occurrences conserve the crossing box's overlap. -/
example (source : Canonical → Rational) :
    ((nested.samples source).map
      (fun sample => PreparedRectangleOverlap.content crossing sample.box)).sum =
      PreparedRectangleOverlap.content crossing Box.unit :=
  samples_content nested source crossing

/-- Edge contact between two original closed boxes has zero overlap content. -/
example (first second : Box) (touch : second.xUpper ≤ first.xLower) :
    PreparedRectangleOverlap.content first second = 0 :=
  PreparedRectangleOverlap.content_separated (Or.inl touch)

/-- A collapsed original leaf contributes zero even when contained in the other box. -/
example (observed : Box) (y : Rational) (ordered : (0 : Rational) ≤ 1)
    (inside : (⟨0, 1, y, y, ordered, le_rfl⟩ : Box).Refines observed) :
    PreparedRectangleOverlap.content observed ⟨0, 1, y, y, ordered, le_rfl⟩ = 0 := by
  rw [PreparedRectangleOverlap.content_refines inside]
  change (1 - 0) * (y - y) = 0
  rw [sub_self, mul_zero]

/-- A target partition whose cuts do not match either nested tree cut. -/
def target : ProductPartition := ⟨Normalized.ofRequest [1 / 2], Normalized.ofRequest [1 / 2]⟩

/-- The source is evaluated at each original retained tag. -/
def source (point : Canonical) : Rational := point.re + point.im

/-- The 4 original leaves and 4 target boxes retain all 16 ordered pairs. -/
example : (indices (nested.observe source) target).length = 16 := by decide

/-- The actual overlap word regroups to the observation's retained reading. -/
example : ((indices (nested.observe source) target).map weighted).sum =
    (nested.observe source).total := indices_weighted_observation _ _

/-- The same overlap word regroups to an independently tagged target reading. -/
example (tags : ParentTags target) :
    ((indices (nested.observe source) target).map (fun index =>
      source (tags.tag index.2.1.val index.2.2.val) * content index)).sum =
      Purelib.Algebra.FiniteSum.Fin.sumFin (fun x => Purelib.Algebra.FiniteSum.Fin.sumFin (fun y =>
        source (tags.tag x.val y.val) * Box.Content.boxContent (boxAt target x y))) :=
  indices_weighted_target_tags _ _ tags

/-- An endpoint cut retains a collapsed original leaf alongside its sibling. -/
def collapsed : Mesh Box.unit :=
  .vertical 0 (by constructor <;> decide) (leaf _) (leaf _)

/-- Both original leaf occurrences survive, including the zero-width leaf. -/
example : (indices (collapsed.observe source) target).length = 8 := by decide

/-- The first original leaf and first target box retain their bounded indices. -/
def firstIndex : Index (nested.observe source) target :=
  (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)

/-- The first non-grid overlap has its exact rational area. -/
example : content firstIndex = 2 / 15 := by decide

/-- The first overlap is genuinely nonempty, so its intersection box is available. -/
theorem firstOverlap : ¬ (sample firstIndex).box.Separated (targetBox firstIndex) := by decide

/-- The actual intersection box has the same exact content as the occurrence. -/
example : Box.Content.boxContent (overlapBox firstIndex firstOverlap) = 2 / 15 := by
  rw [← content_overlapBox firstIndex firstOverlap]
  decide

/-- A second partition has a cut exactly on the first tree's vertical edge. -/
def edgeTarget : ProductPartition := ⟨Normalized.ofRequest [1 / 3], Normalized.ofRequest [1 / 2]⟩

/-- The first leaf and second target column meet only along their shared edge. -/
def edgeIndex : Index (nested.observe source) edgeTarget :=
  (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩)

example : content edgeIndex = 0 := by decide

/-- The collapsed original leaf is still paired with the first target box. -/
def collapsedIndex : Index (collapsed.observe source) target :=
  (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)

example : content collapsedIndex = 0 := by decide

end TestPurelib.Geometry.TaggedGridOverlap
