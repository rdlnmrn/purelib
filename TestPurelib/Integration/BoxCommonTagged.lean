module
import Purelib.Integration.Box.Common.Tagged

/-! Original indexed tags on unequal Cartesian partitions. -/

namespace TestPurelib.Integration.BoxCommonTagged

open Purelib.Data.Rat
open Purelib.Integration.Partition
open Purelib.Integration.Partition.Unit
open Purelib.Integration.Box.Common

/-- A half-cut original partition in each axis. -/
private def left : ProductPartition :=
  ⟨Normalized.ofRequest [0, 1 / 2, 1 / 2, 1], Normalized.ofRequest [1 / 2]⟩

/-- A partition with different cuts in the two axes. -/
private def right : ProductPartition :=
  ⟨Normalized.ofRequest [1 / 3], Normalized.ofRequest [2 / 3, 1, 0]⟩

/-- Read the lower endpoint of an actual indexed interval. -/
private def lower (partition : Normalized) (index : Nat) : Fraction.Rational :=
  match Purelib.Data.List.getElem? partition.intervals index with
  | some interval => interval.start
  | none => 0

/-- Each original parent is tagged by its indexed lower corner. -/
private def tags : ParentTags left where
  tag i j := ⟨lower left.horizontal i, lower left.vertical j⟩
  inside i j x y hx hy := by
    have xv := left.horizontal.valid x (Purelib.Data.List.mem_of_getElem? _ i x hx)
    have yv := left.vertical.valid y (Purelib.Data.List.mem_of_getElem? _ j y hy)
    change x.start ≤ lower left.horizontal i ∧ lower left.horizontal i ≤ x.finish ∧
      y.start ≤ lower left.vertical j ∧ lower left.vertical j ≤ y.finish
    unfold lower
    rw [hx, hy]
    exact ⟨le_rfl, xv.2.1.le, le_rfl, yv.2.1.le⟩

/-- Actual common children select distinct original parent tags in row-major order. -/
example : (entries left right).map (fun entry => (tags.forEntry entry).re) =
    [0, 0, 1 / 2, 0, 0, 1 / 2, 0, 0, 1 / 2] := by decide +kernel

/-- The first left parent's two actual children pay its own tagged reading. -/
example : ((leftChildren left right 0 0).map (tags.weighted (fun point => point.re + 1))).sum =
    (1 / 4 : Fraction.Rational) := by decide +kernel

/-- The indexed parent conservation theorem applies to these original tags. -/
example : ((leftChildren left right 1 0).map (tags.weighted (fun point => point.re + 1))).sum =
    Purelib.Geometry.Rational.Box.Content.boxContent
      (parentBox left 1 0 ⟨1 / 2, 1⟩ ⟨0, 1 / 2⟩ (by decide +kernel) (by decide +kernel)) *
      ((tags.tag 1 0).re + 1) :=
  tags.leftChildren_weighted (fun point => point.re + 1) 1 0 _ _ (by decide +kernel) (by decide +kernel)

end TestPurelib.Integration.BoxCommonTagged
