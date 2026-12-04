module
import Purelib.Integration.Box.Common

/-! Two independently supplied Cartesian partitions with repeated and boundary cuts. -/

namespace TestPurelib.Integration.BoxCommon

open Purelib.Data.Rat
open Purelib.Integration.Partition
open Purelib.Integration.Partition.Unit
open Purelib.Integration.Box.Common

/-- The left Cartesian partition retains a half cut in each axis. -/
private def left : ProductPartition :=
  ⟨Normalized.ofRequest [0, 1 / 2, 1 / 2, 1], Normalized.ofRequest [1 / 2]⟩

/-- The right Cartesian partition has distinct horizontal and vertical cuts. -/
private def right : ProductPartition :=
  ⟨Normalized.ofRequest [1 / 3], Normalized.ofRequest [2 / 3, 1, 0]⟩

/-- Normalization and the Cartesian product retain exactly nine child occurrences. -/
example : (entries left right).length = 9 := by decide +kernel

/-- The row-major children retain both actual horizontal parent indices. -/
example : (entries left right).map (fun entry =>
    (entry.horizontal.val.leftOwner.index, entry.horizontal.val.rightOwner.index)) =
    [(0, 0), (0, 1), (1, 1), (0, 0), (0, 1), (1, 1), (0, 0), (0, 1), (1, 1)] := by
  decide +kernel

/-- The row-major children retain both actual vertical parent indices. -/
example : (entries left right).map (fun entry =>
    (entry.vertical.val.leftOwner.index, entry.vertical.val.rightOwner.index)) =
    [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 1), (1, 1), (1, 1)] := by
  decide +kernel

/-- Filtering by an original horizontal index retains both actual child intervals in order. -/
example : (leftAxisEntries left.horizontal right.horizontal 0).map
    (fun entry => (entry.child.start, entry.child.finish)) =
    [(0, 1 / 3), (1 / 3, 1 / 2)] := by decide +kernel

/-- The original right vertical parent owns two children in their original order. -/
example : (rightAxisEntries left.vertical right.vertical 0).map
    (fun entry => (entry.child.start, entry.child.finish)) =
    [(0, 1 / 2), (1 / 2, 2 / 3)] := by decide +kernel

/-- The first left box retains its two actual common children in row-major order. -/
example : (leftChildren left right 0 0).map (fun entry =>
    (entry.box.xLower, entry.box.xUpper, entry.box.yLower, entry.box.yUpper)) =
    [(0, 1 / 3, 0, 1 / 2), (1 / 3, 1 / 2, 0, 1 / 2)] := by decide +kernel

/-- The actual left child boxes have the first left parent's exact content. -/
example : ((leftChildren left right 0 0).map
    (fun entry => Purelib.Geometry.Rational.Box.Content.boxContent entry.box)).sum =
      (1 / 4 : Fraction.Rational) := by decide +kernel

/-- The actual right child boxes have the first right parent's exact content. -/
example : ((rightChildren left right 0 0).map
    (fun entry => Purelib.Geometry.Rational.Box.Content.boxContent entry.box)).sum =
      (2 / 9 : Fraction.Rational) := by decide +kernel

/-- The original first left box with a retained value range. -/
private def firstLeftCell : Purelib.Integration.Box.Cell.BoxIntegrationCell where
  box := ⟨0, 1 / 2, 0, 1 / 2, by decide, by decide⟩
  lower := 0
  upper := 1
  range_valid := by decide

/-- A production client can form the integration split from both original indexed parents. -/
private def firstLeftSplit := leftSameRangeSplit left right 0 0 ⟨0, 1 / 2⟩ ⟨0, 1 / 2⟩
  (by decide +kernel) (by decide +kernel) firstLeftCell (by rfl)

/-- The split reuses the two actual child boxes. -/
example : firstLeftSplit.children.length = 2 := by decide +kernel

/-- Its retained child box contents equal the original parent content. -/
example : (firstLeftSplit.children.map (fun child =>
    Purelib.Geometry.Rational.Box.Content.boxContent child.box)).sum =
      Purelib.Geometry.Rational.Box.Content.boxContent firstLeftCell.box :=
  firstLeftSplit.content_conserved

end TestPurelib.Integration.BoxCommon
