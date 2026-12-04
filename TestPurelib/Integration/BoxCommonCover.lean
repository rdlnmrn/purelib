module
import Purelib.Integration.Box.Common.Cover

/-! Actual common children retain their original covered Cartesian parent. -/

namespace TestPurelib.Integration.BoxCommonCover

open Purelib.Data.Rat
open Purelib.Integration.Partition.Unit
open Purelib.Integration.Box.Common
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Content

/-- One original parent on both axes. -/
private def left : ProductPartition := ⟨Normalized.ofRequest [], Normalized.ofRequest []⟩

/-- Four actual children from unequal right cuts. -/
private def right : ProductPartition := ⟨Normalized.ofRequest [1 / 3], Normalized.ofRequest [2 / 3]⟩

/-- Two original horizontal parents test selective original-owner readback. -/
private def splitLeft : ProductPartition :=
  ⟨Normalized.ofRequest [1 / 2], Normalized.ofRequest []⟩

/-- A collapsed cover at the left edge. -/
private def edge : Box := ⟨0, 0, 0, 1, by decide, by decide⟩

/-- A collapsed point at the opposite corner. -/
private def corner : Box := ⟨1, 1, 1, 1, by decide, by decide⟩

example : (coveredLeftEntries left right []).length = 0 := by decide +kernel

example : (coveredLeftEntries left right [edge, corner, edge]).length = 4 := by decide +kernel

example : meetsCover (parentBox left 0 0 ⟨0, 1⟩ ⟨0, 1⟩ (by decide +kernel) (by decide +kernel))
    [edge, corner, edge] = true := by decide +kernel

/-- A single parent meeting multiple, duplicate, and degenerate cover occurrences is charged once. -/
example : coveredParentContent left [edge, corner, edge] = 1 := by decide +kernel

/-- Each retained cover occurrence pays the full original parent region in each axis. -/
example : coverRegionContent left [edge, corner, edge] = 3 := by decide +kernel

/-- The finite union bound applies to the actual original partition and ordered cover. -/
example : coveredParentContent left [edge, corner, edge] ≤ coverRegionContent left [edge, corner, edge] :=
  coveredParentContent_le left [edge, corner, edge]

/-- The four actual common children retain their total exact content. -/
example : ((coveredLeftEntries left right [edge, corner, edge]).map
    (fun entry => boxContent entry.box)).sum = 1 := by decide +kernel

/-- The generic equality uses the actual common children and the original parent grid. -/
example : ((coveredLeftEntries left right [edge, corner, edge]).map
    (fun entry => boxContent entry.box)).sum = coveredParentContent left [edge, corner, edge] :=
  coveredLeftEntries_content left right [edge, corner, edge]

/-- Duplicate cover occurrences pay separately in the actual-child estimate. -/
example : ((coveredLeftEntries left right [edge, corner, edge]).map
    (fun entry => boxContent entry.box)).sum ≤ coverRegionContent left [edge, corner, edge] :=
  coveredLeftEntries_content_le left right [edge, corner, edge]

/-- A closed edge selects only the first of two original left parent keys. -/
example : coveredParentKeys splitLeft [edge] = [(0, 0)] := by decide +kernel

/-- A separately cut right input still yields the selected original parent's exact content. -/
example : ((coveredLeftEntries splitLeft right [edge]).map
    (fun entry => boxContent entry.box)).sum = 1 / 2 := by decide +kernel

/-- The content identity also applies when some original parents are excluded. -/
example : ((coveredLeftEntries splitLeft right [edge]).map
    (fun entry => boxContent entry.box)).sum = coveredParentContent splitLeft [edge] :=
  coveredLeftEntries_content splitLeft right [edge]

end TestPurelib.Integration.BoxCommonCover
