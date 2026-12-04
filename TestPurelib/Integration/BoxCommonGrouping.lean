module
import Purelib.Integration.Box.Common.Grouping

/-! Unequal Cartesian partitions retain their original selected child occurrences. -/

namespace TestPurelib.Integration.BoxCommonGrouping

open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Integration.Partition.Unit
open Purelib.Integration.Box.Common

/-- Decide actual parent-key membership by structural equality scanning. -/
local instance (priority := 2000) keyMembershipDecidable (key : Nat × Nat) (keys : List (Nat × Nat)) :
    Decidable (key ∈ keys) := Membership.decideEq key keys

/-- A half cut on each axis. -/
private def left : ProductPartition :=
  ⟨Normalized.ofRequest [1 / 2], Normalized.ofRequest [1 / 2]⟩

/-- Distinct cuts give unequal horizontal and vertical parent partitions. -/
private def right : ProductPartition :=
  ⟨Normalized.ofRequest [1 / 3], Normalized.ofRequest [2 / 3]⟩

/-- Selected left parents, in a different order, and an absent parent index. -/
private def leftKeys : List (Nat × Nat) := [(1, 1), (0, 0), (8, 9)]

/-- Selected right parents and an absent parent index. -/
private def rightKeys : List (Nat × Nat) := [(0, 0), (1, 1), (8, 9)]

/-- The theorem applies to actual selected left common entries. -/
example : List.Perm ((entries left right).filter (fun e =>
    decide ((e.horizontal.val.leftOwner.index, e.vertical.val.leftOwner.index) ∈ leftKeys)))
    (leftKeys.flatMap (fun k => leftChildren left right k.1 k.2)) :=
  leftChildren_regroup left right leftKeys (by decide +kernel)

/-- The selected left groups have multiple children, including their original order. -/
example : (leftKeys.flatMap (fun k => leftChildren left right k.1 k.2)).map (fun e =>
    (e.box.xLower, e.box.xUpper, e.box.yLower, e.box.yUpper)) =
    [(1 / 2, 1, 1 / 2, 2 / 3), (1 / 2, 1, 2 / 3, 1),
      (0, 1 / 3, 0, 1 / 2), (1 / 3, 1 / 2, 0, 1 / 2)] := by decide +kernel

/-- The theorem applies to actual selected right common entries. -/
example : List.Perm ((entries left right).filter (fun e =>
    decide ((e.horizontal.val.rightOwner.index, e.vertical.val.rightOwner.index) ∈ rightKeys)))
    (rightKeys.flatMap (fun k => rightChildren left right k.1 k.2)) :=
  rightChildren_regroup left right rightKeys (by decide +kernel)

/-- The selected right groups have multiple children, including their original order. -/
example : (rightKeys.flatMap (fun k => rightChildren left right k.1 k.2)).map (fun e =>
    (e.box.xLower, e.box.xUpper, e.box.yLower, e.box.yUpper)) =
    [(0, 1 / 3, 0, 1 / 2), (0, 1 / 3, 1 / 2, 2 / 3),
      (1 / 3, 1 / 2, 2 / 3, 1), (1 / 2, 1, 2 / 3, 1)] := by decide +kernel

/-- Omitted parent keys leave actual common entries outside each selection. -/
example : (entries left right).length = 9 := by decide +kernel

end TestPurelib.Integration.BoxCommonGrouping
