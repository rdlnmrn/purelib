module

public import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Tactic.QuotientFreeOmega

/-! # The literal positions of original outer-endpoint interval roles

Strict original interval order determines the first and final positions.
The statements retain the actual bounded list lookup and supplied endpoint
role; repeated physical coordinates do not merge parameter occurrences.
-/

public section

namespace Purelib.Geometry.Rectangle.AxisPartition

open Purelib
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Coordinate)

variable {lower upper : Coordinate} {cuts : List Coordinate}

/-- An actual interval starting at the partition's lower endpoint is the literal first interval. -/
theorem first_position (partition : AxisPartition lower upper cuts) (index : Fin partition.intervals.length)
    (starts : (partition.intervals[index.val]'index.isLt).lower = lower) : index.val = 0 := by
  rcases index with ⟨index, bounded⟩
  cases index with
  | zero => rfl
  | succ before =>
      have priorBound : before < partition.intervals.length := Nat.lt_trans (Nat.lt_succ_self before) bounded
      let prior := partition.intervals[before]'priorBound
      have inside := partition.interval_bounds (List.getElem_mem priorBound)
      have seam := partition.consecutive before bounded
      have last : prior.upper = lower := seam.trans starts
      exact False.elim (prior.ordered.2
        (Eq.mpr (congrArg (fun value => value ≤ prior.lower) last) inside.1))

/-- An actual interval ending at the partition's upper endpoint is the literal final interval. -/
theorem last_position (partition : AxisPartition lower upper cuts) (index : Fin partition.intervals.length)
    (ends : (partition.intervals[index.val]'index.isLt).upper = upper) :
    index.val + 1 = partition.intervals.length := by
  by_cases later : index.val + 1 < partition.intervals.length
  · let next := partition.intervals[index.val + 1]'later
    have inside := partition.interval_bounds (List.getElem_mem later)
    have seam := partition.consecutive index.val later
    have first : next.lower = upper := seam.symm.trans ends
    exact False.elim (next.ordered.2
      (Eq.mpr (congrArg (fun value => next.upper ≤ value) first) inside.2))
  · have bounded := index.isLt
    omega0

end Purelib.Geometry.Rectangle.AxisPartition

end
