module

import Init.Core
import Init.Data.List.TakeDrop
import Purelib.Data.List.Append
import Purelib.Data.List.Map

/-! # Ordered parallel mapping in contiguous list blocks

Launch a bounded number of dedicated jobs before joining any of them.
Each job visits one contiguous span, and joining preserves the complete
original list order and every exact mapped value.
-/

namespace Purelib.Data.Task.Parallel

open Purelib.Data.List

/-- Split off the requested number of contiguous prefixes and retain the final suffix. -/
private def blocks {α : Type u} (width : Nat) : Nat → Nat → List α → List (List α)
  | 0, _, remaining => [remaining]
  | extra + 1, longer, remaining =>
    let take := width + (if longer = 0 then 0 else 1)
    remaining.take take :: blocks width extra (longer - 1) (remaining.drop take)

/-- Mapping and joining the contiguous blocks is the original mapping in list order. -/
private theorem map_blocks_flatten {α : Type u} {β : Type v} (evaluate : α → β) (width : Nat) :
    ∀ extra longer (values : List α),
      ((blocks width extra longer values).map (List.map evaluate)).flatten = values.map evaluate
  | 0, _, values => Append.append_nil (values.map evaluate)
  | extra + 1, longer, values => by
      let take := width + (if longer = 0 then 0 else 1)
      change (values.take take).map evaluate ++
        ((blocks width extra (longer - 1) (values.drop take)).map (List.map evaluate)).flatten = values.map evaluate
      rw [map_blocks_flatten evaluate width extra (longer - 1) (values.drop take)]
      exact (Map.map_append evaluate (values.take take) (values.drop take)).symm.trans
        (congrArg (List.map evaluate) (List.take_append_drop take values))

/-- Start every supplied block job and retain its original position before any join. -/
@[noinline] private def spawnBlocks {α : Type u} {β : Type v} (evaluate : α → β) (parts : List (List α)) :
    List (Task (List β)) :=
  parts.map (fun part => Task.spawn (fun _ => part.map evaluate) (prio := .dedicated))

/-- Map contiguous blocks on dedicated tasks and join them in original list order.

For a nonempty input the number of jobs is the requested count, clamped
between one and the length of the input. Blocks differ in length by at
most one. All jobs are launched before any join, and evaluations must
finish independently without starting nested parallel groups.
-/
public def mapBlocks {α : Type u} {β : Type v} (jobs : Nat) (evaluate : α → β) (values : List α) : List β :=
  let count := max 1 (min jobs values.length)
  let pending := spawnBlocks evaluate (blocks (values.length / count) (count - 1) (values.length % count) values)
  (pending.map (fun job => job.get)).flatten

/-- The joined jobs return exactly the original ordered list mapping. -/
public theorem mapBlocks_eq {α : Type u} {β : Type v} (jobs : Nat) (evaluate : α → β) (values : List α) :
    mapBlocks jobs evaluate values = values.map evaluate := by
  unfold mapBlocks spawnBlocks
  dsimp only
  rw [Map.map_map]
  exact map_blocks_flatten evaluate _ _ _ values

/-- Map at most sixteen contiguous blocks on dedicated tasks, preserving the original order. -/
public def mapSixteen {α : Type u} {β : Type v} (evaluate : α → β) (values : List α) : List β :=
  mapBlocks 16 evaluate values

/-- The default joined jobs return exactly the original ordered list mapping. -/
public theorem mapSixteen_eq {α : Type u} {β : Type v} (evaluate : α → β) (values : List α) :
    mapSixteen evaluate values = values.map evaluate :=
  mapBlocks_eq 16 evaluate values

end Purelib.Data.Task.Parallel
