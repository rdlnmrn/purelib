module

public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Task.Parallel.Blocks

/-! # Bounded parallel materialization of a dependent vector

Each job evaluates a contiguous block of the original finite indices. The
joined list stores both each original index and its dependent payload, so
rebuilding the typed spine only transports already computed values.
-/

namespace Purelib.Data.Vector.DependentVector

open Purelib.Data.List
open Purelib.Data.Task

/-- Materialize exact indexed entries in bounded contiguous joined blocks. -/
private def parallelEntries {size : Nat} {family : Fin size → Type u}
    (jobs : Nat) (evaluate : (index : Fin size) → family index) : List (Sigma family) :=
  Parallel.mapBlocks jobs (fun index => ⟨index, evaluate index⟩) (List.ofFn (fun index : Fin size => index))

/-- The joined indexed payloads retain the exact original finite list in order. -/
private theorem parallelEntries_eq {size : Nat} {family : Fin size → Type u}
    (jobs : Nat) (evaluate : (index : Fin size) → family index) :
    parallelEntries jobs evaluate = List.ofFn (fun index => ⟨index, evaluate index⟩) := by
  unfold parallelEntries
  rw [Parallel.mapBlocks_eq]
  exact OfFn.Basic.map_ofFn

/-- A joined indexed payload reads back its original index and exact value. -/
private theorem parallelEntries_get {size : Nat} {family : Fin size → Type u}
    (jobs : Nat) (evaluate : (index : Fin size) → family index) (index : Fin size)
    (bound : index.val < (parallelEntries jobs evaluate).length) :
    (parallelEntries jobs evaluate)[index.val]'bound = ⟨index, evaluate index⟩ :=
  (getElem_congr (parallelEntries_eq jobs evaluate) rfl bound).trans (OfFn.Basic.getElem_ofFn _ index _)

/-- Transport a stored indexed payload along its original index equality. -/
private def unpack {size : Nat} {family : Fin size → Type u} (entry : Sigma family) (index : Fin size)
    (same : entry.1 = index) : family index := same ▸ entry.2

/-- A packed entry equal to the original index and value has that exact transported value. -/
private theorem unpack_eq {size : Nat} {family : Fin size → Type u} {index : Fin size}
    {entry : Sigma family} {value : family index} (same : entry = ⟨index, value⟩) :
    unpack entry index (congrArg Sigma.fst same) = value := by
  cases same
  rfl

/-- Materialize the original dependent vector using a bounded number of joined independent jobs.

Each job evaluates a contiguous block of the original indices, and the full
result preserves the original spine and dependent payloads. Evaluations must
independently finish without starting nested parallel groups.
-/
public def ofFnParallelWith {size : Nat} {family : Fin size → Type u}
    (jobs : Nat) (evaluate : (index : Fin size) → family index) : DependentVector family := by
  let entries := parallelEntries jobs evaluate
  let arr := entries.toArray
  have original := parallelEntries_eq jobs evaluate
  have length : arr.size = size := (congrArg List.length original).trans OfFn.Basic.length_ofFn
  refine ofFn (fun index => ?_)
  have bound : index.val < arr.size := length.symm ▸ index.isLt
  exact unpack (arr[index.val]'bound) index
    (congrArg Sigma.fst (parallelEntries_get jobs evaluate index bound))

/-- The whole joined dependent spine equals the original sequential materialization. -/
public theorem ofFnParallelWith_eq {size : Nat} {family : Fin size → Type u}
    (jobs : Nat) (evaluate : (index : Fin size) → family index) :
    ofFnParallelWith jobs evaluate = ofFn evaluate := by
  unfold ofFnParallelWith
  apply ofFn_congr
  intro index
  exact unpack_eq (parallelEntries_get jobs evaluate index _)

/-- Reading one original entry of a bounded parallel dependent vector recovers its exact evaluation. -/
public theorem ofFnParallelWith_get {size : Nat} {family : Fin size → Type u}
    (jobs : Nat) (evaluate : (index : Fin size) → family index) (index : Fin size) :
    (ofFnParallelWith jobs evaluate).get index = evaluate index := by
  rw [ofFnParallelWith_eq, ofFn_get]

/-- Materialize the original dependent vector using the default bound of sixteen independent jobs. -/
public def ofFnParallel {size : Nat} {family : Fin size → Type u}
    (evaluate : (index : Fin size) → family index) : DependentVector family :=
  ofFnParallelWith 16 evaluate

/-- The default joined dependent spine equals the original sequential materialization. -/
public theorem ofFnParallel_eq {size : Nat} {family : Fin size → Type u}
    (evaluate : (index : Fin size) → family index) : ofFnParallel evaluate = ofFn evaluate :=
  ofFnParallelWith_eq 16 evaluate

/-- Reading one original entry of the default parallel dependent vector recovers its exact evaluation. -/
public theorem ofFnParallel_get {size : Nat} {family : Fin size → Type u}
    (evaluate : (index : Fin size) → family index) (index : Fin size) :
    (ofFnParallel evaluate).get index = evaluate index :=
  ofFnParallelWith_get 16 evaluate index

end Purelib.Data.Vector.DependentVector
