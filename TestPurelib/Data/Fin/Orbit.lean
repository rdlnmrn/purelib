module

import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Fin.Bijection.Decomposition.Complete
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Cache
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Data.Fin.Cyclic.Bijection
meta import Purelib.Data.Fin.Bijection.Orbit
meta import Purelib.Data.Fin.Bijection.Decomposition.Complete
meta import Purelib.Data.Fin.Bijection.Basic
meta import Purelib.Data.Fin.Bijection.Transposition
meta import Purelib.Data.Fin.Cyclic.Bijection

/-! First-return orbits retain the actual ordered labels of fixed points,
proper components and full cycles. Execution stops at the first return,
including fixed points in a large displayed carrier.
-/

namespace TestPurelib.Data.Fin.Orbit

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Cyclic

/-- Identity has a singleton first return at every original starting label. -/
private theorem identity_length (base : Fin 5) :
    (Bijection.Orbit.ofPermutation (Bijection.identity 5) base).labels.length = 1 := by
  let orbit := Bijection.Orbit.ofPermutation (Bijection.identity 5) base
  exact Nat.le_antisymm (orbit.length_le_of_return 1 (Nat.succ_pos 0) rfl) orbit.labels_positive

/-- Every starting label in the six-cycle has the same full first-return length. -/
private theorem six_cycle_length (base : Fin 6) :
    (Bijection.Orbit.ofPermutation (Successor.bijection (Nat.succ_pos 5)) base).labels.length = 6 :=
  Bijection.Orbit.length_eq_of_singleCycle _ (Successor.bijection_isSingleCycle _)

/-- Stored labels follow the actual map and stop at its first return in each component. -/
private meta def checkOrbits : IO Unit := do
  let fixed := Bijection.Orbit.ofPermutation (Bijection.identity 100000) 7
  unless fixed.labels.map Fin.val = [7] do
    throw (IO.userError "the large-carrier fixed point did not stop at its first return")
  let matching := Bijection.Transposition.transposition (0 : Fin 3) 1
  let paired := Bijection.Orbit.ofPermutation matching 0
  unless paired.labels.map Fin.val = [0, 1] do
    throw (IO.userError "the transposition did not retain its ordered two-label component")
  let separate := Bijection.Orbit.ofPermutation matching 2
  unless separate.labels.map Fin.val = [2] do
    throw (IO.userError "the transposition included another component in its fixed-point orbit")
  let rotated := Bijection.Orbit.ofPermutation (Successor.bijection (Nat.succ_pos 5)) 4
  unless rotated.labels.map Fin.val = [4, 5, 0, 1, 2, 3] do
    throw (IO.userError "the full cyclic orbit lost its original base or forward order")

#eval checkOrbits

/-- Complete decompositions retain empty carriers, separate components and their exact original orbit orders. -/
private meta def checkDecompositions : IO Unit := do
  let empty := Bijection.CompleteDecomposition.ofBijection (Bijection.identity 0)
  unless empty.components.isEmpty && empty.labels.isEmpty do
    throw (IO.userError "the empty carrier acquired a return component")
  let fixed := Bijection.CompleteDecomposition.ofBijection (Bijection.identity 4)
  unless fixed.components.map (fun component => component.2.labels.map Fin.val) = [[0], [1], [2], [3]] do
    throw (IO.userError "the identity decomposition lost or repeated an original fixed-point component")
  let paired := Bijection.CompleteDecomposition.ofBijection (Bijection.Transposition.transposition (0 : Fin 3) 1)
  unless paired.components.map (fun component => component.2.labels.map Fin.val) = [[1, 0], [2]] do
    throw (IO.userError "the transposition decomposition lost its separate components or their forward order")
  unless paired.labels.map Fin.val = [1, 0, 2] do
    throw (IO.userError "the transposition cache disagrees with its original component concatenation")
  let cyclic := Bijection.CompleteDecomposition.ofBijection (Successor.bijection (Nat.succ_pos 5))
  unless cyclic.components.map (fun component => component.2.labels.map Fin.val) = [[5, 0, 1, 2, 3, 4]] do
    throw (IO.userError "a full return cycle was split or its retained forward order changed")

#eval checkDecompositions

/-- Retain the actual five-cycle as the reference index owner for finite inverse completion. -/
private def cacheReference : Bijection 5 5 := Successor.bijection (by decide)

/-- Complete the inverse-cycle map against that same original reference and cache every index.

The map is the reference's actual backward direction, not its identity.
Its original reverse bijection proves injectivity; bounded completion then
retains both original finite maps and their full vector tables.
-/
private def inverseCompleted := Bijection.prepareInjectiveValues cacheReference cacheReference.backward
  cacheReference.reverse.forward_injective

/-- Recover the two original bounded maps using only the completed stored vectors. -/
private def inverseCached : Bijection 5 5 := inverseCompleted.2.val.toBijection inverseCompleted.1

/-- Every cached forward value is the actual original five-cycle predecessor. -/
private theorem inverse_cached_forward (index : Fin 5) :
    inverseCached.forward index = cacheReference.backward index :=
  (Bijection.Values.toBijection_forward inverseCompleted.1 inverseCompleted.2.val index).trans
    ((inverseCompleted.2.val.forward_eq index).trans (inverseCompleted.2.property index))

/-- Every cached backward value is the actual original five-cycle successor.

The forward readback and the two retained inverse laws determine the
original bounded input pointwise, without equating functions or deciding
the complete prepared cache.
-/
private theorem inverse_cached_backward (index : Fin 5) :
    inverseCached.backward index = cacheReference.forward index :=
  inverseCached.forward_injective ((inverseCached.forward_backward index).trans
    ((inverse_cached_forward (cacheReference.forward index)).trans
      (cacheReference.backward_forward index)).symm)

/-- Both cached directions retain their actual two-sided inverse laws at every original label. -/
private theorem inverse_cached_roundtrips (index : Fin 5) :
    inverseCached.backward (inverseCached.forward index) = index ∧
      inverseCached.forward (inverseCached.backward index) = index :=
  ⟨inverseCached.backward_forward index, inverseCached.forward_backward index⟩

/-- The completed map genuinely wraps zero to four and its inverse returns four to zero.

Original cyclic scalar readbacks supply these nonidentity values after
cache readback. No whole bijection, root bank or function is kernel-decided.
-/
private theorem inverse_cached_wrap :
    inverseCached.forward (0 : Fin 5) = 4 ∧ inverseCached.backward (4 : Fin 5) = 0 :=
  ⟨(inverse_cached_forward 0).trans (Predecessor.cyclicPredecessor_zero (by decide)),
    (inverse_cached_backward 4).trans (Successor.cyclicSuccessor_last (by decide))⟩

end TestPurelib.Data.Fin.Orbit
