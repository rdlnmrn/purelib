module

public import Purelib.Topology.Polygon.Stokes.ActiveVertices
import Purelib.Data.Fin
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation

/-! # Active count for a face attachment using a contiguous block of new labels -/

public section

namespace Purelib.Topology.Polygon.Stokes.Triangulation.ActiveVertices

open Purelib.Data.List

/-- The active count grows by the size of a fully used disjoint added block.

The original labels remain active at exactly their original prefix indices.
Every added label belongs to the actual face incidence of the target.
-/
theorem count_add_of_inclusion {original added sourceFaces targetFaces : Nat}
    {source : Triangulation original sourceFaces} {target : Triangulation (original + added) targetFaces}
    (before : source.ActiveVertices) (after : target.ActiveVertices)
    (shared : ∀ vertex : Fin original, Fin.castAdd added vertex ∈ after.labels ↔ vertex ∈ before.labels)
    (new : ∀ vertex : Fin added, Fin.natAdd original vertex ∈ after.labels) :
    after.labels.length = before.labels.length + added := by
  let lift := fun vertex : Fin original => Fin.castAdd added vertex
  let add := fun vertex : Fin added => Fin.natAdd original vertex
  let oldLabels := before.labels.map lift
  let fresh := List.ofFn add
  have liftInjective : Function.Injective lift := fun _ _ same =>
    Fin.ext (congrArg (fun index : Fin (original + added) => index.val) same)
  have addInjective : Function.Injective add :=
    fun _ _ same => Fin.ext
      (Nat.add_left_cancel (congrArg (fun index : Fin (original + added) => index.val) same))
  have distinct : (oldLabels ++ fresh).Nodup := by
    apply Nodup.nodup_append (Nodup.nodup_map_of_injective liftInjective before.distinct)
      (OfFn.Nodup.nodup_ofFn_of_injective addInjective)
    intro l hl r hr same
    obtain ⟨i, _, readL⟩ := Map.mem_map.mp hl
    obtain ⟨j, readR⟩ := OfFn.Basic.mem_ofFn.mp hr
    have value : i.val = original + j.val := congrArg Fin.val (readL.trans (same.trans readR.symm))
    exact (Nat.not_lt_of_ge ((Nat.le_add_right original j.val).trans_eq value.symm)) i.isLt
  have cover (vertex : Fin (original + added)) : vertex ∈ after.labels ↔ vertex ∈ oldLabels ++ fresh := by
    constructor
    · intro member
      rcases Purelib.Data.Fin.addCases_split vertex with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Membership.mem_append.mpr (.inl (Map.mem_map.mpr ⟨i, (shared i).mp member, rfl⟩))
      · exact Membership.mem_append.mpr (.inr (OfFn.Basic.mem_ofFn.mpr ⟨j, rfl⟩))
    · intro member
      rcases Membership.mem_append.mp member with member | member
      · obtain ⟨i, inside, rfl⟩ := Map.mem_map.mp member
        exact (shared i).mpr inside
      · obtain ⟨j, rfl⟩ := OfFn.Basic.mem_ofFn.mp member
        exact new j
  have reordering := Permutation.of_nodup_mem_iff after.distinct distinct cover
  exact (Permutation.length_eq reordering).trans ((Append.length_append oldLabels fresh).trans
    (congrArg₂ Nat.add (Map.length_map lift before.labels) (OfFn.Basic.length_ofFn (function := add))))

end Purelib.Topology.Polygon.Stokes.Triangulation.ActiveVertices
