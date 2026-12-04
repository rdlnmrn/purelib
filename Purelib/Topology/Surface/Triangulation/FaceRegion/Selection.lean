module

public import Purelib.Topology.Surface.Triangulation.FaceRegion
import Purelib.Data.Fin
import Purelib.Data.List.Deduplicate
import Purelib.Data.List.Filter
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # Extract a compact actual triangulation from a decidable original face selection -/

namespace Purelib.Topology.Surface.Triangulation.RegionProposal

open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod mkDivMod_divNat_modNat)
open Purelib.Data.List
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Polygon.Stokes (Triangulation OrientedTriangle)
open Purelib.Topology.Surface.Sewing

variable {vertices faces : Nat} {owner : Triangulation vertices faces}

set_option genInjectivity false in
/-- The compact original face selection keeps the actual compact region and its full certificates. -/
public structure Selection (owner : Triangulation vertices faces) (member : Fin faces → Prop) where
  /-- Number of actual vertices used by the selected original faces. -/
  vertexCount : Nat
  /-- Number of selected original faces. -/
  faceCount : Nat
  /-- The resulting compact original labeling and triangle bank. -/
  proposal : RegionProposal owner vertexCount faceCount
  /-- The exact interpretation of the selected region and its actual derived incidence. -/
  accepted : proposal.Accepted member

/-- The three entries of a local oriented triangle retain their original cyclic reading positions. -/
private theorem corner_at {n : Nat} (vertex : Fin 3 → Fin n) (position : Fin 3) :
    SewnPrimitiveFaces.corner ⟨vertex 0, vertex 1, vertex 2⟩ position = vertex position := by
  have choices : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2 := by decide +kernel
  rcases choices position with rfl | rfl | rfl <;> rfl

/-- Automatically extract exactly the selected original faces using their first occurring vertices.

The original ordered face filter retains all and only the selected
facets. The vertex scan carries exact proofs of usage, distinctness and
readback, and the extracted incidence is computed once from its own faces.
-/
private def selectUsing (owner : Triangulation vertices faces) (member : Fin faces → Prop)
    (test : Fin faces → Bool) (correct : ∀ index, test index = true ↔ member index) :
    Selection owner member := by
  let all := List.ofFn (fun index : Fin faces => index)
  let retained := all.filter test
  let faceAt (index : Fin retained.length) := retained.get index
  let original (packed : Fin (retained.length * 3)) :=
    SewnPrimitiveFaces.corner (owner.faces (faceAt (divNat packed))) (modNat packed)
  let occurrences := List.ofFn original
  let labels := Deduplicate.firstOccurrences occurrences
  have present (packed : Fin (retained.length * 3)) : original packed ∈ labels :=
    (Deduplicate.mem_firstOccurrences _ occurrences).mpr (OfFn.Basic.mem_ofFn.mpr ⟨packed, rfl⟩)
  let locate (packed : Fin (retained.length * 3)) : Fin labels.length :=
    Membership.indexOf (original packed) labels (present packed)
  let atCorner (face : Fin retained.length) (slot : Fin 3) := locate (Fin.mkDivMod face slot)
  let triangles (face : Fin retained.length) : OrientedTriangle labels.length :=
    ⟨atCorner face 0, atCorner face 1, atCorner face 2⟩
  let proposal : RegionProposal owner labels.length retained.length := ⟨labels.get, faceAt, triangles⟩
  refine ⟨labels.length, retained.length, proposal, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, EdgeCancellation.triangulateFaces triangles, rfl⟩
  · intro first last same
    apply Fin.ext
    exact Nodup.getElem_index_injective (Deduplicate.firstOccurrences_nodup occurrences)
      first.isLt last.isLt same
  · intro first last same
    apply Fin.ext
    have distinct : all.Nodup := OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal)
    exact Nodup.getElem_index_injective (Filter.pairwise_filter _ distinct) first.isLt last.isLt same
  · intro index
    exact (correct _).mp (Filter.mem_filter.mp (List.getElem_mem index.isLt)).2
  · intro face slot
    change labels.get (SewnPrimitiveFaces.corner (triangles face) slot) = _
    rw [show SewnPrimitiveFaces.corner (triangles face) slot = atCorner face slot from
      corner_at (atCorner face) slot]
    have actual := Membership.indexOf_getElem (original (Fin.mkDivMod face slot)) labels
      (present (Fin.mkDivMod face slot))
    change labels.get (atCorner face slot) = _ at actual
    apply actual.trans
    unfold original
    rw [divNat_mkDivMod, modNat_mkDivMod]
  · intro index selected
    have included : index ∈ retained :=
      Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, (correct index).mpr selected⟩
    exact ⟨Membership.indexOf index retained included, Membership.indexOf_getElem index retained included⟩
  · intro vertex
    have included := (Deduplicate.mem_firstOccurrences _ occurrences).mp (List.getElem_mem vertex.isLt)
    obtain ⟨packed, same⟩ := OfFn.Basic.mem_ofFn.mp included
    refine ⟨divNat packed, modNat packed, ?_⟩
    apply Fin.ext
    apply Nodup.getElem_index_injective (Deduplicate.firstOccurrences_nodup occurrences)
    change labels.get (SewnPrimitiveFaces.corner (triangles (divNat packed)) (modNat packed)) = labels.get vertex
    rw [show SewnPrimitiveFaces.corner (triangles (divNat packed)) (modNat packed) =
      atCorner (divNat packed) (modNat packed) from corner_at _ _]
    have actual := Membership.indexOf_getElem (original (Fin.mkDivMod (divNat packed) (modNat packed)))
      labels (present (Fin.mkDivMod (divNat packed) (modNat packed)))
    exact actual.trans ((congrArg original (mkDivMod_divNat_modNat packed)).trans same)

/-- Extract all selected original faces using the actual supplied membership decision. -/
public def select (owner : Triangulation vertices faces) (member : Fin faces → Prop)
    [DecidablePred member] : Selection owner member :=
  selectUsing owner member (fun index => decide (member index))
    (fun _ => ⟨of_decide_eq_true, decide_eq_true⟩)

end Purelib.Topology.Surface.Triangulation.RegionProposal
