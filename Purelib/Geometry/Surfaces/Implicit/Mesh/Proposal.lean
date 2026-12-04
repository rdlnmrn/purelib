module

public import Purelib.Geometry.Surfaces.Implicit.Mesh
import Purelib.Data.List.Deduplicate
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
-- Read the original three cases of the cyclic corner selector.
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # Indexed mesh proposals from original cyclic edge-root occurrences -/

namespace Purelib.Geometry.Surfaces.Implicit.MeshProposal

open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

variable {ambientCount faceCount : Nat} {values : Fin ambientCount → Rational}

/-- Identifying the retained roots identifies each of their original endpoints. -/
private theorem sameKey_of_eq {left right : EdgeRoot values} (equal : left = right) : SameKey left right := by
  cases equal
  exact ⟨rfl, rfl⟩

/-- Decide original edge-key equality using the same endpoints as the mesh checker. -/
local instance edgeRootDecidableEq : DecidableEq (EdgeRoot values) := fun left right =>
  if equal : left.val.start = right.val.start ∧ left.val.finish = right.val.finish then
    isTrue (sameKey_eq equal)
  else
    isFalse (fun same => equal (sameKey_of_eq same))

/-- Putting three indices in cyclic order preserves all three original corner readings. -/
private theorem indexedCorner {count : Nat} (atCorner : Fin 3 → Fin count) (slot : Fin 3) :
    SewnPrimitiveFaces.corner ⟨atCorner 0, atCorner 1, atCorner 2⟩ slot = atCorner slot := by
  have casesOfSlot : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2 := by decide +kernel
  rcases casesOfSlot slot with equal | equal | equal <;> cases equal <;> rfl

/-- Retain a unique bank and exact indexed faces, together with the checked original occurrences. -/
private def sourceProposal (source : Fin faceCount → Fin 3 → EdgeRoot values) :
    { proposal : MeshProposal source // (∀ first last, proposal.Separates first last) ∧
      (∀ face slot, proposal.Matches face slot) ∧
      (∀ vertex, ∃ face slot, proposal.keys vertex = source face slot) } := by
  let occurrence (packed : Fin (faceCount * 3)) := source (divNat packed) (modNat packed)
  let original := List.ofFn occurrence
  let word := Deduplicate.firstOccurrences original
  have present (packed : Fin (faceCount * 3)) : occurrence packed ∈ word :=
    (Deduplicate.mem_firstOccurrences _ original).mpr (OfFn.Basic.mem_ofFn.mpr ⟨packed, rfl⟩)
  let locate (packed : Fin (faceCount * 3)) : Fin word.length :=
    Membership.indexOf (occurrence packed) word (present packed)
  let corner (face : Fin faceCount) (slot : Fin 3) := locate (Fin.mkDivMod face slot)
  let faceAt (face : Fin faceCount) : Stokes.OrientedTriangle word.length :=
    ⟨corner face 0, corner face 1, corner face 2⟩
  let table := vectorOfFn faceAt
  let proposal : MeshProposal source := ⟨word.length, (fun index => word[index.val]'index.isLt), table.get⟩
  refine ⟨proposal, ?_, ?_, ?_⟩
  · intro first last same
    apply Fin.ext
    exact Nodup.getElem_index_injective (Deduplicate.firstOccurrences_nodup original)
      first.isLt last.isLt (sameKey_eq same)
  · intro face slot
    apply sameKey_of_eq
    let packed := Fin.mkDivMod face slot
    have corner_eq : SewnPrimitiveFaces.corner (table.get face) slot = locate packed := by
      rw [show table.get face = faceAt face from vectorOfFn_apply faceAt face]
      exact indexedCorner (corner face) slot
    change proposal.keys (SewnPrimitiveFaces.corner (table.get face) slot) = source face slot
    rw [corner_eq]
    change word[(locate packed).val]'(locate packed).isLt = source face slot
    refine (Membership.indexOf_getElem (occurrence packed) word (present packed)).trans ?_
    change source (divNat packed) (modNat packed) = source face slot
    rw [show packed = Fin.mkDivMod face slot from rfl, divNat_mkDivMod, modNat_mkDivMod]
  · intro vertex
    have member : proposal.keys vertex ∈ word := List.getElem_mem vertex.isLt
    have inOriginal := (Deduplicate.mem_firstOccurrences _ original).mp member
    obtain ⟨packed, same⟩ := OfFn.Basic.mem_ofFn.mp inOriginal
    exact ⟨divNat packed, modNat packed, same.symm⟩

/-- Build the original mesh proposal from the cyclic edge keys in face-major order.

The first occurrence of each ambient edge supplies one vertex index.
The cached indices give each original face its original cyclic triple.
The existing preparation checks the resulting incidence and vertex links.
-/
public def ofSource (source : Fin faceCount → Fin 3 → EdgeRoot values) : MeshProposal source :=
  (sourceProposal source).val

/-- Equal original edge keys identify the same generated mesh vertex. -/
public theorem ofSource_separates (source : Fin faceCount → Fin 3 → EdgeRoot values)
    (first last : Fin (ofSource source).vertexCount) : (ofSource source).Separates first last :=
  (sourceProposal source).property.1 first last

/-- Each generated indexed corner has exactly its original cyclic edge key. -/
public theorem ofSource_matches (source : Fin faceCount → Fin 3 → EdgeRoot values)
    (face : Fin faceCount) (slot : Fin 3) : (ofSource source).Matches face slot :=
  (sourceProposal source).property.2.1 face slot

/-- Each generated vertex retains the key of an actual original face corner. -/
public theorem ofSource_key_origin (source : Fin faceCount → Fin 3 → EdgeRoot values)
    (vertex : Fin (ofSource source).vertexCount) :
    ∃ face slot, (ofSource source).keys vertex = source face slot :=
  (sourceProposal source).property.2.2 vertex

/-- Sew the exact generated face bank, reusing its checked original corner indices.

The face-major source enumeration already proves key uniqueness and exact
corner readback. The same proposal proceeds to closedness, incidence and
vertex-link checks with those original certificates.
-/
public def prepareSource (source : Fin faceCount → Fin 3 → EdgeRoot values) :
    Preparation (ofSource source) :=
  let retained := sourceProposal source
  retained.val.prepareWithKeys retained.property.1 retained.property.2.1

end Purelib.Geometry.Surfaces.Implicit.MeshProposal
