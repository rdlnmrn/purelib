module

public import Purelib.Data.Vector.Basic
public import Purelib.Topology.Polygon.Stokes
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Data.Fin
import Purelib.Data.List.Deduplicate
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic

/-! # Index finite oriented faces by their original corner keys -/

namespace Purelib.Topology.Mesh

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.List
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Sewing

variable {Key : Type} {faces : Nat}

set_option genInjectivity false in
/-- The distinct vertex index of an ordered bank of original oriented corners.

The vertex list keeps actual original keys in first occurrence order.
Each cached indexed triangle retains the three original corner occurrences.
-/
public structure CornerIndex (original : Fin faces → Fin 3 → Key) where
  /-- Every distinct key from the original cyclic corner bank. -/
  keys : List Key
  /-- Different vertex indices identify different original keys. -/
  unique : keys.Nodup
  /-- The cached indexed faces in their original cyclic order. -/
  triangles : VectorData (OrientedTriangle keys.length) faces
  /-- Every indexed corner reads its actual original key. -/
  reads : ∀ face slot, keys.get (SewnPrimitiveFaces.corner (triangles.get face) slot) = original face slot
  /-- Every retained key has an original face and cyclic corner occurrence. -/
  occurs : ∀ vertex, ∃ face slot, keys.get vertex = original face slot

namespace CornerIndex

/-- The three entries of an indexed face preserve their original cyclic order. -/
private theorem corner_at {count : Nat} (slotAt : Fin 3 → Fin count) (slot : Fin 3) :
    SewnPrimitiveFaces.corner ⟨slotAt 0, slotAt 1, slotAt 2⟩ slot = slotAt slot := by
  have choices : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide +kernel
  rcases choices slot with rfl | rfl | rfl <;> rfl

/-- Index every original corner by its actual key and cache the resulting cyclic faces. -/
@[nospecialize] public def build [DecidableEq Key] (original : Fin faces → Fin 3 → Key) : CornerIndex original := by
  let occurrence (index : Fin (faces * 3)) := original (divNat index) (modNat index)
  let occurrences := List.ofFn occurrence
  let keys := Deduplicate.firstOccurrences occurrences
  have present (index : Fin (faces * 3)) : occurrence index ∈ keys :=
    (Deduplicate.mem_firstOccurrences _ occurrences).mpr (OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)
  let located (index : Fin (faces * 3)) : Fin keys.length :=
    Membership.indexOf (occurrence index) keys (present index)
  let position (face : Fin faces) (slot : Fin 3) := located (Fin.mkDivMod face slot)
  let indexed (face : Fin faces) : OrientedTriangle keys.length :=
    ⟨position face 0, position face 1, position face 2⟩
  refine ⟨keys, Deduplicate.firstOccurrences_nodup occurrences, vectorOfFn indexed, ?_, ?_⟩
  · intro face slot
    rw [vectorOfFn_apply]
    change keys.get (SewnPrimitiveFaces.corner ⟨position face 0, position face 1, position face 2⟩ slot) =
      original face slot
    rw [corner_at]
    let packed := Fin.mkDivMod face slot
    have exactKey := Membership.indexOf_getElem (occurrence packed) keys (present packed)
    change keys.get (position face slot) = occurrence packed at exactKey
    refine exactKey.trans ?_
    change original (divNat (Fin.mkDivMod face slot)) (modNat (Fin.mkDivMod face slot)) = original face slot
    rw [divNat_mkDivMod, modNat_mkDivMod]
  · intro vertex
    have retained : keys.get vertex ∈ keys := List.getElem_mem vertex.isLt
    have originalOccurrence := (Deduplicate.mem_firstOccurrences _ occurrences).mp retained
    obtain ⟨packed, same⟩ := OfFn.Basic.mem_ofFn.mp originalOccurrence
    exact ⟨divNat packed, modNat packed, same.symm⟩

end CornerIndex
end Purelib.Topology.Mesh
