module

public import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Fin.Cases
import Purelib.Data.List.Nodup
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original vertex and face corner enumerations

The exhaustive original checked vertex orders and row-major original face
orders enumerate the same corner occurrences exactly once. Their permutation
certificate transports finite corner sums without identifying equal global
vertices or asserting equality of the indexing functions.
-/

public section

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}

namespace Corner

/-- Enumerate each original face and cyclic corner position once in the retained row-major occurrence order. -/
@[expose] def enumeration (owner : Stokes.Triangulation vertexCount faceCount) : List (Corner owner) :=
  List.ofFn (fun index : Fin (faceCount * 3) => ofCode owner index)

/-- The original face-corner enumeration has no repeated original corner occurrence. -/
theorem enumeration_unique (owner : Stokes.Triangulation vertexCount faceCount) : (enumeration owner).Nodup := by
  apply OfFn.Nodup.nodup_ofFn_of_injective
  intro first second same
  have codes := congrArg code same
  rewrite [code_ofCode, code_ofCode] at codes
  exact codes

/-- Every original corner occurs in its actual original face-major enumeration. -/
theorem enumeration_mem (corner : Corner owner) : corner ∈ enumeration owner :=
  OfFn.Basic.mem_ofFn.mpr ⟨corner.code, corner.ofCode_code⟩

/-- Moving every original corner to its previous cyclic position permutes the same retained face-major bank.

The actual next-corner operation is its inverse on each original face.
Original occurrence uniqueness and exhaustive coding retain multiplicity
and all face/position owners, including repeated global vertex labels.
-/
theorem enumeration_previous (owner : Stokes.Triangulation vertexCount faceCount) :
    List.Perm ((enumeration owner).map previous) (enumeration owner) := by
  have injective : Function.Injective (previous (owner := owner)) := by
    intro first last same
    exact first.next_previous.symm.trans ((congrArg next same).trans last.next_previous)
  apply Permutation.of_nodup_mem_iff (Nodup.nodup_map_of_injective injective (enumeration_unique owner))
    (enumeration_unique owner)
  intro corner
  exact ⟨fun _ => corner.enumeration_mem,
    fun _ => Map.mem_map.mpr ⟨corner.next, corner.next.enumeration_mem, corner.previous_next⟩⟩

/-- Enumerate the actual original three cyclic positions of one retained original face. -/
@[expose] def faceEnumeration (owner : Stokes.Triangulation vertexCount faceCount) (face : Fin faceCount) :
    List (Corner owner) := List.ofFn (fun position : Fin 3 => ⟨face, position⟩)

/-- A selected original corner rotates its same nominal face occurrences into their actual cyclic order. -/
theorem faceEnumeration_cycle (corner : Corner owner) :
    List.Perm (faceEnumeration owner corner.face) [corner, corner.next, corner.previous] := by
  cases corner with
  | mk face position =>
      rcases Purelib.Data.Fin.Cases.three position with position | position | position <;> cases position
      · exact .refl _
      · exact Permutation.move_head (⟨face, 0⟩ : Corner owner) [⟨face, 1⟩, ⟨face, 2⟩] []
      · exact (Permutation.move_head (⟨face, 2⟩ : Corner owner) [⟨face, 0⟩, ⟨face, 1⟩] []).symm

/-- One original face's cyclic corner enumeration has no repeated original position. -/
theorem faceEnumeration_unique (face : Fin faceCount) : (faceEnumeration owner face).Nodup :=
  OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => congrArg Corner.position same)

/-- A retained original corner belongs to its own actual face's cyclic enumeration. -/
theorem faceEnumeration_mem (corner : Corner owner) : corner ∈ faceEnumeration owner corner.face :=
  OfFn.Basic.mem_ofFn.mpr ⟨corner.position, Corner.ext rfl rfl⟩

/-- Every actual member of one original face enumeration retains that same original face index. -/
theorem faceEnumeration_face (face : Fin faceCount) (corner : Corner owner)
    (member : corner ∈ faceEnumeration owner face) : corner.face = face := by
  rcases OfFn.Basic.mem_ofFn.mp member with ⟨position, same⟩
  exact congrArg Corner.face same.symm

/-- Enumerate the original faces and their actual three cyclic corners as retained consecutive face blocks. -/
@[expose] def faceBlocks (owner : Stokes.Triangulation vertexCount faceCount) : List (Corner owner) :=
  (List.ofFn fun face : Fin faceCount => face).flatMap (faceEnumeration owner)

/-- The actual original consecutive face blocks contain each original corner occurrence once. -/
theorem faceBlocks_unique (owner : Stokes.Triangulation vertexCount faceCount) : (faceBlocks owner).Nodup := by
  apply Nodup.flatMap (faceEnumeration owner) (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))
    (fun face _ => faceEnumeration_unique face)
  intro first _ second _ different corner firstMember secondMember
  exact different ((faceEnumeration_face first corner firstMember).symm.trans
    (faceEnumeration_face second corner secondMember))

/-- Every original corner occurs in its own retained actual consecutive face block. -/
theorem faceBlocks_mem (corner : Corner owner) : corner ∈ faceBlocks owner :=
  Flatten.mem_flatMap.mpr ⟨corner.face, OfFn.Basic.mem_ofFn.mpr ⟨corner.face, rfl⟩, corner.faceEnumeration_mem⟩

/-- Row-major original corner order retains a finite permutation into the actual original three-corner face blocks. -/
theorem enumeration_faceBlocks (owner : Stokes.Triangulation vertexCount faceCount) :
    List.Perm (enumeration owner) (faceBlocks owner) :=
  Permutation.of_nodup_mem_iff (enumeration_unique owner) (faceBlocks_unique owner)
    (fun corner => ⟨fun _ => corner.faceBlocks_mem, fun _ => corner.enumeration_mem⟩)

end Corner

namespace OccurrenceIncidence

/-- Concatenate the submitted original corner orders in bounded original vertex order. -/
@[expose] def vertexCorners (orders : Fin vertexCount → LinkOrder owner) : List (Corner owner) :=
  (List.ofFn fun vertex : Fin vertexCount => vertex).flatMap (fun vertex => (orders vertex).corners)

/-- Every original corner appears in its submitted link at its original vertex. -/
theorem vertexCorners_mem {checked : OccurrenceIncidence gluing} (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) (corner : Corner owner) :
    corner ∈ vertexCorners orders := by
  apply Flatten.mem_flatMap.mpr
  refine ⟨corner.vertex, OfFn.Basic.mem_ofFn.mpr ⟨corner.vertex, rfl⟩, ?_⟩
  have covered := (links corner.vertex).covered corner.code
  unfold LinkOrder.Covered at covered
  rewrite [Corner.ofCode_code] at covered
  exact covered rfl

/-- The concatenated original link orders contain no repeated corner occurrence. -/
theorem vertexCorners_unique {checked : OccurrenceIncidence gluing} (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) : (vertexCorners orders).Nodup := by
  apply Nodup.flatMap (fun vertex => (orders vertex).corners)
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))
    (fun vertex _ => (links vertex).unique)
  intro first _ second _ different corner firstMember secondMember
  have firstVertex := (links first).member_vertex corner firstMember
  have secondVertex := (links second).member_vertex corner secondMember
  exact different (firstVertex.symm.trans secondVertex)

/-- The submitted occurrence-link concatenation permutes the original face-corner enumeration. -/
theorem corner_permutation {checked : OccurrenceIncidence gluing} (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) :
    List.Perm (vertexCorners orders) (Corner.enumeration owner) :=
  Permutation.of_nodup_mem_iff (vertexCorners_unique orders links) (Corner.enumeration_unique owner)
    (fun corner => ⟨fun _ => corner.enumeration_mem, fun _ => vertexCorners_mem orders links corner⟩)

end OccurrenceIncidence

namespace Manifold

/-- Concatenate the same original checked vertex-link orders in original bounded vertex order. -/
@[expose] def vertexCorners (_surface : Manifold gluing orders) : List (Corner owner) :=
  OccurrenceIncidence.vertexCorners orders

/-- Every original corner occurs in its same original checked vertex's retained link order. -/
theorem vertexCorners_mem (surface : Manifold gluing orders) (corner : Corner owner) :
    corner ∈ surface.vertexCorners :=
  OccurrenceIncidence.vertexCorners_mem orders surface.links corner

/-- Original exhaustive vertex links have no repeated corner occurrences across their complete concatenation. -/
theorem vertexCorners_unique (surface : Manifold gluing orders) : surface.vertexCorners.Nodup :=
  OccurrenceIncidence.vertexCorners_unique orders surface.links

/-- The original vertex-link and face-major occurrence lists retain an exact finite permutation certificate. -/
theorem corner_permutation (surface : Manifold gluing orders) :
    List.Perm surface.vertexCorners (Corner.enumeration owner) :=
  OccurrenceIncidence.corner_permutation orders surface.links

end Manifold

set_option genInjectivity false in
/-- A corner enumeration cache retains both original orders and their checked occurrence permutation.

Vertex and face lists are each computed once. The source equations identify
the same original surface and face-corner banks, and the permutation preserves
every actual original corner occurrence with its parent and cyclic position. -/
structure CornerEnumeration (surface : Manifold gluing orders) where
  /-- The stored concatenation of the original vertex-link orders. -/
  vertices : List (Corner owner)
  /-- The stored vertex list uses those same original checked link orders. -/
  vertices_eq : vertices = surface.vertexCorners
  /-- The stored original face-major corner occurrence list. -/
  faces : List (Corner owner)
  /-- The stored face list is the original corner owner's exact enumeration. -/
  faces_eq : faces = Corner.enumeration owner
  /-- The two stored original occurrence orders have their exact finite permutation certificate. -/
  ordering : List.Perm vertices faces

constructive_injectivity CornerEnumeration

namespace CornerEnumeration

universe u

/-- Materialize both original corner orders once and retain their actual checked finite interchange certificate. -/
@[expose] def ofManifold (surface : Manifold gluing orders) : CornerEnumeration surface :=
  let vertices := surface.vertexCorners
  let faces := Corner.enumeration owner
  ⟨vertices, rfl, faces, rfl, surface.corner_permutation⟩

/-- Adopt an original corner code at the retained face-major occurrence bank.

The enumeration equation transports the finite bound. The original corner's
code supplies the index without constructing the enumerated list again. -/
def faceIndex {surface : Manifold gluing orders} (enumeration : CornerEnumeration surface)
    (corner : Corner owner) : Fin enumeration.faces.length :=
  have count : faceCount * 3 = enumeration.faces.length :=
    (OfFn.Basic.length_ofFn (function := Corner.ofCode owner)).symm.trans
      (congrArg List.length enumeration.faces_eq).symm
  Fin.cast count corner.code

/-- The adopted face-major index retains the original corner's numeric code. -/
theorem faceIndex_val {surface : Manifold gluing orders} (enumeration : CornerEnumeration surface)
    (corner : Corner owner) : (enumeration.faceIndex corner).val = corner.code.val := by
  dsimp only [faceIndex]
  rfl

/-- The retained face-major list reads the original corner at its adopted code. -/
theorem face_get {surface : Manifold gluing orders} (enumeration : CornerEnumeration surface)
    (corner : Corner owner) :
    enumeration.faces[(enumeration.faceIndex corner).val]'(enumeration.faceIndex corner).isLt = corner := by
  have retained := getElem_congr enumeration.faces_eq (Eq.refl corner.code.val)
    (enumeration.faceIndex corner).isLt
  have bounded : corner.code.val < (Corner.enumeration owner).length :=
    Eq.ndrec (motive := fun size => corner.code.val < size) (enumeration.faceIndex corner).isLt
      (congrArg List.length enumeration.faces_eq)
  have original := OfFn.Basic.getElem_ofFn (Corner.ofCode owner) corner.code bounded
  exact retained.trans (original.trans corner.ofCode_code)

/-- Adopt the original source entry mapped to a supplied corner of the retained face enumeration.

The source list and its complete map equation stay supplied. The generic
index and readback laws identify the same original corner without expanding
any particular surface or reconstructing its occurrence bank. -/
def getOfMap {Entry : Type u} {surface : Manifold gluing orders}
    (enumeration : CornerEnumeration surface) (entries : List Entry) (read : Entry → Corner owner)
    (original : entries.map read = enumeration.faces) (corner : Corner owner) :
    {entry : Entry // read entry = corner} :=
  let retained := Map.getOfMap entries read enumeration.faces original (enumeration.faceIndex corner)
  ⟨retained.val, retained.property.trans (enumeration.face_get corner)⟩

/-- The original corner-code adopter returns a retained entry from its same supplied mapped cache bank. -/
theorem getOfMap_mem {Entry : Type u} {surface : Manifold gluing orders}
    (enumeration : CornerEnumeration surface) (entries : List Entry) (read : Entry → Corner owner)
    (original : entries.map read = enumeration.faces) (corner : Corner owner) :
    (enumeration.getOfMap entries read original corner).val ∈ entries :=
  Map.getOfMap_mem entries read enumeration.faces original (enumeration.faceIndex corner)

/-- Previous cyclic corners permute the same retained original face-occurrence bank.

The stored face equation identifies its original row-major corner codes.
The original cyclic predecessor permutation then preserves every actual
face and position, without replacing the retained enumeration.
-/
theorem previous_permutation {surface : Manifold gluing orders}
    (enumeration : CornerEnumeration surface) :
    List.Perm (enumeration.faces.map Corner.previous) enumeration.faces := by
  have mapped := congrArg (List.map Corner.previous) enumeration.faces_eq
  exact mapped.symm ▸ (enumeration.faces_eq.symm ▸ Corner.enumeration_previous owner)

end CornerEnumeration

end Purelib.Topology.Surface.Triangulation
