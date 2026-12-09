module

public import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.Family
import Purelib.Data.Fin.Family
import Purelib.Data.Vector.Basic
import Purelib.Data.List.Append
import Purelib.Data.List.OfFn.Basic

/-!
# Appending retained triangulations

The two supplied face counts and original meshes feed the existing finite
assembly operation. Both bounded face blocks and complete signed edge lists
retain their original order, with no additional cancellation.
-/

namespace Purelib.Topology.Polygon.Stokes.Triangulation

open Purelib.Data
open Purelib.Data.List

variable {vertexCount : Nat}

/-- Transporting a face-count bound keeps the same complete signed internal representatives. -/
public theorem cast_internalEdges {first last : Nat} (same : first = last)
    (triangulation : Triangulation vertexCount first) :
    (Eq.ndrec (motive := fun count => Triangulation vertexCount count) triangulation same).internalEdges =
      triangulation.internalEdges := by
  cases same
  rfl

/-- The two original blocks read their supplied retained face counts. -/
private def blockSizes (firstCount lastCount : Nat) : Nat → Nat
  | 0 => firstCount
  | _ + 1 => lastCount

/-- The original two supplied counts sum to their exact assembly-family total. -/
private theorem blockTotal (firstCount lastCount : Nat) :
    firstCount + lastCount = Fin.Family.total 2 (blockSizes firstCount lastCount) := by
  change firstCount + lastCount = firstCount + (lastCount + 0)
  rewrite [Nat.add_zero]
  rfl

/-- Each original block contains its same retained mesh, indexed by the supplied face count. -/
@[inline] private def blockMeshes (firstCount lastCount : Nat)
    (first : Triangulation vertexCount firstCount) (last : Triangulation vertexCount lastCount)
    (family : Fin 2) : Triangulation vertexCount (blockSizes firstCount lastCount family.val) :=
  match family.val with
  | 0 => first
  | _ + 1 => last

/-- Materialize two original face blocks once and retain their same structural vector with the joined mesh.

The two supplied counts size one table in the original append order.
The original family assembly consumes that SAME vector; its face
readback is retained alongside the complete joined triangulation.
-/
public def prepareAppend (firstCount lastCount : Nat)
    (first : Triangulation vertexCount firstCount) (last : Triangulation vertexCount lastCount) :
    (faces : Data.Vector (OrientedTriangle vertexCount) (firstCount + lastCount)) ×
      {joined : Triangulation vertexCount (firstCount + lastCount) //
        ∀ index, joined.faces index = faces index} :=
  let firstSize := firstCount
  let lastSize := lastCount
  let total := firstSize + lastSize
  let sizes := blockSizes firstSize lastSize
  let cells := blockMeshes firstSize lastSize first last
  let original := fun index : Fin total =>
    let decoded := Fin.Family.decode 2 sizes (Fin.cast (blockTotal firstSize lastSize) index)
    (cells decoded.1).faces decoded.2
  let faces := Vector.Basic.vectorOfFn original
  let joined := assembleWithFaces 2 sizes total (blockTotal firstSize lastSize) cells faces
    (fun index => Vector.Basic.vectorOfFn_apply original index)
  ⟨faces, ⟨joined, fun index => assembleWithFaces_faces 2 sizes total
    (blockTotal firstSize lastSize) cells faces (fun point => Vector.Basic.vectorOfFn_apply original point) index⟩⟩

/-- Append two retained original triangulations in their original face and occurrence orders.

The supplied counts are retained before the existing assembly callbacks
read either original mesh. The first block precedes the second block;
boundary and internal-edge lists concatenate without cancellation.
-/
public def append (firstCount lastCount : Nat)
    (first : Triangulation vertexCount firstCount) (last : Triangulation vertexCount lastCount) :
    Triangulation vertexCount (firstCount + lastCount) :=
  (prepareAppend firstCount lastCount first last).2.val

/-- The cache-returning preparation retains precisely the original default appended mesh. -/
public theorem prepareAppend_mesh (firstCount lastCount : Nat)
    (first : Triangulation vertexCount firstCount) (last : Triangulation vertexCount lastCount) :
    (prepareAppend firstCount lastCount first last).2.val = append firstCount lastCount first last := by
  rfl

/-- The cache-returning preparation's joined mesh reads the same supplied structural face vector. -/
public theorem prepareAppend_faces (firstCount lastCount : Nat)
    (first : Triangulation vertexCount firstCount) (last : Triangulation vertexCount lastCount)
    (index : Fin (firstCount + lastCount)) :
    (prepareAppend firstCount lastCount first last).2.val.faces index =
      (prepareAppend firstCount lastCount first last).1 index :=
  (prepareAppend firstCount lastCount first last).2.property index

/-- The first appended block reads the same original bounded face at its unchanged finite value. -/
public theorem append_left (firstCount lastCount : Nat)
    (first : Triangulation vertexCount firstCount) (last : Triangulation vertexCount lastCount)
    (index : Fin firstCount) :
    (append firstCount lastCount first last).faces (Fin.castAdd lastCount index) = first.faces index := by
  have encoded : Fin.cast (blockTotal firstCount lastCount).symm
      (Fin.Family.encode 2 (blockSizes firstCount lastCount) ⟨(0 : Fin 2), index⟩) =
        Fin.castAdd lastCount index := by
    apply Fin.ext
    rfl
  exact (congrArg (append firstCount lastCount first last).faces encoded.symm).trans
    (assemble_encode 2 (blockSizes firstCount lastCount) (firstCount + lastCount)
      (blockTotal firstCount lastCount) (blockMeshes firstCount lastCount first last) 0 index)

/-- The second appended block reads the same original bounded face shifted by the retained first count. -/
public theorem append_right (firstCount lastCount : Nat)
    (first : Triangulation vertexCount firstCount) (last : Triangulation vertexCount lastCount)
    (index : Fin lastCount) :
    (append firstCount lastCount first last).faces (Fin.natAdd firstCount index) = last.faces index := by
  have encoded : Fin.cast (blockTotal firstCount lastCount).symm
      (Fin.Family.encode 2 (blockSizes firstCount lastCount) ⟨(1 : Fin 2), index⟩) =
        Fin.natAdd firstCount index := by
    apply Fin.ext
    rfl
  exact (congrArg (append firstCount lastCount first last).faces encoded.symm).trans
    (assemble_encode 2 (blockSizes firstCount lastCount) (firstCount + lastCount)
      (blockTotal firstCount lastCount) (blockMeshes firstCount lastCount first last) 1 index)

/-- The appended boundary is the complete first boundary followed by the same complete second boundary. -/
public theorem append_boundary (firstCount lastCount : Nat)
    (first : Triangulation vertexCount firstCount) (last : Triangulation vertexCount lastCount) :
    (append firstCount lastCount first last).boundary = first.boundary ++ last.boundary := by
  apply (assemble_boundary 2 (blockSizes firstCount lastCount) (firstCount + lastCount)
    (blockTotal firstCount lastCount) (blockMeshes firstCount lastCount first last)).trans
  rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, List.ofFn_zero]
  change first.boundary ++ (last.boundary ++ []) = first.boundary ++ last.boundary
  rewrite [Append.append_nil]
  rfl

/-- Appending retains the complete original internal representatives in the same two-block order. -/
public theorem append_internalEdges (firstCount lastCount : Nat)
    (first : Triangulation vertexCount firstCount) (last : Triangulation vertexCount lastCount) :
    (append firstCount lastCount first last).internalEdges = first.internalEdges ++ last.internalEdges := by
  apply (assemble_internalEdges 2 (blockSizes firstCount lastCount) (firstCount + lastCount)
    (blockTotal firstCount lastCount) (blockMeshes firstCount lastCount first last)).trans
  rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, List.ofFn_zero]
  change first.internalEdges ++ (last.internalEdges ++ []) = first.internalEdges ++ last.internalEdges
  rewrite [Append.append_nil]
  rfl

end Purelib.Topology.Polygon.Stokes.Triangulation
