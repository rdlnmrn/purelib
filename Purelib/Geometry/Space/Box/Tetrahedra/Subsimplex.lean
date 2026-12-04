module

public import Purelib.Geometry.Space.Box.Tetrahedra
public import Purelib.Geometry.Space.Tetrahedron.Subsimplex
import Purelib.Data.Fin.Check

/-! # Check containment of actual box tetrahedra before restricting their affine sections -/

namespace Purelib.Geometry.Space.Box

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Tetrahedron (Subsimplex)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Read the fine tetrahedron's exact vertex as the original three geometric coordinates. -/
@[expose] public def tetrahedronVertexCoordinates (box : Box) (index : Fin 6) (vertex : Fin 4) :
    Fin 3 → Rational :=
  fun axis => box.tetrahedronCoordinate index axis vertex

/-- The exact scalar coordinates assemble the same original vertex. -/
public theorem tetrahedronVertexCoordinates_read (box : Box) (index : Fin 6) (vertex : Fin 4) :
    let point := box.tetrahedronVertexCoordinates index vertex
    (⟨point 0, point 1, point 2⟩ : Vector3 Rational) = box.tetrahedronVertices index vertex :=
  (box.tetrahedronVertices_eq index vertex).symm

set_option genInjectivity false in
/-- The scanned smaller tetrahedron is contained or gives the original failing vertex and weight slot. -/
public inductive SubsimplexCheck (parent child : Box) (parentIndex childIndex : Fin 6) where
  /-- The indicated exact original smaller vertex fails this original parent coordinate test. -/
  | outside (vertex slot : Fin 4)
      (missing : ¬ 0 ≤
        parent.tetrahedronWeights parentIndex (child.tetrahedronVertexCoordinates childIndex vertex) slot)
  /-- The original smaller simplex retains all four of its actual geometric parent coordinates. -/
  | contained (saved : Subsimplex (parent.tetrahedronVertices parentIndex) (child.tetrahedronVertices childIndex))

/-- Find the actual parent coordinate rows without assuming that box containment is simplex containment. -/
public def checkSubsimplex (parent child : Box) (proper : parent.Proper) (parentIndex childIndex : Fin 6) :
    SubsimplexCheck parent child parentIndex childIndex := by
  let point := child.tetrahedronVertexCoordinates childIndex
  let passes (vertex : Fin 4) : Prop := ∀ slot, 0 ≤ parent.tetrahedronWeights parentIndex (point vertex) slot
  letI (vertex : Fin 4) : Decidable (passes vertex) := by unfold passes; infer_instance
  match Check.check passes with
  | .invalid vertex failed =>
    match Check.check (fun slot => 0 ≤ parent.tetrahedronWeights parentIndex (point vertex) slot) with
    | .invalid slot missing => exact .outside vertex slot missing
    | .valid all => exact (failed all).elim
  | .valid every =>
    let found := fun vertex => parent.locateTetrahedronAt proper parentIndex (point vertex) (every vertex)
    refine .contained ⟨fun vertex => (found vertex).val.barycentric, fun vertex => ?_⟩
    let original := found vertex
    have inOrder := congrArg (fun index => original.val.barycentric.position (parent.tetrahedronVertices index))
      original.property
    exact inOrder.symm.trans (original.val.readback.trans (child.tetrahedronVertexCoordinates_read childIndex vertex))

end Purelib.Geometry.Space.Box
