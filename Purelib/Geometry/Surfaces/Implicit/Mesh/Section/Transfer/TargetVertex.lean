module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Target
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Embedding
import Purelib.Geometry.Space.Face.Chart
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common.Initial
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Coverage.Vertex

/-! # Original target vertices are realized by the actual common-mesh corners -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.CoverBank

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}
  {stage : AffineCut.Stage original originalPoints}
  {next : Prepared nextInput equation}
  {images : TargetImages stage next}
  {bank : TargetBank images} {ready : ∀ child, bank.Located child}
  {nextProposal : MeshProposal next.flat.source}

/-- Every original target face has the nonsingular chart of its actual retained oriented triangle. -/
private def chart (rightMesh : SectionMesh nextProposal) (face : Fin next.flat.faceCount) :
    Chart (AffineCut.triangleEdge (rightFaceCorners next face) 1)
      (AffineCut.triangleEdge (rightFaceCorners next face) 2) := by
  let original := AffineCut.faceCorners rightMesh.owner (AffineFaceCut.oldPosition next nextProposal) face
  have corners (slot : Fin 3) : original slot = rightFaceCorners next face slot :=
    rightMesh.corner_position next.ambient.proposal.positions (⟨face, slot⟩ : Corner rightMesh.owner)
  have edge (slot : Fin 3) : AffineCut.triangleEdge original slot =
      AffineCut.triangleEdge (rightFaceCorners next face) slot :=
    congrArg₂ Vector3.displacement (corners 0) (corners slot)
  have nonzero := originalFace_normal_ne_zero rightMesh face
  change Vector3.cross (AffineCut.triangleEdge original 1) (AffineCut.triangleEdge original 2) ≠ ⟨0, 0, 0⟩ at nonzero
  rw [edge 1, edge 2] at nonzero
  exact Chart.ofEdges _ _ nonzero

/-- Find the actual source corner over the given original target face vertex.

The selected child comes from the same accepted cover of that original
face, and the original child index and spatial equality are retained.
-/
public def sourceOfCorner (attempt : bank.CoverBank ready) (rightMesh : SectionMesh nextProposal)
    (face : Fin next.flat.faceCount) (covered : attempt.Covered face) (vertex : Fin 3) :
    {source : Corner stage.owner //
      (bank.get source.face).1.index = face ∧
        images.corner source =
          rightFaceCorners next face vertex} := by
  let selection := (attempt.get face).1
  let saved := attempt.read face covered
  let placed := saved.coverage.locateVertex (chart rightMesh face) vertex
  let source := selection.val.get placed.1
  have member : source ∈ selection.val := List.getElem_mem placed.1.isLt
  have assigned : (bank.get source).1.index = face :=
    (bank.mem_children face source).mp (selection.property ▸ member)
  have original := (selection.corners_read placed.1 placed.2.val).symm.trans placed.2.property
  exact ⟨⟨source, placed.2.val⟩, assigned, original⟩

/-- Every actual target mesh vertex has an exact projected preimage among the original common-mesh corners. -/
public def sourceOfVertex (attempt : bank.CoverBank ready) (rightMesh : SectionMesh nextProposal)
    (all : ∀ face, attempt.Covered face) (vertex : Fin nextProposal.vertexCount) :
    {source : Corner stage.owner //
      images.corner source =
        next.meshVertexPosition nextProposal vertex} := by
  let corner := rightMesh.manifold.firstCorner vertex
  let found := attempt.sourceOfCorner rightMesh corner.val.face (all corner.val.face) corner.val.position
  have position : next.meshVertexPosition nextProposal vertex =
      rightFaceCorners next corner.val.face corner.val.position :=
    (congrArg (next.meshVertexPosition nextProposal) corner.property.symm).trans
      (next.meshVertexPosition_of_corner rightMesh corner.val)
  exact ⟨found.val, found.property.2.trans position.symm⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.CoverBank
