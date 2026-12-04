module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionDirection
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Embedding

/-! # Fixed-direction obstructions on actual original shared edges -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Location locate)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Triangulation (Corner Slot)
open SectionVolume (DirectionObstruction pointOnLine rayVector)

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}

/-- Read the same endpoint in each of the two directed occurrences of an original shared edge. -/
public def sourceSeamCorner (mesh : SectionMesh proposal) (pair : Fin mesh.owner.internalEdges.length)
    (reversed endpoint : Bool) : Corner mesh.owner :=
  let first := mesh.manifold.incidence.corner (.interior pair reversed)
  if endpoint = reversed then first else first.next

/-- Both original occurrences use the same vertex at the indicated endpoint. -/
public theorem sourceSeamCorner_vertex (mesh : SectionMesh proposal) (pair : Fin mesh.owner.internalEdges.length)
    (endpoint : Bool) : (sourceSeamCorner mesh pair false endpoint).vertex =
      (sourceSeamCorner mesh pair true endpoint).vertex := by
  let incidence := mesh.manifold.incidence
  let before := incidence.corner (.interior pair false)
  let after := incidence.corner (.interior pair true)
  have edges : after.edge = before.edge.reverse :=
    (incidence.corner_edge (.interior pair true)).trans
      ((Slot.opposite_edge pair false).trans (congrArg OrientedEdge.reverse
        (incidence.corner_edge (.interior pair false)).symm))
  cases endpoint
  · exact (congrArg OrientedEdge.finish edges).symm
  · exact (congrArg OrientedEdge.start edges).symm

/-- Read the original spatial point of this seam occurrence. -/
public def sourceSeamPoint (mesh : SectionMesh proposal) (pair : Fin mesh.owner.internalEdges.length)
    (reversed endpoint : Bool) : Fin 3 → Rational :=
  spatialCoordinate (AffineFaceCut.oldPosition prepared proposal (sourceSeamCorner mesh pair reversed endpoint).vertex)

/-- The two actual incidences read the same original rational spatial point. -/
public theorem sourceSeamPoint_eq (mesh : SectionMesh proposal) (pair : Fin mesh.owner.internalEdges.length)
    (endpoint : Bool) (axis : Fin 3) :
    sourceSeamPoint mesh pair false endpoint axis = sourceSeamPoint mesh pair true endpoint axis :=
  congrArg (fun vertex => spatialCoordinate (AffineFaceCut.oldPosition prepared proposal vertex) axis)
    (sourceSeamCorner_vertex mesh pair endpoint)

/-- The actual original seam vertex lies inside the common root. -/
private theorem sourceSeamPoint_inside (mesh : SectionMesh proposal) (pair : Fin mesh.owner.internalEdges.length)
    (endpoint : Bool) : box.Contains (sourceSeamPoint mesh pair false endpoint) := by
  let corner := sourceSeamCorner mesh pair false endpoint
  unfold sourceSeamPoint AffineFaceCut.oldPosition
  rw [mesh.corner_position prepared.ambient.proposal.positions corner]
  exact prepared.sourceKey_inside corner.face corner.position

/-- The indexed original seam obstruction retains the two original directions and the target residual. -/
public abbrev SourceSeamObstruction (mesh : SectionMesh proposal) (next : Prepared nextInput equation)
    (original : Fin prepared.flat.faceCount → Fin 3 → Rational)
    (pair : Fin mesh.owner.internalEdges.length) (endpoint : Bool) :=
  DirectionObstruction next.sections (sourceSeamPoint mesh pair false endpoint)
    (original (sourceSeamCorner mesh pair false endpoint).face)
    (original (sourceSeamCorner mesh pair true endpoint).face)

set_option genInjectivity false in
/-- The exact direction and target residual disposition of this original shared endpoint. -/
public inductive SourceSeamCheck (mesh : SectionMesh proposal) (next : Prepared nextInput equation)
    (original : Fin prepared.flat.faceCount → Fin 3 → Rational)
    (pair : Fin mesh.owner.internalEdges.length) (endpoint : Bool) where
  /-- The two actual directions have zero cross product. -/
  | parallel (coincident : (rayVector (original (sourceSeamCorner mesh pair false endpoint).face)).cross
      (rayVector (original (sourceSeamCorner mesh pair true endpoint).face)) = ⟨0, 0, 0⟩)
  /-- The unchanged common point already has a checked target zero. -/
  | onTarget (location : Location nextInput.partition (sourceSeamPoint mesh pair false endpoint))
      (zero : next.sections.affineValue location = 0)
  /-- The two original lines cannot have a common target zero. -/
  | blocked (obstruction : SourceSeamObstruction mesh next original pair endpoint)

/-- Check the actual original incident directions and the unchanged point's sampled target value. -/
public def inspectSourceSeam (mesh : SectionMesh proposal) (next : Prepared nextInput equation)
    (original : Fin prepared.flat.faceCount → Fin 3 → Rational)
    (pair : Fin mesh.owner.internalEdges.length) (endpoint : Bool) :
    SourceSeamCheck mesh next original pair endpoint :=
  let crossed := (rayVector (original (sourceSeamCorner mesh pair false endpoint).face)).cross
    (rayVector (original (sourceSeamCorner mesh pair true endpoint).face))
  if parallel : crossed = ⟨0, 0, 0⟩ then .parallel parallel
  else
    let place := locate nextInput.partition next.proper (sourceSeamPoint mesh pair false endpoint)
      (sourceSeamPoint_inside mesh pair endpoint)
    let residual := next.sections.affineValue place
    if atTarget : residual = 0 then .onTarget place atTarget
    else .blocked ⟨place, residual, rfl, atTarget, parallel⟩

namespace SourceSeamObstruction

/-- Equal target images along the two original endpoint lines contradict the retained obstruction. -/
public theorem noAgreement {mesh : SectionMesh proposal} {next : Prepared nextInput equation}
    {original : Fin prepared.flat.faceCount → Fin 3 → Rational}
    {pair : Fin mesh.owner.internalEdges.length} {endpoint : Bool}
    (failure : SourceSeamObstruction mesh next original pair endpoint) (firstStep lastStep : Rational)
    (target : Location nextInput.partition (pointOnLine (sourceSeamPoint mesh pair false endpoint)
      (original (sourceSeamCorner mesh pair false endpoint).face) firstStep))
    (zero : next.sections.affineValue target = 0)
    (same : ∀ axis, pointOnLine (sourceSeamPoint mesh pair false endpoint)
      (original (sourceSeamCorner mesh pair false endpoint).face) firstStep axis =
      pointOnLine (sourceSeamPoint mesh pair true endpoint)
        (original (sourceSeamCorner mesh pair true endpoint).face) lastStep axis) : False :=
  DirectionObstruction.noAgreement failure next.checkedFaces next.proper firstStep lastStep target zero fun axis =>
    (same axis).trans (congrArg (fun value => value +
      lastStep * original (sourceSeamCorner mesh pair true endpoint).face axis)
      (sourceSeamPoint_eq mesh pair endpoint axis).symm)

end SourceSeamObstruction
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut
