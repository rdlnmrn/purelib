module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialPlacement
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionRadialUniqueness
import Purelib.Topology.Surface.Triangulation.Link

/-! # Exact agreement of centered projections on the paired source occurrences -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.RadialSurvey

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (Stage faceCorners)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)
open SectionVolume (RadialCorner RadialTriangle)
open SectionVolume.RadialCenter (Admitted)

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {next : Prepared nextInput equation}
  {center : Vector3 Rational} {stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)}
  {cones : TargetCones next center}

/-- The retained checked image returns the positive original ray's exact corner coordinates. -/
private theorem coordinates_read (survey : RadialSurvey stage cones) (ready : ∀ child, survey.Placed child)
    (source : Corner stage.owner) (axis : Fin 3) :
    (survey.targetImages ready).coordinates source axis =
      ((survey.image source.face (ready source.face)).projected source.position).point axis := by
  unfold TargetImages.coordinates
  rw [survey.targetImages_get]
  let accepted := survey.image source.face (ready source.face)
  let corner := accepted.projected source.position
  have vectorRead := (accepted.projected.targetImage_corner prepared.proper source.position).trans
    (accepted.original.point_read (spatialCoordinate (faceCorners stage.owner stage.point source.face
      source.position)) corner.step).symm
  have exactCoordinate := congrArg (fun vector => spatialCoordinate vector axis) vectorRead
  exact (spatialCoordinate_assembled _ axis).symm.trans
    (exactCoordinate.trans (spatialCoordinate_assembled _ axis))

/-- Identical original source vertices have identical exact projected coordinates. -/
private theorem coordinates_of_vertex_eq
    (survey : RadialSurvey stage cones) (ready : ∀ child, survey.Placed child)
    (admitted : Admitted next.sections center)
    (first last : Corner stage.owner) (equal : first.vertex = last.vertex) (axis : Fin 3) :
    (survey.targetImages ready).coordinates first axis = (survey.targetImages ready).coordinates last axis := by
  rw [survey.coordinates_read ready first axis, survey.coordinates_read ready last axis]
  have sameSource (entry : Fin 3) :
      spatialCoordinate (faceCorners stage.owner stage.point first.face first.position) entry =
      spatialCoordinate (faceCorners stage.owner stage.point last.face last.position) entry :=
    congrArg (fun vertex => spatialCoordinate (stage.point vertex) entry) equal
  exact RadialCorner.agrees next.proper next.checkedFaces admitted
    ((survey.image first.face (ready first.face)).projected first.position)
    ((survey.image last.face (ready last.face)).projected last.position) sameSource axis

/-- Admission of the shared center guarantees exact agreement at both endpoints of every retained paired edge.

The actual corners may project to different sampled tetrahedra.
The accepted source incidence and uniqueness on the same positive ray
give agreement directly on the original retained target images.
-/
public theorem joined (survey : RadialSurvey stage cones) (ready : ∀ child, survey.Placed child)
    (admitted : Admitted next.sections center) (pair : Fin stage.owner.internalEdges.length) :
    (survey.targetImages ready).SeamMatches pair := by
  let first := stage.incidence.corner (.interior pair false)
  let last := stage.incidence.corner (.interior pair true)
  have firstNext : first.next.vertex = last.vertex :=
    stage.incidence.mate_next_vertex last first (stage.incidence.mate_internal_corner pair true)
  have lastNext : last.next.vertex = first.vertex :=
    stage.incidence.mate_next_vertex first last (stage.incidence.mate_internal_corner pair false)
  exact ⟨survey.coordinates_of_vertex_eq ready admitted first last.next lastNext.symm,
    survey.coordinates_of_vertex_eq ready admitted first.next last firstNext⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.RadialSurvey
