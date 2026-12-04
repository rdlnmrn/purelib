module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common.Transfer
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionFacet

/-! # A target tetrahedron projection obstruction on the actual source mesh -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TransferSurvey

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Surfaces.Triangulation
open AffineCut (Stage OnSide faceCorners)
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (TriangleTransfer)

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {shared : CommonRefinement input.partition nextInput.partition}
  {stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)}
  {next : Prepared nextInput equation} {survey : Survey shared stage}
  {located : ∀ child, (survey.get child).Located} {direction : Fin stage.faceCount → Fin 3 → Rational}
  {checked : TransferSurvey next survey located direction} {child : Fin stage.faceCount}

/-- The failed projection record in the exact original child occurrence of this cached survey. -/
public abbrev ProjectionFacetFailure (checked : TransferSurvey next survey located direction)
    (child : Fin stage.faceCount) := TriangleTransfer.FacetFailure ((checked.get child).2)

namespace ProjectionFacetFailure

/-- Recover the exact negative original facet from an inspected child, when retained. -/
public def read (checked : TransferSurvey next survey located direction) (child : Fin stage.faceCount) :
    Option (ProjectionFacetFailure checked child) := by
  cases reads : (checked.get child).2 with
  | transferred => exact none
  | obstructed corner projection failure =>
    cases projection with
    | projected => exact none
    | parallel => exact none
    | outside step facet weight negative => exact some ⟨corner, step, facet, weight, negative, reads⟩

/-- The pulled-back signed target level reads the exact actual source mesh point of this child. -/
public theorem level_eq_source (failure : ProjectionFacetFailure checked child) (corner : Fin 3) :
    failure.level corner = AffineCut.level failure.plane (faceCorners stage.owner stage.point child corner) := by
  rw [failure.level_read]
  let point := faceCorners stage.owner stage.point child corner
  change failure.plane.normal.dot ⟨spatialCoordinate point 0, spatialCoordinate point 1, spatialCoordinate point 2⟩ +
    failure.plane.constant = AffineCut.level failure.plane point
  cases point
  rfl

/-- A positive source corner and the retained negative projection witness give a true Stage cut. -/
public theorem straddles (failure : ProjectionFacetFailure checked child) (corner : Fin 3)
    (positive : 0 < failure.level corner) :
    ¬ OnSide failure.plane (faceCorners stage.owner stage.point child) := by
  intro side
  rcases side with above | below
  · exact failure.level_negative.2 ((failure.level_eq_source failure.corner).symm ▸ above failure.corner)
  · exact positive.2 ((failure.level_eq_source corner).symm ▸ below corner)

/-- The genuinely crossed source facet cannot duplicate any exact plane already accepted by this stage. -/
public theorem fresh (failure : ProjectionFacetFailure checked child) (corner : Fin 3)
    (positive : 0 < failure.level corner) : failure.plane ∉ stage.planes :=
  fun used => failure.straddles corner positive (stage.sides failure.plane used child)

end ProjectionFacetFailure
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TransferSurvey
