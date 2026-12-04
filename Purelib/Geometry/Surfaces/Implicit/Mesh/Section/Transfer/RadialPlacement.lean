module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Radial
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionComparisonImages
import Purelib.Data.Fin.Check

/-! # Compare a rooted source stage using its exact centered images -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (Stage faceCorners)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {next : Prepared nextInput equation} {nextProposal : MeshProposal next.flat.source}
  {center : Vector3 Rational} {stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)}
  {cones : TargetCones next center}

/-- The retained centered inspection for every actual ordered source triangle. -/
public abbrev RadialSurvey (stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal))
    (cones : TargetCones next center) :=
  DependentVector fun child : Fin stage.faceCount =>
    cones.Inspection (faceCorners stage.owner stage.point child)

namespace RadialSurvey

/-- Inspect every current source triangle once using the original cached target cones. -/
public def inspect (stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal))
    (cones : TargetCones next center) : RadialSurvey stage cones :=
  DependentVector.ofFn fun child => cones.inspectTriangle (faceCorners stage.owner stage.point child)

/-- Read the exact centered inspection of this actual source face. -/
public theorem inspect_get (stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal))
    (cones : TargetCones next center) (child : Fin stage.faceCount) :
    (inspect stage cones).get child = cones.inspectTriangle (faceCorners stage.owner stage.point child) :=
  DependentVector.ofFn_get _ child

/-- The retained inspection for the original child admitted its centered image. -/
@[expose] public def Placed (survey : RadialSurvey stage cones) (child : Fin stage.faceCount) : Prop :=
  match survey.get child with
  | .placed _ => True
  | _ => False

/-- Read the original placement tag without repeating any geometric work. -/
public instance (survey : RadialSurvey stage cones) (child : Fin stage.faceCount) :
    Decidable (survey.Placed child) := by
  unfold Placed
  split <;> infer_instance

/-- Check that the exact retained source stage has a centered image for every triangle. -/
public def verify (survey : RadialSurvey stage cones) : Check survey.Placed := Check.check survey.Placed

/-- Read the actual admitted projection bank without repeating its centered ray calculations. -/
public def image (survey : RadialSurvey stage cones) (child : Fin stage.faceCount)
    (ready : survey.Placed child) : cones.Placed (faceCorners stage.owner stage.point child) := by
  unfold Placed at ready
  match selected : survey.get child with
  | .placed result => exact result
  | .crossing .. | .uncovered .. | .centerSign .. | .ray .. =>
    rw [selected] at ready
    exact False.elim ready

/-- Collect the exact original target triangles from the retained placement bank. -/
public def targetImages (survey : RadialSurvey stage cones) (ready : ∀ child, survey.Placed child) :
    TargetImages stage next :=
  let images := DependentVector.ofFn fun child =>
    (survey.image child (ready child)).projected.targetImage prepared.proper
  ⟨images.get⟩

/-- Read the target image supplied by the actual original checked source child. -/
public theorem targetImages_get (survey : RadialSurvey stage cones) (ready : ∀ child, survey.Placed child)
    (child : Fin stage.faceCount) :
    (survey.targetImages ready).get child = (survey.image child (ready child)).projected.targetImage prepared.proper :=
  DependentVector.ofFn_get _ child

/-- Compare the original stage with the original target using the already retained centered images.

The shared comparison checks seam agreement, covering orientation, and
the target region and edge decompositions before it proves equality of
the two original Euler counts.
-/
public def compare (survey : RadialSurvey stage cones) (ready : ∀ child, survey.Placed child)
    (rightMesh : SectionMesh nextProposal) : TargetImages.Comparison (survey.targetImages ready) rightMesh :=
  (survey.targetImages ready).compare rightMesh (stage.boundary_eq.trans mesh.closed)

end RadialSurvey
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut
