module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Triangle.Projection
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common.Initial
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Continuity

/-! # Transfer the actual affine zero triangles of a common-cut sweep -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index Location)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (TriangleTransfer)

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {shared : CommonRefinement input.partition nextInput.partition}
  {stage : AffineCut.Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)}

/-- Every actual child corner has zero sampled affine value, including in a tied tetrahedron.

The retained parent weights identify the original lifted affine point.
The checked intersections transport its zero to any exact location of
that same corner in the source partition.
-/
public theorem corner_affineValue_eq_zero (mesh : SectionMesh proposal)
    (stage : AffineCut.Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal))
    (child : Fin stage.faceCount) (slot : Fin 3)
    (place : Location input.partition (corners stage child slot)) :
    prepared.sections.affineValue place = 0 := by
  let parent := stage.parent child
  let saved := (stage.coordinates.get child).get slot
  let weights := saved.val
  let lifted := prepared.liftFace parent weights.val weights.property.1 weights.property.2
  have spatial : prepared.linearPosition parent weights.val =
      AffineCut.faceCorners stage.owner stage.point child slot :=
    (originalPosition_eq mesh parent weights.val).trans saved.property
  let original := lifted.linearLocation
  let found : Location input.partition (spatialCoordinate (prepared.linearPosition parent weights.val)) :=
    ⟨original.leaf, original.tetrahedron⟩
  let transported := found.ofEqualCoordinates
    (fun axis => congrArg (fun point => spatialCoordinate point axis) spatial)
  exact (prepared.sections.affineValue_agrees prepared.checkedFaces prepared.proper place transported).trans
    lifted.linearLocation_zero

namespace ChildCheck

/-- The original target tetrahedron containing the unprojected source triangle. -/
public def initialTransferCell {child : Fin stage.faceCount}
    (saved : ChildCheck shared (corners stage child)) (ready : saved.Located) : Index nextInput.partition :=
  let located := saved.locations ready
  Fin.mkDivMod (shared.lastParents located.1.val).val located.2.2.val.index

/-- Check the actual original source child in a specified original target tetrahedron.

The source zero is identified by the common sweep and its retained
source face coordinates. The agreement with a target tetrahedron's
sampled section is checked along the unchanged submitted direction.
-/
public def inspectTransferAt (next : Prepared nextInput equation) (child : Fin stage.faceCount)
    (saved : ChildCheck shared (corners stage child)) (ready : saved.Located) (direction : Fin 3 → Rational)
    (target : Index nextInput.partition) :
    TriangleTransfer.Inspection prepared.sections next.sections prepared.proper (saved.locations ready).2.1
      (divNat target) (modNat target) direction :=
  let located := saved.locations ready
  TriangleTransfer.inspect prepared.sections next.sections prepared.proper located.2.1
    (divNat target) (modNat target) direction (fun slot =>
      corner_affineValue_eq_zero mesh stage child slot
        ⟨(shared.firstParents located.1.val).val, (located.2.1.atCorner prepared.proper slot).val⟩)

end ChildCheck

/-- An inspected child retains the selected original target tetrahedron with its exact result. -/
public abbrev TransferAttempt (next : Prepared nextInput equation) (child : Fin stage.faceCount)
    (saved : ChildCheck shared (corners stage child)) (ready : saved.Located) (direction : Fin 3 → Rational) :=
  (target : Index nextInput.partition) ×
    TriangleTransfer.Inspection prepared.sections next.sections prepared.proper (saved.locations ready).2.1
      (divNat target) (modNat target) direction

/-- Every transfer inspection belongs to the exact original child of the retained common-cut survey. -/
public abbrev TransferSurvey (next : Prepared nextInput equation) (survey : Survey shared stage)
    (ready : ∀ child, (survey.get child).Located) (direction : Fin stage.faceCount → Fin 3 → Rational) :=
  DependentVector fun child => TransferAttempt next child (survey.get child) (ready child) (direction child)

/-- Check each exact source child once in its selected original target tetrahedron. -/
public def inspectTransfersAt (next : Prepared nextInput equation) (survey : Survey shared stage)
    (ready : ∀ child, (survey.get child).Located) (direction : Fin stage.faceCount → Fin 3 → Rational)
    (targets : Fin stage.faceCount → Index nextInput.partition) : TransferSurvey next survey ready direction :=
  DependentVector.ofFn fun child =>
    let target := targets child
    ⟨target, (survey.get child).inspectTransferAt next child (ready child) (direction child) target⟩

/-- Inspect each child first in the original target tetrahedron containing its unprojected source. -/
public def inspectTransfers (next : Prepared nextInput equation) (survey : Survey shared stage)
    (ready : ∀ child, (survey.get child).Located) (direction : Fin stage.faceCount → Fin 3 → Rational) :
    TransferSurvey next survey ready direction :=
  inspectTransfersAt next survey ready direction fun child => (survey.get child).initialTransferCell (ready child)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut
