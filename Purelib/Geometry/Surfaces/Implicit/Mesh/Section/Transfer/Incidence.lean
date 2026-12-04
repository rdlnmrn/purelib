module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common.Transfer
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Images
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.SharedEdge
import Purelib.Data.Fin.Check

/-! # Exact shared-edge checks of transferred common-cut triangles -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TransferSurvey

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (trianglePoint)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner Slot)
open SectionVolume (TriangleTransfer)

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {shared : CommonRefinement input.partition nextInput.partition}
  {stage : AffineCut.Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)}
  {next : Prepared nextInput equation} {survey : Survey shared stage}
  {located : ∀ child, (survey.get child).Located} {direction : Fin stage.faceCount → Fin 3 → Rational}

/-- The actual inspected child supplied a whole transfer. -/
@[expose] public def Transferred (checked : TransferSurvey next survey located direction)
    (child : Fin stage.faceCount) : Prop :=
  match (checked.get child).2 with
  | .transferred .. => True
  | .obstructed .. => False

/-- Decide transfer success by the retained inspection tag. -/
public instance (checked : TransferSurvey next survey located direction) (child : Fin stage.faceCount) :
    Decidable (checked.Transferred child) := by
  unfold Transferred
  split <;> infer_instance

/-- Read the existing whole-triangle transfer of the actual child without replaying projection. -/
public def transferAt (checked : TransferSurvey next survey located direction)
    (child : Fin stage.faceCount) (accepted : checked.Transferred child) :
    TriangleTransfer prepared.sections next.sections prepared.proper
      ((survey.get child).locations (located child)).2.1 (direction child) := by
  unfold Transferred at accepted
  match inspected : (checked.get child).2 with
  | .transferred saved _ _ _ => exact saved
  | .obstructed _ _ _ =>
    rw [inspected] at accepted
    exact False.elim accepted

/-- The retained transfer keeps its own checked nonzero slope in its same original target tetrahedron. -/
public theorem transferAt_transverse (checked : TransferSurvey next survey located direction)
    (child : Fin stage.faceCount) (accepted : checked.Transferred child) :
    let saved := checked.transferAt child accepted
    next.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index (direction child) ≠ 0 := by
  unfold transferAt
  split
  · rename_i saved leaf_eq index_eq transverse readback
    change next.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index (direction child) ≠ 0
    have reads := (congrArg (fun leaf => next.sections.affineDirectionalSlope leaf saved.target.val.index
      (direction child)) leaf_eq).trans (congrArg (fun index => next.sections.affineDirectionalSlope _ index
        (direction child)) index_eq)
    exact fun zero => transverse (reads.symm.trans zero)
  · rename_i obstruction result failed readback
    have no : ¬ checked.Transferred child := by
      unfold Transferred
      rw [readback]
      exact id
    exact (no accepted).elim

/-- Read the original accepted parallel transfers as the target images of their exact source stage. -/
@[expose] public def targetImages (checked : TransferSurvey next survey located direction)
    (accepted : ∀ child, checked.Transferred child) : TargetImages stage next :=
  ⟨fun child => (checked.transferAt child (accepted child)).targetImage⟩

/-- Project the indicated actual corner using its own retained child transfer. -/
public def targetCorner (checked : TransferSurvey next survey located direction)
    (accepted : ∀ child, checked.Transferred child) (corner : Corner stage.owner) : Fin 3 → Rational :=
  (checked.transferAt corner.face (accepted corner.face)).targetPoints corner.position

/-- Read one projected corner coordinate directly from its actual retained transfer. -/
public theorem targetCorner_read (checked : TransferSurvey next survey located direction)
    (accepted : ∀ child, checked.Transferred child) (corner : Corner stage.owner) (axis : Fin 3) :
    checked.targetCorner accepted corner axis =
      (checked.transferAt corner.face (accepted corner.face)).targetPoints corner.position axis :=
  (rfl)

/-- Both occurrences of the original edge have matching retained parallel images. -/
public abbrev SeamMatches (checked : TransferSurvey next survey located direction)
    (accepted : ∀ child, checked.Transferred child) (pair : Fin stage.owner.internalEdges.length) : Prop :=
  (checked.targetImages accepted).SeamMatches pair

set_option genInjectivity false in
/-- A whole transfer inspection keeps the first rejected child or the first incompatible shared edge. -/
public inductive Outcome (checked : TransferSurvey next survey located direction) where
  /-- The indicated actual child has no transferred triangle for its submitted direction. -/
  | obstructed (child : Fin stage.faceCount) (failed : ¬ checked.Transferred child)
  /-- All children transferred, and one original pair disagrees at an endpoint. -/
  | seam (accepted : ∀ child, checked.Transferred child) (pair : Fin stage.owner.internalEdges.length)
      (failed : ¬ checked.SeamMatches accepted pair)
  /-- All actual child transfers agree along every retained paired edge. -/
  | glued (accepted : ∀ child, checked.Transferred child)
      (joined : ∀ pair, checked.SeamMatches accepted pair)

/-- Check the actual final incidence against the retained transfers, without rechecking any affine projection. -/
public def checkIncidence (checked : TransferSurvey next survey located direction) : Outcome checked :=
  match Check.check checked.Transferred with
  | .invalid child failed => .obstructed child failed
  | .valid accepted =>
    match (checked.targetImages accepted).verify with
    | .invalid pair failed => .seam accepted pair failed
    | .valid joined => .glued accepted joined

/-- Matching paired endpoints give equal target points at every reversed clock of the actual internal edge. -/
public theorem seam_points_eq (checked : TransferSurvey next survey located direction)
    (accepted : ∀ child, checked.Transferred child) (pair : Fin stage.owner.internalEdges.length)
    (joined : checked.SeamMatches accepted pair) (clock : Rational) :
    let first := stage.incidence.corner (.interior pair false)
    let last := stage.incidence.corner (.interior pair true)
    ∀ axis, trianglePoint (checked.transferAt first.face (accepted first.face)).targetPoints
        (edgeWeights first.position clock) axis =
      trianglePoint (checked.transferAt last.face (accepted last.face)).targetPoints
        (edgeWeights last.position (1 - clock)) axis :=
  trianglePoint_reversed_edge joined.1 joined.2 clock

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TransferSurvey
