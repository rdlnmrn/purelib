module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyMeshComponents
public import Purelib.Topology.Surface.Triangulation.FaceRegion.Excision.Physical

/-! # Compare both single and multiple directed seams around the changing cells -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.AtTime

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.RegionProposal

variable {box : Box} {first last : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation first} {target : SectionVolume equation last}
  {shared : CommonRefinement first last} {saved : Samples source target shared}
  {time early late : Rational} {proper : box.Proper}
  {initial : AtTime saved early} {final : AtTime saved late}
  {before : MeshCheck initial proper} {after : MeshCheck final proper}

/-- Read the exact retained root at an actual original mesh vertex. -/
public def RetainedMesh.vertexPosition (phase : RetainedMesh before)
    (vertex : Fin (MeshProposal.ofSource phase.flat.source).vertexCount) : Vector3 Rational :=
  let corner := (phase.mesh.locateKey vertex).val
  (phase.flat.source corner.face corner.position).position saved.ambient.proposal.positions

/-- The retained source corner and submitted original edge key read the same rational root. -/
public theorem RetainedMesh.vertexPosition_eq (phase : RetainedMesh before)
    (vertex : Fin (MeshProposal.ofSource phase.flat.source).vertexCount) :
    phase.vertexPosition vertex =
      ((MeshProposal.ofSource phase.flat.source).keys vertex).position saved.ambient.proposal.positions :=
  congrArg (fun edge => edge.position saved.ambient.proposal.positions)
    (MeshProposal.sameKey_eq (phase.mesh.locateKey vertex).property).symm

/-- The selected and complementary original phase regions with a single complete directed seam. -/
public abbrev RetainedMesh.SingleCut (phase : RetainedMesh before) (cells : EventCells saved time) :=
  Selection.SelectedExcision phase.mesh.manifold.incidence (phase.InCells cells)

set_option genInjectivity false in
/-- An event region can yield one directed seam or several components on the actual retained meshes.

A last single-cut failure keeps the already accepted first cut, and a
geometric comparison retains both certified excisions and their original roots.
-/
public inductive CellReplacementCheck (cells : EventCells saved time)
    (firstPhase : RetainedMesh before) (lastPhase : RetainedMesh after) where
  /-- The component checker retained the attempted cuts and their exact comparison, if available. -/
  | components (attempt : ComponentReplacementCheck cells firstPhase lastPhase)
  /-- A certified first single cut was available but the last cut did not certify one boundary. -/
  | lastSingle (firstCut : firstPhase.SingleCut cells)
      (attempt : Selection.ExcisionPreparation lastPhase.mesh.manifold.incidence (lastPhase.InCells cells))
      (missing : attempt.certified = none)
  /-- Both original single cuts were available for the exact geometric comparison. -/
  | single (firstCut : firstPhase.SingleCut cells) (lastCut : lastPhase.SingleCut cells)
      (comparison : Selection.PhysicalComparison firstCut lastCut firstPhase.vertexPosition lastPhase.vertexPosition)

/-- Compare the cuts of the same nominated original event region in both retained phases.

The initial component attempt supplies the first cut even when it
detected just one seam. In that case only the last single cut is prepared.
-/
public def checkCellReplacement (window : EventWindow saved early time late) (cells : EventCells saved time)
    (firstPhase : RetainedMesh before) (lastPhase : RetainedMesh after) :
    CellReplacementCheck cells firstPhase lastPhase := by
  let attempt := checkComponentReplacement window cells firstPhase lastPhase
  match attempt with
  | .firstCut (.original firstAttempt) missing =>
    match firstAttempt.certified with
    | none => exact .components (.firstCut (.original firstAttempt) missing)
    | some firstCut =>
      let lastAttempt := Selection.prepareExcision lastPhase.mesh.manifold.incidence lastPhase.mesh.closed
        (lastPhase.InCells cells)
      match lastRead : lastAttempt.certified with
      | none => exact .lastSingle firstCut lastAttempt lastRead
      | some lastCut =>
        exact .single firstCut lastCut
          (Selection.comparePhysical firstCut lastCut firstPhase.vertexPosition lastPhase.vertexPosition)
  | other => exact .components other

set_option genInjectivity false in
/-- The automatic region check retains the actual changing tetrahedra and both original phase meshes. -/
public inductive ChangedReplacementCheck (firstPhase : RetainedMesh before) (lastPhase : RetainedMesh after)
    (time : Rational) where
  /-- The proposed clock does not occur in the common ambient event inventory. -/
  | noEvent (missing : saved.eventsAt time = [])
  /-- The exact change mask was used to select both original cuts. -/
  | inspected (cells : EventCells saved time) (mask : cells.keeps = saved.changedCell)
      (attempt : CellReplacementCheck cells firstPhase lastPhase)

/-- Compare the original phase cuts selected by all common tetrahedra with changing sampled fields. -/
public def checkChangedReplacement (window : EventWindow saved early time late)
    (firstPhase : RetainedMesh before) (lastPhase : RetainedMesh after) :
    ChangedReplacementCheck firstPhase lastPhase time :=
  match saved.changedEventCells time with
  | .noEvent missing => .noEvent missing
  | .omitted cell incident missing =>
    Bool.noConfusion (missing.symm.trans (saved.changedCell_of_eventSlots time cell incident))
  | .ready cells mask => .inspected cells mask (checkCellReplacement window cells firstPhase lastPhase)

/-- Read the whole Euler agreement established by either accepted directed-seam comparison. -/
public def CellReplacementCheck.eulerAgreement {cells : EventCells saved time}
    {firstPhase : RetainedMesh before} {lastPhase : RetainedMesh after} :
    CellReplacementCheck cells firstPhase lastPhase →
      Option (PLift (firstPhase.mesh.owner.eulerCharacteristic = lastPhase.mesh.owner.eulerCharacteristic))
  | .components (.compared _ _ (.accepted ready)) => some ⟨ready.euler_eq.symm⟩
  | .single _ _ (.aligned ready) => some ⟨ready.euler_eq⟩
  | _ => none

/-- Read the Euler agreement of the two retained whole meshes after an automatic region comparison. -/
public def ChangedReplacementCheck.eulerAgreement {firstPhase : RetainedMesh before} {lastPhase : RetainedMesh after} :
    ChangedReplacementCheck firstPhase lastPhase time →
      Option (PLift (firstPhase.mesh.owner.eulerCharacteristic = lastPhase.mesh.owner.eulerCharacteristic))
  | .noEvent _ => none
  | .inspected _ _ attempt => attempt.eulerAgreement

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.AtTime
