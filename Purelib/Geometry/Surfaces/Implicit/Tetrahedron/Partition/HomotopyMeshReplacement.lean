module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Homotopy.EventRegion
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyMeshRetained
public import Purelib.Topology.Surface.Triangulation.FaceRegion.Excision.Selection
import Purelib.Data.Fin.Check

/-! # Compare two retained phase meshes across the same original simultaneous event -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.AtTime

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Surface.Triangulation.RegionProposal

variable {box : Box} {first last : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation first} {target : SectionVolume equation last}
  {shared : CommonRefinement first last} {saved : Samples source target shared}
  {time early late : Rational} {axis : Fin 3} {proper : box.Proper}
  {initial : AtTime saved early} {final : AtTime saved late}
  {before : MeshCheck initial proper} {after : MeshCheck final proper}

/-- A phase face is selected by its actual flattened original tetrahedron. -/
@[expose] public def RetainedMesh.InRegion (phase : RetainedMesh before) (region : EventRegion saved time axis)
    (face : Fin phase.flat.faceCount) : Prop :=
  region.candidate.Includes (phase.flat.locate face).1

/-- Decide the original selected-region condition of one retained phase face. -/
public instance (phase : RetainedMesh before) (region : EventRegion saved time axis)
    (face : Fin phase.flat.faceCount) : Decidable (phase.InRegion region face) :=
  inferInstanceAs (Decidable (region.candidate.Includes (phase.flat.locate face).1))

/-- The exact selected region and complement of an existing phase mesh, with their original directed seam. -/
public abbrev RetainedMesh.RegionCut (phase : RetainedMesh before) (region : EventRegion saved time axis) :=
  Selection.SelectedExcision phase.mesh.manifold.incidence (phase.InRegion region)

/-- Recover a phase's actual selected boundary from its original oriented paired slots. -/
public def RetainedMesh.inspectRegion (phase : RetainedMesh before) (region : EventRegion saved time axis) :
    Selection.ExcisionPreparation phase.mesh.manifold.incidence (phase.InRegion region) :=
  Selection.prepareExcision phase.mesh.manifold.incidence phase.mesh.closed (phase.InRegion region)

/-- A section vertex's exact original endpoint indices and rational spatial coordinates. -/
public abbrev VertexReading (saved : Samples source target shared) :=
  (Fin saved.ambient.proposal.count × Fin saved.ambient.proposal.count) × Vector3 Rational

/-- A directed seam side retains both exact original section vertex readings in their original orientation. -/
public abbrev SideReading (saved : Samples source target shared) := VertexReading saved × VertexReading saved

/-- A selected exterior face retains its common original tetrahedron, local face index and cyclic corner readings. -/
public abbrev ExteriorReading (saved : Samples source target shared) :=
  (Index shared.partition × Nat) × List (VertexReading saved)

/-- Read the exact original source edge at the named cyclic phase face corner. -/
private def vertexReading (phase : RetainedMesh before) (face : Fin phase.flat.faceCount) (slot : Fin 3) :
    VertexReading saved :=
  let root := phase.flat.source face slot
  ((root.val.start, root.val.finish), root.position saved.ambient.proposal.positions)

set_option genInjectivity false in
/-- The two exact ordered words read from one retained phase excision. -/
public structure CutReadings (saved : Samples source target shared) where
  /-- Both original endpoints of each original directed seam side. -/
  seam : List (SideReading saved)
  /-- Each actual exterior face's original tetrahedral and cyclic vertex readbacks. -/
  exterior : List (ExteriorReading saved)

/-- Materialize both original words directly through the stored phase face sources.

Each seam edge reads its actual original incidence slot. Exterior rows
retain their original flattened tetrahedron and cyclic corner indices.
-/
public def RetainedMesh.cutReadings (phase : RetainedMesh before) (region : EventRegion saved time axis)
    (cut : phase.RegionCut region) : CutReadings saved :=
  let seam := List.ofFn fun index =>
    let pair := cut.seam index
    let corner := phase.mesh.manifold.incidence.corner (.interior pair.1 pair.2)
    (vertexReading phase corner.face corner.position,
      vertexReading phase corner.face (Corner.nextPosition corner.position))
  let exterior := List.ofFn fun index =>
    let face := cut.exterior.proposal.face index
    let located := phase.flat.locate face
    ((located.1, located.2.val.val), List.ofFn (vertexReading phase face))
  ⟨seam, exterior⟩

/-- Each retained clock between the phase samples belongs to the displayed simultaneous event group. -/
@[expose] public def NoOtherEvent (saved : Samples source target shared) (early time late : Rational)
    (vertex : Fin saved.ambient.proposal.count) : Prop :=
  match saved.event vertex with
  | none => True
  | some other => early < other ∧ other < late → other = time

/-- Read the original isolated clock, when one exists, at this exact common vertex. -/
public instance (saved : Samples source target shared) (early time late : Rational)
    (vertex : Fin saved.ambient.proposal.count) : Decidable (NoOtherEvent saved early time late vertex) := by
  unfold NoOtherEvent
  cases saved.event vertex <;> infer_instance

set_option genInjectivity false in
/-- Two exact phase samples flank one actual simultaneous clock in the original unit interpolation interval. -/
public structure EventWindow (saved : Samples source target shared) (early time late : Rational) : Prop where
  /-- Both samples are in range and strictly bracket the actual common event. -/
  ordered : 0 ≤ early ∧ early < time ∧ time < late ∧ late ≤ 1
  /-- No distinct original isolated event falls strictly between these samples. -/
  unique : ∀ vertex, NoOtherEvent saved early time late vertex

set_option genInjectivity false in
/-- The two exact regional cuts and their original checked phase readings. -/
public structure ReplacementAttempt (region : EventRegion saved time axis)
    (firstPhase : RetainedMesh before) (lastPhase : RetainedMesh after) where
  /-- The original two clocks straddle the same unique event group. -/
  window : EventWindow saved early time late
  /-- The original first region and its complete exterior. -/
  firstCut : firstPhase.RegionCut region
  /-- The original last region and its complete exterior. -/
  lastCut : lastPhase.RegionCut region
  /-- The exact original first mesh seam and complementary face readings. -/
  firstReadings : CutReadings saved
  /-- The exact original last mesh seam and complementary face readings. -/
  lastReadings : CutReadings saved
  /-- The retained first readings come from those same original selected occurrences. -/
  first_eq : firstReadings = firstPhase.cutReadings region firstCut
  /-- The retained last readings come from those same original selected occurrences. -/
  last_eq : lastReadings = lastPhase.cutReadings region lastCut

namespace ReplacementAttempt

variable {region : EventRegion saved time axis} {firstPhase : RetainedMesh before} {lastPhase : RetainedMesh after}

/-- An exact cyclic seam comparison starts at a bounded position of the retained last original word. -/
@[expose] public def SameSeam (attempt : ReplacementAttempt region firstPhase lastPhase)
    (offset : Fin attempt.lastReadings.seam.length) : Prop :=
  attempt.firstReadings.seam = attempt.lastReadings.seam.drop offset.val ++ attempt.lastReadings.seam.take offset.val

/-- Decide the exact directed seam words at the nominated original last position. -/
public instance (attempt : ReplacementAttempt region firstPhase lastPhase)
    (offset : Fin attempt.lastReadings.seam.length) : Decidable (attempt.SameSeam offset) := by
  unfold SameSeam
  infer_instance

set_option genInjectivity false in
/-- The original simultaneous event admits an exact finite region replacement at these two phase meshes. -/
public structure Accepted (attempt : ReplacementAttempt region firstPhase lastPhase) where
  /-- The actual original last seam offset matching the retained first directed word. -/
  offset : Fin attempt.lastReadings.seam.length
  /-- The full physical seam matches with this exact common start and orientation. -/
  seam : attempt.SameSeam offset
  /-- The same actual ordered complementary faces retain their original support and spatial coordinates. -/
  exterior : attempt.firstReadings.exterior = attempt.lastReadings.exterior
  /-- The two actual compact selected regions have the same Euler count. -/
  regionEuler : attempt.lastCut.region.accepted.triangulation.eulerCharacteristic =
    attempt.firstCut.region.accepted.triangulation.eulerCharacteristic
  /-- The two actual compact complementary regions have the same Euler count. -/
  exteriorEuler : attempt.lastCut.exterior.accepted.triangulation.eulerCharacteristic =
    attempt.firstCut.exterior.accepted.triangulation.eulerCharacteristic

/-- Checked physical and regional agreement proves equality of the two actual original whole meshes' Euler counts. -/
public theorem Accepted.euler_eq {attempt : ReplacementAttempt region firstPhase lastPhase} (ready : Accepted attempt) :
    lastPhase.mesh.owner.eulerCharacteristic = firstPhase.mesh.owner.eulerCharacteristic :=
  attempt.firstCut.checked.euler_eq_of_replacement attempt.lastCut.checked ready.regionEuler ready.exteriorEuler

set_option genInjectivity false in
/-- A comparison retains the actual unmatching seam, exterior or regional count, or a complete replacement. -/
public inductive Comparison (attempt : ReplacementAttempt region firstPhase lastPhase) where
  /-- No original last cyclic position matches the full physical directed first seam. -/
  | seam (unmatched : ∀ offset, ¬ attempt.SameSeam offset)
  /-- The two exact ordered original exterior words differ. -/
  | exterior (changed : attempt.firstReadings.exterior ≠ attempt.lastReadings.exterior)
  /-- The original selected region Euler counts differ. -/
  | regionEuler (changed : attempt.lastCut.region.accepted.triangulation.eulerCharacteristic ≠
      attempt.firstCut.region.accepted.triangulation.eulerCharacteristic)
  /-- The original complementary region Euler counts differ. -/
  | exteriorEuler (changed : attempt.lastCut.exterior.accepted.triangulation.eulerCharacteristic ≠
      attempt.firstCut.exterior.accepted.triangulation.eulerCharacteristic)
  /-- Both exact original phase meshes admit the checked replacement. -/
  | accepted (ready : Accepted attempt)

/-- Check exact directed and complementary readings before comparing the two regional Euler counts. -/
public def compare (attempt : ReplacementAttempt region firstPhase lastPhase) : Comparison attempt :=
  match Check.check (fun offset => ¬ attempt.SameSeam offset) with
  | .valid unmatched => .seam unmatched
  | .invalid offset missing =>
    if seam : attempt.SameSeam offset then
      if exterior : attempt.firstReadings.exterior = attempt.lastReadings.exterior then
        if regionEuler : attempt.lastCut.region.accepted.triangulation.eulerCharacteristic =
            attempt.firstCut.region.accepted.triangulation.eulerCharacteristic then
          if exteriorEuler : attempt.lastCut.exterior.accepted.triangulation.eulerCharacteristic =
              attempt.firstCut.exterior.accepted.triangulation.eulerCharacteristic then
            .accepted ⟨offset, seam, exterior, regionEuler, exteriorEuler⟩
          else .exteriorEuler exteriorEuler
        else .regionEuler regionEuler
      else .exterior exterior
    else (missing seam).elim

end ReplacementAttempt

set_option genInjectivity false in
/-- A comparison of the already prepared endpoint meshes keeps its first retained exact obstruction. -/
public inductive ReplacementCheck (region : EventRegion saved time axis)
    (before : MeshCheck initial proper) (after : MeshCheck final proper) where
  /-- The two given phase clocks fail to be in range and strictly straddle the nominated event. -/
  | clockOrder (failure : ¬ (0 ≤ early ∧ early < time ∧ time < late ∧ late ≤ 1))
  /-- A different actual original event falls strictly between the two phase samples. -/
  | otherEvent (vertex : Fin saved.ambient.proposal.count) (failure : ¬ NoOtherEvent saved early time late vertex)
  /-- The retained first endpoint did not prepare a closed phase mesh. -/
  | firstMesh (failure : before.retain = none)
  /-- The retained last endpoint did not prepare a closed phase mesh. -/
  | lastMesh (firstPhase : RetainedMesh before) (failure : after.retain = none)
  /-- The actual first original region does not have a certified directed excision. -/
  | firstExcision (firstPhase : RetainedMesh before) (lastPhase : RetainedMesh after)
      (attempt : Selection.ExcisionPreparation firstPhase.mesh.manifold.incidence (firstPhase.InRegion region))
      (failure : attempt.certified = none)
  /-- The actual last original region does not have a certified directed excision. -/
  | lastExcision (firstPhase : RetainedMesh before) (lastPhase : RetainedMesh after)
      (firstCut : firstPhase.RegionCut region)
      (attempt : Selection.ExcisionPreparation lastPhase.mesh.manifold.incidence (lastPhase.InRegion region))
      (failure : attempt.certified = none)
  /-- The actual cuts were compared with both original mesh and spatial readback owners retained. -/
  | compared (firstPhase : RetainedMesh before) (lastPhase : RetainedMesh after)
      (attempt : ReplacementAttempt region firstPhase lastPhase) (result : attempt.Comparison)

/-- Compare both original phase meshes using an already checked single-event window.

The checker reuses the certified ordering and event uniqueness of
the actual sample clocks. It prepares each retained induced seam and
compares the two original spatial regions.
-/
public def checkReplacementInWindow (region : EventRegion saved time axis)
    (before : MeshCheck initial proper) (after : MeshCheck final proper)
    (window : EventWindow saved early time late) : ReplacementCheck region before after := by
  match firstRead : before.retain with
  | none => exact .firstMesh firstRead
  | some firstPhase =>
    match lastRead : after.retain with
    | none => exact .lastMesh firstPhase lastRead
    | some lastPhase =>
      let firstAttempt := firstPhase.inspectRegion region
      match firstFound : firstAttempt.certified with
      | none => exact .firstExcision firstPhase lastPhase firstAttempt firstFound
      | some firstCut =>
        let lastAttempt := lastPhase.inspectRegion region
        match lastFound : lastAttempt.certified with
        | none => exact .lastExcision firstPhase lastPhase firstCut lastAttempt lastFound
        | some lastCut =>
          let attempt : ReplacementAttempt region firstPhase lastPhase :=
            ⟨window, firstCut, lastCut, firstPhase.cutReadings region firstCut,
              lastPhase.cutReadings region lastCut, rfl, rfl⟩
          exact .compared firstPhase lastPhase attempt attempt.compare

/-- Try the same original event region on both already prepared endpoint meshes.

For nominated clocks, the finite check verifies range and uniqueness
before comparing the original retained phase meshes, their seams, and
their complementary spatial and Euler readings.
-/
public def checkReplacement (region : EventRegion saved time axis)
    (before : MeshCheck initial proper) (after : MeshCheck final proper) :
    ReplacementCheck region before after := by
  if ordered : 0 ≤ early ∧ early < time ∧ time < late ∧ late ≤ 1 then
    match Check.check (NoOtherEvent saved early time late) with
    | .invalid vertex failure => exact .otherEvent vertex failure
    | .valid unique => exact checkReplacementInWindow region before after ⟨ordered, unique⟩
  else exact .clockOrder ordered

/-- The nominated-clock checker recovers the same result when the original event window is already known. -/
public theorem checkReplacement_eq_inWindow (region : EventRegion saved time axis)
    (before : MeshCheck initial proper) (after : MeshCheck final proper)
    (window : EventWindow saved early time late) :
    checkReplacement region before after = checkReplacementInWindow region before after window := by
  unfold checkReplacement
  split
  · cases Check.check (NoOtherEvent saved early time late) with
    | invalid vertex missing => exact (missing (window.unique vertex)).elim
    | valid evidence => rfl
  · next ruledOut => exact (ruledOut window.ordered).elim

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.AtTime
